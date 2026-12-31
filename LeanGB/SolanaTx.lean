namespace LeanGB.SolanaTx

/-- Solana transaction message version classified from the first wire byte. -/
inductive TxVersion where
  | legacy
  | v0
  | v1
  | v2
  | invalid
  deriving DecidableEq, Repr, BEq

def TxVersion.toTag : TxVersion → UInt8
  | .legacy  => 0
  | .v0      => 1
  | .v1      => 2
  | .v2      => 3
  | .invalid => 0xFF

/-- Classify the leading wire byte into Legacy, V0, V1, V2 (SIMD-0759 PQ), or Invalid. -/
def classifyVersion (b0 : UInt8) : TxVersion :=
  if b0.toNat < 0x80 then .legacy
  else if b0 == 0x80 then .v0
  else if b0 == 0x81 then .v1
  else if b0 == 0x82 then .v2
  else .invalid

/--
Validate a 32-bit little-endian V1/V2 `TransactionConfigMask` (`m0, m1, m2, m3`).
Returns `some configValuesBytesLen` on a valid mask, or `none` if:
- any bit in `bits 5..31` is nonzero (`m1 != 0 || m2 != 0 || m3 != 0 || (m0 &&& 0xE0) != 0`), or
- `bits 0..1` is `0b01` or `0b10` (priority fee must be either absent `0b00` or 8-byte `0b11`).
-/
def parseConfigMask (m0 m1 m2 m3 : UInt8) : Option UInt8 :=
  if m1 != 0 || m2 != 0 || m3 != 0 then
    none
  else if (m0 &&& 0xE0) != 0 then
    none
  else
    let low2 := m0 &&& 0x03
    if low2 == 0x01 || low2 == 0x02 then
      none
    else
      let b0 := if low2 == 0x03 then (8 : UInt8) else 0
      let b2 := if (m0 &&& 0x04) != 0 then (4 : UInt8) else 0
      let b3 := if (m0 &&& 0x08) != 0 then (4 : UInt8) else 0
      let b4 := if (m0 &&& 0x10) != 0 then (4 : UInt8) else 0
      some (b0 + b2 + b3 + b4)

/-- Decode a canonical 1- or 2-byte Solana `compact-u16`.
Rejects overlong encodings (`b0 >= 0x80 && b1 == 0`) and 3-byte values (`b1 >= 0x80`). -/
def decodeCompactU16 (bytes : List UInt8) : Option (Nat × Nat) :=
  match bytes with
  | b0 :: rest =>
    if b0.toNat < 0x80 then
      some (b0.toNat, 1)
    else
      match rest with
      | b1 :: _ =>
        if b1 == 0 || b1.toNat >= 0x80 then
          none
        else
          some ((b0.toNat &&& 0x7F) + b1.toNat * 128, 2)
      | [] => none
  | [] => none

/-- Encode a canonical 1- or 2-byte Solana `compact-u16` for values `< 16384`. -/
def encodeCompactU16 (n : Nat) : Option (List UInt8) :=
  if n < 0x80 then
    some [UInt8.ofNat n]
  else if n < 16384 then
    let b0 := UInt8.ofNat ((n &&& 0x7F) ||| 0x80)
    let b1 := UInt8.ofNat (n >>> 7)
    some [b0, b1]
  else
    none

/-- Recognized clear-signing program kinds. -/
inductive ProgKind where
  | custom
  | sysTransfer
  | splTransfer
  deriving DecidableEq, Repr, BEq

def ProgKind.toTag : ProgKind → UInt8
  | .custom      => 0
  | .sysTransfer => 1
  | .splTransfer => 2

/-- Clear-signer UI approval state machine. -/
inductive SignerState where
  | ready
  | approved
  | rejected
  | invalidTx
  deriving DecidableEq, Repr, BEq

def SignerState.statusByte : SignerState → UInt8
  | .ready     => 0x01
  | .approved  => 0xA1
  | .rejected  => 0xB0
  | .invalidTx => 0xEE

def btnAMask : UInt8 := 0x10
def btnBMask : UInt8 := 0x20

/-- Deterministic single-frame joypad state transition.
An `invalidTx` state is strictly absorbing and can never transition to `approved` or `rejected`. -/
def stepApproval (st : SignerState) (joyMask : UInt8) : SignerState :=
  match st with
  | .ready =>
    if (joyMask &&& btnAMask) != 0 then .approved
    else if (joyMask &&& btnBMask) != 0 then .rejected
    else .ready
  | .approved  => .approved
  | .rejected  => .rejected
  | .invalidTx => .invalidTx

def runApproval (st : SignerState) : List UInt8 → SignerState
  | [] => st
  | j :: js => runApproval (stepApproval st j) js

/-- SPL Token Program ID bytes (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`). -/
def splTokenProgramId : List UInt8 :=
  [0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93,
   0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
   0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91,
   0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9]

def systemProgramId : List UInt8 := List.replicate 32 (0x00 : UInt8)

structure ParsedTx where
  version        : TxVersion
  numSigs        : UInt8
  numKeys        : UInt8
  numIx          : UInt8
  configMaskLow  : UInt8
  configBytesLen : UInt8
  progKind       : ProgKind
  amount         : UInt64
  toAddr8        : List UInt8
  blockhash8     : List UInt8
  deriving Repr, BEq

private def readSlice (data : ByteArray) (off len : Nat) : Option (List UInt8) :=
  if off + len ≤ data.size then
    some ((List.range len).map (fun i => data.get! (off + i)))
  else
    none

private def readU32LE (data : ByteArray) (off : Nat) : Option UInt32 :=
  if off + 4 ≤ data.size then
    let b0 := (data.get! off).toNat
    let b1 := (data.get! (off + 1)).toNat
    let b2 := (data.get! (off + 2)).toNat
    let b3 := (data.get! (off + 3)).toNat
    some (UInt32.ofNat (b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24)))
  else
    none

private def readU64LE (data : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ data.size then
    let b := fun i => (data.get! (off + i)).toNat
    let val := b 0 + (b 1 <<< 8) + (b 2 <<< 16) + (b 3 <<< 24)
            + (b 4 <<< 32) + (b 5 <<< 40) + (b 6 <<< 48) + (b 7 <<< 56)
    some (UInt64.ofNat val)
  else
    none

private def readU16LE (data : ByteArray) (off : Nat) : Option Nat :=
  if off + 2 ≤ data.size then
    some ((data.get! off).toNat + ((data.get! (off + 1)).toNat <<< 8))
  else
    none

private def readCompactAt (data : ByteArray) (off : Nat) : Option (Nat × Nat) :=
  if off < data.size then
    let bytes := if off + 1 < data.size
      then [data.get! off, data.get! (off + 1)]
      else [data.get! off]
    decodeCompactU16 bytes
  else
    none

private def recognizeIx (data : ByteArray) (keysOff numKeys : Nat)
    (progIdx nAccts dataOff dataLen acctsOff : Nat) : Option (ProgKind × UInt64 × List UInt8) := do
  if progIdx ≥ numKeys then none
  if acctsOff + nAccts > data.size then none
  if dataOff + dataLen > data.size then none
  let progId ← readSlice data (keysOff + progIdx * 32) 32
  if progId == systemProgramId && nAccts ≥ 2 && dataLen == 12 then
    let tag ← readU32LE data dataOff
    if tag == 2 then
      let amt ← readU64LE data (dataOff + 4)
      let toIdx := (data.get! (acctsOff + 1)).toNat
      if toIdx ≥ numKeys then none
      let to8 ← readSlice data (keysOff + toIdx * 32) 8
      return (.sysTransfer, amt, to8)
  if progId == splTokenProgramId && nAccts ≥ 3 && dataLen == 9 then
    if data.get! dataOff == 3 then
      let amt ← readU64LE data (dataOff + 1)
      let toIdx := (data.get! (acctsOff + 1)).toNat
      if toIdx ≥ numKeys then none
      let to8 ← readSlice data (keysOff + toIdx * 32) 8
      return (.splTransfer, amt, to8)
  let fallback8 ←
    if nAccts ≥ 2 then
      let toIdx := (data.get! (acctsOff + 1)).toNat
      if toIdx < numKeys then readSlice data (keysOff + toIdx * 32) 8
      else readSlice data (keysOff + progIdx * 32) 8
    else
      readSlice data (keysOff + progIdx * 32) 8
  return (.custom, 0, fallback8)

/-- Reference Lean 4 parser for Legacy, V0, V1, and Post-Quantum V2 (SIMD-0759) messages. -/
def parseTxMessage (data : ByteArray) : Option ParsedTx := do
  if data.size < 4 then none
  let b0 := data.get! 0
  let ver := classifyVersion b0
  match ver with
  | .invalid => none
  | .legacy | .v0 =>
    let hdrOff := if ver == .v0 then 1 else 0
    if hdrOff + 3 > data.size then none
    let numSigs := data.get! hdrOff
    let (numKeys, nkLen) ← readCompactAt data (hdrOff + 3)
    if numKeys == 0 || numKeys > 255 then none
    let keysOff := hdrOff + 3 + nkLen
    let bhOff := keysOff + numKeys * 32
    let bh8 ← readSlice data bhOff 8
    if bhOff + 32 > data.size then none
    let numIxOff := bhOff + 32
    let (numIx, niLen) ← readCompactAt data numIxOff
    if numIx == 0 || numIx > 255 then none
    let ix0Off := numIxOff + niLen
    if ix0Off ≥ data.size then none
    let progIdx := (data.get! ix0Off).toNat
    let (nAccts, naLen) ← readCompactAt data (ix0Off + 1)
    let acctsOff := ix0Off + 1 + naLen
    let dlenOff := acctsOff + nAccts
    let (dLen, dlLen) ← readCompactAt data dlenOff
    let dataOff := dlenOff + dlLen
    let (kind, amt, to8) ← recognizeIx data keysOff numKeys progIdx nAccts dataOff dLen acctsOff
    return {
      version := ver
      numSigs := numSigs
      numKeys := UInt8.ofNat numKeys
      numIx := UInt8.ofNat numIx
      configMaskLow := 0
      configBytesLen := 0
      progKind := kind
      amount := amt
      toAddr8 := to8
      blockhash8 := bh8
    }
  | .v1 | .v2 =>
    if data.size < 42 then none
    let numSigs := data.get! 1
    let m0 := data.get! 4
    let m1 := data.get! 5
    let m2 := data.get! 6
    let m3 := data.get! 7
    let cfgLen ← parseConfigMask m0 m1 m2 m3
    let bh8 ← readSlice data 8 8
    let numIx := data.get! 40
    let numKeys := data.get! 41
    if numIx == 0 || numKeys == 0 then none
    let keysOff := 42
    let cfgOff := keysOff + numKeys.toNat * 32
    let ixHdrOff := cfgOff + cfgLen.toNat
    let ixPayOff := ixHdrOff + numIx.toNat * 4
    if ixPayOff > data.size then none
    let progIdx := (data.get! ixHdrOff).toNat
    let nAccts := (data.get! (ixHdrOff + 1)).toNat
    let dLen ← readU16LE data (ixHdrOff + 2)
    let acctsOff := ixPayOff
    let dataOff := acctsOff + nAccts
    let (kind, amt, to8) ← recognizeIx data keysOff numKeys.toNat progIdx nAccts dataOff dLen acctsOff
    return {
      version := ver
      numSigs := numSigs
      numKeys := numKeys
      numIx := numIx
      configMaskLow := m0
      configBytesLen := cfgLen
      progKind := kind
      amount := amt
      toAddr8 := to8
      blockhash8 := bh8
    }

end LeanGB.SolanaTx
