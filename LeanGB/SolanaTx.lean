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

/--
Decode a canonical 1-, 2-, or 3-byte Solana `compact-u16` (`0..65535`).
Rejects non-canonical encodings: 2-byte with `b1 == 0`, 3-byte with `b2 == 0`
or `b2 >= 4`, and truncated inputs. Returns `(value, consumedBytes)`.
-/
def decodeCompactU16 : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b0 :: rest =>
    if b0.toNat < 0x80 then
      some (b0.toNat, 1)
    else
      match rest with
      | [] => none
      | b1 :: rest2 =>
        if b1.toNat < 0x80 then
          if b1 == 0 then none
          else some ((b0.toNat &&& 0x7F) + b1.toNat * 128, 2)
        else
          match rest2 with
          | [] => none
          | b2 :: _ =>
            if b2 == 0 || b2.toNat >= 4 then none
            else some ((b0.toNat &&& 0x7F) + (b1.toNat &&& 0x7F) * 128 + b2.toNat * 16384, 3)

/-- Encode a canonical 1-, 2-, or 3-byte Solana `compact-u16` for values `0..65535`. -/
def encodeCompactU16 (n : Nat) : Option (List UInt8) :=
  if n < 0x80 then
    some [UInt8.ofNat n]
  else if n < 16384 then
    let b0 := UInt8.ofNat ((n &&& 0x7F) ||| 0x80)
    let b1 := UInt8.ofNat (n >>> 7)
    some [b0, b1]
  else if n < 65536 then
    let b0 := UInt8.ofNat ((n &&& 0x7F) ||| 0x80)
    let b1 := UInt8.ofNat (((n >>> 7) &&& 0x7F) ||| 0x80)
    let b2 := UInt8.ofNat (n >>> 14)
    some [b0, b1, b2]
  else
    none

/-- Bounds-checked cursor advance: `pos + len` must fit in 16-bit space and within `endOff`. -/
def checkedAdvance (pos len endOff : Nat) : Option Nat :=
  if pos + len ≤ 65535 && pos + len ≤ endOff then
    some (pos + len)
  else
    none

/-- Recognized clear-signing program kinds (backward-compatible summary kind). -/
inductive ProgKind where
  | custom
  | sysTransfer
  | splTransfer
  deriving DecidableEq, Repr, BEq

def ProgKind.toTag : ProgKind → UInt8
  | .custom      => 0
  | .sysTransfer => 1
  | .splTransfer => 2

/-- Risk classification for a single instruction. -/
inductive IxRisk where
  | none
  | warn
  | danger
  deriving DecidableEq, Repr, BEq

def IxRisk.toTag : IxRisk → UInt8
  | .none   => 0
  | .warn   => 1
  | .danger => 2

/-- Recognized instruction kinds across System, SPL Token / Token-2022, ComputeBudget, Memo. -/
inductive IxKind where
  | sysCreateAccount
  | sysAssign
  | sysTransfer
  | sysAllocate
  | splTransfer
  | splApprove
  | splSetAuthority
  | splBurn
  | splCloseAccount
  | splTransferChecked
  | splApproveChecked
  | splBurnChecked
  | cbHeapFrame
  | cbSetCULimit
  | cbSetCUPrice
  | cbLoadedAcctsLimit
  | memoV2
  | memoV1
  | unknown
  deriving DecidableEq, Repr, BEq

def IxKind.toTag : IxKind → UInt8
  | .sysCreateAccount   => 0
  | .sysAssign          => 1
  | .sysTransfer        => 2
  | .sysAllocate        => 3
  | .splTransfer        => 4
  | .splApprove         => 5
  | .splSetAuthority    => 6
  | .splBurn            => 7
  | .splCloseAccount    => 8
  | .splTransferChecked => 9
  | .splApproveChecked  => 10
  | .splBurnChecked     => 11
  | .cbHeapFrame        => 12
  | .cbSetCULimit       => 13
  | .cbSetCUPrice       => 14
  | .cbLoadedAcctsLimit => 15
  | .memoV2             => 16
  | .memoV1             => 17
  | .unknown            => 0xFF

def IxKind.risk : IxKind → IxRisk
  | .sysAssign          => .danger
  | .splApprove         => .danger
  | .splSetAuthority    => .danger
  | .splCloseAccount    => .danger
  | .splApproveChecked  => .danger
  | .splBurn            => .warn
  | .splBurnChecked     => .warn
  | .unknown            => .danger
  | _                   => .none

def IxKind.label : IxKind → String
  | .sysCreateAccount   => "SYS CREATE ACCT"
  | .sysAssign          => "SYS ASSIGN!"
  | .sysTransfer        => "SYS TRANSFER"
  | .sysAllocate        => "SYS ALLOCATE"
  | .splTransfer        => "SPL TRANSFER"
  | .splApprove         => "SPL APPROVE!"
  | .splSetAuthority    => "SPL SET AUTH!"
  | .splBurn            => "SPL BURN"
  | .splCloseAccount    => "SPL CLOSE!"
  | .splTransferChecked => "SPL XFER CHECKED"
  | .splApproveChecked  => "SPL APP CHK!"
  | .splBurnChecked     => "SPL BURN CHECKED"
  | .cbHeapFrame        => "CB HEAP FRAME"
  | .cbSetCULimit       => "CB CU LIMIT"
  | .cbSetCUPrice       => "CB CU PRICE"
  | .cbLoadedAcctsLimit => "CB ACCT LIMIT"
  | .memoV2             => "MEMO V2"
  | .memoV1             => "MEMO V1"
  | .unknown            => "UNKNOWN PROG"

/-- Per-instruction clear-signing summary shown on the Game Boy pages. -/
structure IxSummary where
  ixIndex     : UInt8
  progIdx     : UInt8
  kind        : IxKind
  risk        : IxRisk
  progId8     : List UInt8
  numAccounts : UInt8
  amount      : UInt64
  acctIdxs    : List UInt8
  acctFlags   : List UInt8
  hasSigner   : Bool
  hasWritable : Bool
  hasAlt      : Bool
  dataPreview : List UInt8
  deriving Repr, BEq

/-- Clear-signer UI approval state machine (backward-compatible). -/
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

/-- Token-2022 Program ID bytes (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`). -/
def token2022ProgramId : List UInt8 :=
  [0x06, 0xdd, 0xf6, 0xe1, 0xee, 0x75, 0x8f, 0xde,
   0x18, 0x42, 0x5d, 0xbc, 0xe4, 0x6c, 0xcd, 0xda,
   0xb6, 0x1a, 0xfc, 0x4d, 0x83, 0xb9, 0x0d, 0x27,
   0xfe, 0xbd, 0xf9, 0x28, 0xd8, 0xa1, 0x8b, 0xfc]

/-- ComputeBudget Program ID bytes. -/
def computeBudgetProgramId : List UInt8 :=
  [0x03, 0x06, 0x46, 0x6f, 0xe5, 0x21, 0x17, 0x32,
   0xff, 0xec, 0xad, 0xba, 0x72, 0xc3, 0x9b, 0xe7,
   0xbc, 0x8c, 0xe5, 0xbb, 0xc5, 0xf7, 0x12, 0x6b,
   0x2c, 0x43, 0x9b, 0x3a, 0x40, 0x00, 0x00, 0x00]

/-- Memo Program v2 ID bytes. -/
def memoV2ProgramId : List UInt8 :=
  [0x05, 0x4a, 0x53, 0x5a, 0x99, 0x29, 0x21, 0x06,
   0x4d, 0x24, 0xe8, 0x71, 0x60, 0xda, 0x38, 0x7c,
   0x7c, 0x35, 0xb5, 0xdd, 0xbc, 0x92, 0xbb, 0x81,
   0xe4, 0x1f, 0xa8, 0x40, 0x41, 0x05, 0x44, 0x8d]

/-- Memo Program v1 ID bytes (`Memo1UhkJRfHyvLMcVucJwxXeuD728EqVDDwQDxFMNo`). -/
def memoV1ProgramId : List UInt8 :=
  [0x05, 0x4a, 0x53, 0x50, 0xf8, 0x5d, 0xc8, 0x82,
   0xd6, 0x14, 0xa5, 0x56, 0x72, 0x78, 0x8a, 0x29,
   0x6d, 0xdf, 0x1e, 0xab, 0xab, 0xd0, 0xa6, 0x06,
   0x78, 0x88, 0x49, 0x32, 0xf4, 0xee, 0xf6, 0xa0]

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
  numRoSigned    : UInt8
  numRoUnsigned  : UInt8
  walletIsSigner : Bool
  numStaticKeys  : Nat
  numAltKeys     : Nat
  totalKeys      : Nat
  ixSummaries    : List IxSummary
  hasDanger      : Bool
  hasWarn        : Bool
  deriving Repr, BEq

/-- Multi-page approval actions. -/
inductive ClearAction where
  | nextPage
  | prevPage
  | pressA
  | pressB
  deriving DecidableEq, Repr, BEq

/-- Multi-page approval state with a sticky danger latch. -/
structure ClearSignerState where
  status         : SignerState
  txValid        : Bool
  walletIsSigner : Bool
  numIx          : Nat
  curPage        : Nat
  maxViewedPage  : Nat
  stickyDanger   : Bool
  deriving DecidableEq, Repr, BEq

def initClearSigner (tx : ParsedTx) : ClearSignerState where
  status := .ready
  txValid := true
  walletIsSigner := tx.walletIsSigner
  numIx := tx.numIx.toNat
  curPage := 0
  maxViewedPage := 0
  stickyDanger := tx.hasDanger

def initClearSignerInvalid (walletIsSigner : Bool) : ClearSignerState where
  status := .invalidTx
  txValid := false
  walletIsSigner := walletIsSigner
  numIx := 0
  curPage := 0
  maxViewedPage := 0
  stickyDanger := false

/--
One clear-signer UI step. `pressA` approves only when the transaction is valid,
the wallet is a required signer, every instruction page has been viewed, and the
last page is currently displayed. `stickyDanger` is preserved by every action.
-/
def stepClearSigner (st : ClearSignerState) (act : ClearAction) : ClearSignerState :=
  match act with
  | .nextPage =>
    if st.status != .ready then st
    else
      let last := if st.numIx > 0 then st.numIx - 1 else 0
      let np := min (st.curPage + 1) last
      let mp := max st.maxViewedPage np
      { st with curPage := np, maxViewedPage := mp }
  | .prevPage =>
    if st.status != .ready then st
    else
      { st with curPage := if st.curPage > 0 then st.curPage - 1 else 0 }
  | .pressA =>
    if st.status != .ready then st
    else if st.txValid && st.walletIsSigner && st.numIx > 0 &&
            st.curPage + 1 == st.numIx && st.maxViewedPage + 1 == st.numIx then
      { st with status := .approved }
    else st
  | .pressB =>
    if st.status == .ready then { st with status := .rejected } else st

def runClearSigner (st : ClearSignerState) : List ClearAction → ClearSignerState
  | [] => st
  | a :: as => runClearSigner (stepClearSigner st a) as

def readSlice (data : ByteArray) (off len : Nat) : Option (List UInt8) :=
  if off + len ≤ data.size then
    some ((List.range len).map (fun i => data.get! (off + i)))
  else
    none

def readSliceEq (data : ByteArray) (off : Nat) (target : ByteArray) : Bool :=
  if off + target.size ≤ data.size then
    (List.range target.size).all (fun i => data.get! (off + i) == target.get! i)
  else
    false

def readU32LE (data : ByteArray) (off : Nat) : Option UInt32 :=
  if off + 4 ≤ data.size then
    let b0 := (data.get! off).toNat
    let b1 := (data.get! (off + 1)).toNat
    let b2 := (data.get! (off + 2)).toNat
    let b3 := (data.get! (off + 3)).toNat
    some (UInt32.ofNat (b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24)))
  else
    none

def readU64LE (data : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ data.size then
    let b := fun i => (data.get! (off + i)).toNat
    let val := b 0 + (b 1 <<< 8) + (b 2 <<< 16) + (b 3 <<< 24)
            + (b 4 <<< 32) + (b 5 <<< 40) + (b 6 <<< 48) + (b 7 <<< 56)
    some (UInt64.ofNat val)
  else
    none

def readU16LE (data : ByteArray) (off : Nat) : Option Nat :=
  if off + 2 ≤ data.size then
    some ((data.get! off).toNat + ((data.get! (off + 1)).toNat <<< 8))
  else
    none

def readCompactAt (data : ByteArray) (off : Nat) : Option (Nat × Nat) :=
  if off < data.size then
    let avail := min 3 (data.size - off)
    let bytes := (List.range avail).map (fun i => data.get! (off + i))
    decodeCompactU16 bytes
  else
    none

def classifyIxKind (progId : List UInt8) (data : ByteArray)
    (dataOff dLen : Nat) : IxKind :=
  if progId == systemProgramId then
    if dLen < 4 then .unknown
    else
      match readU32LE data dataOff with
      | some tag =>
        match tag.toNat with
        | 0 => .sysCreateAccount
        | 1 => .sysAssign
        | 2 => .sysTransfer
        | 8 => .sysAllocate
        | _ => .unknown
      | none => .unknown
  else if progId == splTokenProgramId || progId == token2022ProgramId then
    if dLen ≥ 1 && dataOff < data.size then
      match (data.get! dataOff).toNat with
      | 3  => .splTransfer
      | 4  => .splApprove
      | 6  => .splSetAuthority
      | 8  => .splBurn
      | 9  => .splCloseAccount
      | 12 => .splTransferChecked
      | 13 => .splApproveChecked
      | 15 => .splBurnChecked
      | _  => .unknown
    else .unknown
  else if progId == computeBudgetProgramId then
    if dLen ≥ 1 && dataOff < data.size then
      match (data.get! dataOff).toNat with
      | 1 => .cbHeapFrame
      | 2 => .cbSetCULimit
      | 3 => .cbSetCUPrice
      | 4 => .cbLoadedAcctsLimit
      | _ => .unknown
    else .unknown
  else if progId == memoV2ProgramId then .memoV2
  else if progId == memoV1ProgramId then .memoV1
  else .unknown

def ixAmount (kind : IxKind) (data : ByteArray) (dataOff dLen : Nat) : UInt64 :=
  match kind with
  | .sysTransfer =>
    if dLen ≥ 12 then (readU64LE data (dataOff + 4)).getD 0 else 0
  | .splTransfer | .splApprove | .splBurn
  | .splTransferChecked | .splApproveChecked | .splBurnChecked =>
    if dLen ≥ 9 then (readU64LE data (dataOff + 1)).getD 0 else 0
  | _ => 0

def acctFlag (idx : Nat) (numReqSigs numRoSigned numRoUnsigned numStaticKeys : Nat) : UInt8 :=
  let isSigner := idx < numReqSigs
  let isWritable :=
    if idx < numReqSigs then idx < numReqSigs - numRoSigned
    else if idx < numStaticKeys then idx < numStaticKeys - numRoUnsigned
    else false
  let isAlt := idx ≥ numStaticKeys
  let s := if isSigner then (1 : UInt8) else 0
  let w := if isWritable then (2 : UInt8) else 0
  let a := if isAlt then (4 : UInt8) else 0
  s ||| w ||| a

def summarizeIx (ixIndex : UInt8) (progIdx : UInt8) (progId : List UInt8)
    (acctIdxs : List UInt8) (data : ByteArray) (dataOff dLen : Nat)
    (numReqSigs numRoSigned numRoUnsigned numStaticKeys : Nat) : IxSummary :=
  let kind := classifyIxKind progId data dataOff dLen
  let flags := acctIdxs.map (fun a => acctFlag a.toNat numReqSigs numRoSigned numRoUnsigned numStaticKeys)
  let preview := (List.range (min dLen 8)).map (fun j =>
    if dataOff + j < data.size then data.get! (dataOff + j) else 0)
  { ixIndex := ixIndex
    progIdx := progIdx
    kind := kind
    risk := kind.risk
    progId8 := progId.take 8
    numAccounts := UInt8.ofNat (min acctIdxs.length 255)
    amount := ixAmount kind data dataOff dLen
    acctIdxs := acctIdxs
    acctFlags := flags
    hasSigner := flags.any (fun f => (f &&& 1) != 0)
    hasWritable := flags.any (fun f => (f &&& 2) != 0)
    hasAlt := flags.any (fun f => (f &&& 4) != 0)
    dataPreview := preview }

def ixProgKind (k : IxKind) : ProgKind :=
  match k with
  | .sysTransfer => .sysTransfer
  | .splTransfer | .splTransferChecked => .splTransfer
  | _ => .custom

def ixToAddr8 (data : ByteArray) (keysOff numStaticKeys : Nat) (s : IxSummary) : List UInt8 :=
  match s.acctIdxs with
  | _ :: toIdx :: _ =>
    if toIdx.toNat < numStaticKeys then
      (readSlice data (keysOff + toIdx.toNat * 32) 8).getD s.progId8
    else s.progId8
  | _ => s.progId8

def allAcctIdxsValid (ixs : List IxSummary) (totalKeys : Nat) : Bool :=
  ixs.all (fun s => s.acctIdxs.all (fun a => a.toNat < totalKeys))

def buildParsedTx (ver : TxVersion) (numReqSigs numRoSigned numRoUnsigned : UInt8)
    (numStaticKeys numAltKeys : Nat) (m0 cfgLen : UInt8) (bh8 : List UInt8)
    (ixSummaries : List IxSummary) (keysOff : Nat) (data : ByteArray) : ParsedTx :=
  let first? := ixSummaries.head?
  let progKind := match first? with | some s => ixProgKind s.kind | none => .custom
  let amount := match first? with | some s => s.amount | none => 0
  let toAddr8 := match first? with
    | some s => ixToAddr8 data keysOff numStaticKeys s
    | none => List.replicate 8 (0 : UInt8)
  let hasDanger := ixSummaries.any (fun s => s.risk == .danger)
  let hasWarn := ixSummaries.any (fun s => s.risk == .warn)
  { version := ver
    numSigs := numReqSigs
    numKeys := UInt8.ofNat (min numStaticKeys 255)
    numIx := UInt8.ofNat ixSummaries.length
    configMaskLow := m0
    configBytesLen := cfgLen
    progKind := progKind
    amount := amount
    toAddr8 := toAddr8
    blockhash8 := bh8
    numRoSigned := numRoSigned
    numRoUnsigned := numRoUnsigned
    walletIsSigner := true
    numStaticKeys := numStaticKeys
    numAltKeys := numAltKeys
    totalKeys := numStaticKeys + numAltKeys
    ixSummaries := ixSummaries
    hasDanger := hasDanger
    hasWarn := hasWarn }

def parseIxLoop (data : ByteArray) (keysOff numStaticKeys : Nat)
    (numReqSigs numRoSigned numRoUnsigned : Nat)
    (cur : Nat) (remaining : Nat) (ixIndex : Nat) (acc : List IxSummary) :
    Option (Nat × List IxSummary) :=
  match remaining with
  | 0 => some (cur, acc.reverse)
  | n + 1 => do
    let _ ← checkedAdvance cur 1 data.size
    let progIdx := (data.get! cur).toNat
    if progIdx ≥ numStaticKeys then none
    let cur1 := cur + 1
    let (nAccts, naLen) ← readCompactAt data cur1
    let _ ← checkedAdvance cur1 naLen data.size
    let cur2 := cur1 + naLen
    let _ ← checkedAdvance cur2 nAccts data.size
    let acctsOff := cur2
    let acctIdxs := (List.range nAccts).map (fun j => data.get! (acctsOff + j))
    let cur3 := acctsOff + nAccts
    let (dLen, dlLen) ← readCompactAt data cur3
    let _ ← checkedAdvance cur3 dlLen data.size
    let cur4 := cur3 + dlLen
    let _ ← checkedAdvance cur4 dLen data.size
    let dataOff := cur4
    let cur5 := dataOff + dLen
    let progId ← readSlice data (keysOff + progIdx * 32) 32
    let summary := summarizeIx (UInt8.ofNat ixIndex) (UInt8.ofNat progIdx) progId
      acctIdxs data dataOff dLen numReqSigs numRoSigned numRoUnsigned numStaticKeys
    parseIxLoop data keysOff numStaticKeys numReqSigs numRoSigned numRoUnsigned
      cur5 n (ixIndex + 1) (summary :: acc)

def parseAltLoop (data : ByteArray) (cur : Nat) (remaining : Nat)
    (altCount numStaticKeys : Nat) : Option (Nat × Nat) :=
  match remaining with
  | 0 => some (cur, altCount)
  | n + 1 => do
    let _ ← checkedAdvance cur 32 data.size
    let cur1 := cur + 32
    let (nW, nwLen) ← readCompactAt data cur1
    let _ ← checkedAdvance cur1 nwLen data.size
    let cur2 := cur1 + nwLen
    let _ ← checkedAdvance cur2 nW data.size
    let cur3 := cur2 + nW
    let (nR, nrLen) ← readCompactAt data cur3
    let _ ← checkedAdvance cur3 nrLen data.size
    let cur4 := cur3 + nrLen
    let _ ← checkedAdvance cur4 nR data.size
    let cur5 := cur4 + nR
    let altCount' := altCount + nW + nR
    if numStaticKeys + altCount' > 256 then none
    parseAltLoop data cur5 n altCount' numStaticKeys

def parseLegacyOrV0 (data walletPubkey : ByteArray) (ver : TxVersion) :
    Option ParsedTx := do
  if walletPubkey.size != 32 then none
  let hdrOff := if ver == .v0 then 1 else 0
  let _ ← checkedAdvance hdrOff 3 data.size
  let numReqSigs := data.get! hdrOff
  let numRoSigned := data.get! (hdrOff + 1)
  let numRoUnsigned := data.get! (hdrOff + 2)
  if numReqSigs == 0 then none
  if numRoSigned > numReqSigs then none
  let mut cur := hdrOff + 3
  let (numStaticKeys, nkLen) ← readCompactAt data cur
  let _ ← checkedAdvance cur nkLen data.size
  cur := cur + nkLen
  if numStaticKeys == 0 || numStaticKeys > 256 then none
  if numReqSigs.toNat + numRoUnsigned.toNat > numStaticKeys then none
  let keysOff := cur
  let _ ← checkedAdvance keysOff (numStaticKeys * 32) data.size
  cur := keysOff + numStaticKeys * 32
  let _ ← checkedAdvance cur 32 data.size
  let bh8 ← readSlice data cur 8
  cur := cur + 32
  let (numIx, niLen) ← readCompactAt data cur
  let _ ← checkedAdvance cur niLen data.size
  cur := cur + niLen
  if numIx < 1 || numIx > 16 then none
  let walletIsSigner :=
    (List.range numReqSigs.toNat).any (fun i =>
      readSliceEq data (keysOff + i * 32) walletPubkey)
  if !walletIsSigner then none
  let (curAfterIx, ixs) ← parseIxLoop data keysOff numStaticKeys
    numReqSigs.toNat numRoSigned.toNat numRoUnsigned.toNat cur numIx 0 []
  let mut cur2 := curAfterIx
  let mut numAltKeys := 0
  if ver == .v0 then
    let (numAlts, nalLen) ← readCompactAt data cur2
    let _ ← checkedAdvance cur2 nalLen data.size
    cur2 := cur2 + nalLen
    if numAlts > 256 then none
    let (curAfterAlt, altKeys) ← parseAltLoop data cur2 numAlts 0 numStaticKeys
    cur2 := curAfterAlt
    numAltKeys := altKeys
  let totalKeys := numStaticKeys + numAltKeys
  if totalKeys > 256 then none
  if cur2 != data.size then none
  if !allAcctIdxsValid ixs totalKeys then none
  return buildParsedTx ver numReqSigs numRoSigned numRoUnsigned
    numStaticKeys numAltKeys 0 0 bh8 ixs keysOff data

def parseV1V2IxLoop (data : ByteArray) (keysOff hdrBase : Nat)
    (numKeysN numReqSigs numRoSigned numRoUnsigned : Nat)
    (remaining : Nat) (ixIndex : Nat) (cur : Nat) (acc : List IxSummary) :
    Option (Nat × List IxSummary) :=
  match remaining with
  | 0 => some (cur, acc.reverse)
  | n + 1 => do
    let hdrOff := hdrBase + ixIndex * 4
    let progIdx := (data.get! hdrOff).toNat
    let nAccts := (data.get! (hdrOff + 1)).toNat
    let dLen ← readU16LE data (hdrOff + 2)
    if progIdx ≥ numKeysN then none
    let _ ← checkedAdvance cur nAccts data.size
    let acctsOff := cur
    let acctIdxs := (List.range nAccts).map (fun j => data.get! (acctsOff + j))
    let cur1 := acctsOff + nAccts
    let _ ← checkedAdvance cur1 dLen data.size
    let dataOff := cur1
    let cur2 := dataOff + dLen
    let progId ← readSlice data (keysOff + progIdx * 32) 32
    let summary := summarizeIx (UInt8.ofNat ixIndex) (UInt8.ofNat progIdx) progId
      acctIdxs data dataOff dLen numReqSigs numRoSigned numRoUnsigned numKeysN
    parseV1V2IxLoop data keysOff hdrBase numKeysN numReqSigs numRoSigned numRoUnsigned
      n (ixIndex + 1) cur2 (summary :: acc)

def parseV1V2 (data walletPubkey : ByteArray) (ver : TxVersion) : Option ParsedTx := do
  if walletPubkey.size != 32 then none
  if data.size < 42 then none
  let numReqSigs := data.get! 1
  let numRoSigned := data.get! 2
  let numRoUnsigned := data.get! 3
  let m0 := data.get! 4
  let m1 := data.get! 5
  let m2 := data.get! 6
  let m3 := data.get! 7
  let cfgLen ← parseConfigMask m0 m1 m2 m3
  if numReqSigs == 0 then none
  if numRoSigned > numReqSigs then none
  let bh8 ← readSlice data 8 8
  let numIxN := (data.get! 40).toNat
  let numKeysN := (data.get! 41).toNat
  if numIxN < 1 || numIxN > 16 then none
  if numKeysN == 0 || numKeysN > 256 then none
  if numReqSigs.toNat + numRoUnsigned.toNat > numKeysN then none
  let keysOff := 42
  let _ ← checkedAdvance keysOff (numKeysN * 32) data.size
  let cfgOff := keysOff + numKeysN * 32
  let _ ← checkedAdvance cfgOff cfgLen.toNat data.size
  let hdrBase := cfgOff + cfgLen.toNat
  let _ ← checkedAdvance hdrBase (numIxN * 4) data.size
  let payloadStart := hdrBase + numIxN * 4
  let walletIsSigner :=
    (List.range numReqSigs.toNat).any (fun i =>
      readSliceEq data (keysOff + i * 32) walletPubkey)
  if !walletIsSigner then none
  let (cur, ixs) ← parseV1V2IxLoop data keysOff hdrBase numKeysN
    numReqSigs.toNat numRoSigned.toNat numRoUnsigned.toNat numIxN 0 payloadStart []
  if cur != data.size then none
  if !allAcctIdxsValid ixs numKeysN then none
  return buildParsedTx ver numReqSigs numRoSigned numRoUnsigned
    numKeysN 0 m0 cfgLen bh8 ixs keysOff data

/-- Strict reference Lean 4 parser for Legacy, V0 (with ALT), V1, and Post-Quantum
V2 (SIMD-0759) messages. Enforces canonical compact-u16 lengths, bounds, header
invariants, `1 <= numIx <= 16`, wallet-is-signer, and exact end-of-message with
zero trailing bytes. -/
def parseTxMessage (data walletPubkey : ByteArray) : Option ParsedTx :=
  if data.size < 4 then none
  else
    let ver := classifyVersion (data.get! 0)
    match ver with
    | .invalid => none
    | .legacy | .v0 => parseLegacyOrV0 data walletPubkey ver
    | .v1 | .v2 => parseV1V2 data walletPubkey ver

end LeanGB.SolanaTx
