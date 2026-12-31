import LeanGB

open LeanGB.Lr35902
open LeanGB.SolanaTx
open LeanGB.SignerRom
open LeanGB.Field25519Rom
open LeanGB.Ed25519Tables
open LeanGB.ScrubRom

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexByte (hi lo : Char) : Option UInt8 := do
  let h ← hexVal hi
  let l ← hexVal lo
  return UInt8.ofNat (h * 16 + l)

private def decodeHex (s : String) : Option ByteArray :=
  let cs := s.toList.filter (fun c => c != ' ' && c != '\n' && c != '\r' && c != '\t')
  let rec go : List Char → Array UInt8 → Option ByteArray
    | [], acc => some (ByteArray.mk acc)
    | [_], _ => none
    | h :: l :: rest, acc => do
      let b ← parseHexByte h l
      go rest (acc.push b)
  go cs #[]

private def encodeHex (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for i in List.range bs.size do
    let b := bs.get! i
    let hi := "0123456789abcdef".toList.getD (b.toNat / 16) '0'
    let lo := "0123456789abcdef".toList.getD (b.toNat % 16) '0'
    s := s.push hi |>.push lo
  return s

/-- RFC 8032 Ed25519 test vector 1 public key (never derived from the transaction). -/
private def defaultWalletHex : String :=
  "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

private def decodeKey32 (flagName : String) (hex : String) : Except String ByteArray :=
  match decodeHex hex with
  | some w =>
    if w.size == 32 then pure w
    else throw s!"error: {flagName} must decode to exactly 32 bytes (got {w.size})"
  | none => throw s!"error: {flagName} must be 64 hex characters"

private def resolvePassSeed (hex : String) : Except String ByteArray := do
  let pass ← match decodeHex hex with
    | some b =>
      if b.size == 0 then throw "error: --pass-hex must decode to at least 1 byte"
      else pure b
    | none => throw "error: --pass-hex must be valid hex"
  let digest := sha512 pass
  return digest.extract 0 32

private def resolveKeys (stateless : Bool) (passOpt seedOpt walletOpt : Option String) :
    Except String (ByteArray × ByteArray × Bool) := do
  let isStateless := stateless || passOpt.isSome
  let seedForWallet ← match passOpt with
    | some h => resolvePassSeed h
    | none =>
      match seedOpt with
      | some h => decodeKey32 "--seed-hex" h
      | none => pure defaultWalletSeed
  let wallet ← match walletOpt with
    | none => pure (ed25519PubkeyFromSeed seedForWallet)
    | some h => decodeKey32 "--wallet-hex" h
  let romSeed := if isStateless then ByteArray.empty else seedForWallet
  return (romSeed, wallet, isStateless)

private def runSelfTest : IO UInt32 := do
  let derived := ed25519PubkeyFromSeed defaultWalletSeed
  let pubOk := encodeHex derived == defaultWalletHex
  let mainLen := buildMainProgram.length
  let bank0End := addrMain + mainLen
  IO.println "Lean-GB Signer self-test (Lean 4.37.1, 32 KB MBC0 + Ed25519)"
  IO.println s!"  emitVersionDispatch : {emitVersionDispatch.length} B @ 0x0160"
  IO.println s!"  emitConfigMaskCheck : {emitConfigMaskCheck.length} B @ 0x0180"
  IO.println s!"  emitCheckedAdvance  : {emitCheckedAdvance.length} B @ 0x01C0"
  IO.println s!"  emitCheckExactEnd   : {emitCheckExactEnd.length} B @ 0x01E0"
  IO.println s!"  emitCompactU16      : {emitCompactU16.length} B @ 0x0200"
  IO.println s!"  emitApprovalGate    : {emitApprovalGate.length} B @ 0x0260"
  IO.println s!"  emitScrubSigningRam : {emitScrubSigningRam.length} B @ 0x02A0 (limit 96)"
  IO.println s!"  mainProgram (+Ed25519): {mainLen} B @ 0x0300"
  IO.println s!"  bank0 end           : 0x{bank0End |> Nat.toDigits 16 |> String.ofList} (limit 0x3a00)"
  IO.println s!"  quarterSquareTable  : {quarterSquareTable.length} B @ 0x3A00"
  IO.println s!"  ed25519CombTable    : {ed25519CombTable.size} B @ 0x5000"
  IO.println s!"  RFC8032 keypair ok  : {pubOk} ({encodeHex derived})"
  let emptyRom := buildSignerRom ByteArray.empty derived
  let hchkOk := calcHeaderChecksum emptyRom == emptyRom.get! 0x014D
  let statelessRom := buildSignerRomWithSeed ByteArray.empty derived ByteArray.empty
  let statelessOk := (List.range 32).all (fun i => statelessRom.get! (addrWalletSeed + i) == 0)
  IO.println s!"  romSize             : {emptyRom.size} B (headerChecksumOk={hchkOk}, cgbFlag=0x{Nat.toDigits 16 (emptyRom.get! 0x0143).toNat |> String.ofList})"
  IO.println s!"  stateless zero seed : {statelessOk}"
  if emptyRom.size != 32768 || !hchkOk || !pubOk || bank0End ≥ addrQuarterSquare || quarterSquareTable.length != 1024 || ed25519CombTable.size != 12288 || emitScrubSigningRam.length > 96 || !statelessOk then
    IO.eprintln "SELF-TEST FAILED"
    return 1
  return 0

private def emitOne (hexMode : Bool) (inPath outGb : String) (stateless : Bool) (passOpt seedOpt walletOpt : Option String) : IO UInt32 := do
  let (seed, wallet, isStateless) ← match resolveKeys stateless passOpt seedOpt walletOpt with
    | .ok triple => pure triple
    | .error e => IO.eprintln e; return 1
  let msg ←
    if hexMode then
      let hex ← IO.FS.readFile inPath
      match decodeHex hex with
      | some m => pure m
      | none => IO.eprintln s!"Invalid hex input in {inPath}"; return 1
    else
      IO.FS.readBinFile inPath
  let rom := buildSignerRomWithSeed msg wallet seed
  IO.FS.writeBinFile outGb rom
  let parsed := parseTxMessage msg wallet
  let hchk := calcHeaderChecksum rom
  let verStr := match parsed with
    | some p => reprStr p.version
    | none   => "INVALID"
  let ixStr := match parsed with
    | some p => s!"{p.numIx} ix"
    | none   => "-"
  let keyMode := if isStateless then "KEYLESS" else "ROM-SEED"
  IO.println s!"Emitted {outGb}: {rom.size} B | msg={msg.size} B | parsed={verStr} ({ixStr}) | keyMode={keyMode} | hdrChk=0x{Nat.toDigits 16 hchk.toNat |> String.ofList}"
  return 0

private def usage : IO UInt32 := do
  IO.eprintln "Usage: lean-gb-signer [--self-test]"
  IO.eprintln "       lean-gb-signer (--emit-hex | --emit-bin) [--stateless] [--pass-hex <hex>] [--seed-hex <64-hex>] [--wallet-hex <64-hex>] <in> <out.gb>"
  return 1

private def parseEmitArgs :
    List String → Bool → Option String → Option String → Option String → List String →
    Except String (Bool × Option String × Option String × Option String × String × String)
  | [], st, pass, s, w, [inP, outP] => .ok (st, pass, s, w, inP, outP)
  | "--stateless" :: rest, _, pass, s, w, pos => parseEmitArgs rest true pass s w pos
  | "--pass-hex" :: v :: rest, st, _, s, w, pos => parseEmitArgs rest st (some v) s w pos
  | "--seed-hex" :: v :: rest, st, pass, _, w, pos => parseEmitArgs rest st pass (some v) w pos
  | "--wallet-hex" :: v :: rest, st, pass, s, _, pos => parseEmitArgs rest st pass s (some v) pos
  | a :: rest, st, pass, s, w, pos =>
    if a.startsWith "--" then .error s!"unknown flag: {a}"
    else parseEmitArgs rest st pass s w (pos ++ [a])
  | _, _, _, _, _, _ => .error "bad args"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] | [] => runSelfTest
  | "--emit-hex" :: rest =>
    match parseEmitArgs rest false none none none [] with
    | .ok (st, pass, s, w, inP, outP) => emitOne true inP outP st pass s w
    | .error _ => usage
  | "--emit-bin" :: rest =>
    match parseEmitArgs rest false none none none [] with
    | .ok (st, pass, s, w, inP, outP) => emitOne false inP outP st pass s w
    | .error _ => usage
  | _ => usage
