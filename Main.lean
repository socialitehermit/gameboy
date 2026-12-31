import LeanGB

open LeanGB.Lr35902
open LeanGB.SolanaTx
open LeanGB.SignerRom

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

/-- RFC 8032 Ed25519 test vector public key (never derived from the transaction). -/
private def defaultWalletHex : String :=
  "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

private def decodeWallet (opt : Option String) : Except String ByteArray :=
  match opt with
  | none =>
    match decodeHex defaultWalletHex with
    | some w => pure w
    | none => throw "internal: bad default wallet"
  | some h =>
    match decodeHex h with
    | some w =>
      if w.size == 32 then pure w else throw s!"error: --wallet-hex must decode to exactly 32 bytes (got {w.size})"
    | none => throw "error: --wallet-hex must be 64 hex characters"

private def runSelfTest : IO UInt32 := do
  let wallet ← match decodeWallet none with
    | .ok w => pure w
    | .error e => IO.eprintln e; return 1
  IO.println "Lean-GB Signer self-test (Lean 4.37.1)"
  IO.println s!"  emitVersionDispatch : {emitVersionDispatch.length} B @ 0x0160"
  IO.println s!"  emitConfigMaskCheck : {emitConfigMaskCheck.length} B @ 0x0180"
  IO.println s!"  emitCheckedAdvance  : {emitCheckedAdvance.length} B @ 0x01C0"
  IO.println s!"  emitCheckExactEnd   : {emitCheckExactEnd.length} B @ 0x01E0"
  IO.println s!"  emitCompactU16      : {emitCompactU16.length} B @ 0x0200"
  IO.println s!"  emitApprovalGate    : {emitApprovalGate.length} B @ 0x0260"
  IO.println s!"  mainProgram         : {buildMainProgram.length} B @ 0x02A0"
  IO.println s!"  bank0 end           : 0x{(addrMain + buildMainProgram.length) |> Nat.toDigits 16 |> String.ofList}"
  IO.println s!"  walletPubkey @ 0x3FDC: {wallet.size} B"
  let emptyRom := buildSignerRom ByteArray.empty wallet
  let hchkOk := calcHeaderChecksum emptyRom == emptyRom.get! 0x014D
  IO.println s!"  romSize             : {emptyRom.size} B (headerChecksumOk={hchkOk})"
  if emptyRom.size != 32768 || !hchkOk || addrMain + buildMainProgram.length ≥ addrWalletPubkey then
    IO.eprintln "SELF-TEST FAILED"
    return 1
  return 0

private def emitOne (hexMode : Bool) (inPath : String) (outGb : String) (walletOpt : Option String) : IO UInt32 := do
  let wallet ← match decodeWallet walletOpt with
    | .ok w => pure w
    | .error e => IO.eprintln e; return 1
  let msg ←
    if hexMode then
      let hex ← IO.FS.readFile inPath
      match decodeHex hex with
      | some m => pure m
      | none => IO.eprintln s!"Invalid hex input in {inPath}"; return 1
    else
      IO.FS.readBinFile inPath
  let rom := buildSignerRom msg wallet
  IO.FS.writeBinFile outGb rom
  let parsed := parseTxMessage msg wallet
  let hchk := calcHeaderChecksum rom
  let verStr := match parsed with
    | some p => reprStr p.version
    | none   => "INVALID"
  let ixStr := match parsed with
    | some p => s!"{p.numIx} ix"
    | none   => "-"
  IO.println s!"Emitted {outGb}: {rom.size} B | msg={msg.size} B | parsed={verStr} ({ixStr}) | hdrChk=0x{Nat.toDigits 16 hchk.toNat |> String.ofList}"
  return 0

private def usage : IO UInt32 := do
  IO.eprintln "Usage: lean-gb-signer [--self-test]"
  IO.eprintln "       lean-gb-signer (--emit-hex | --emit-bin) [--wallet-hex <64-hex>] <in> <out.gb>"
  return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] | [] => runSelfTest
  | ["--emit-hex", inPath, outGb] => emitOne true inPath outGb none
  | ["--emit-hex", inPath, outGb, "--wallet-hex", w] => emitOne true inPath outGb (some w)
  | ["--emit-hex", "--wallet-hex", w, inPath, outGb] => emitOne true inPath outGb (some w)
  | ["--emit-bin", inPath, outGb] => emitOne false inPath outGb none
  | ["--emit-bin", inPath, outGb, "--wallet-hex", w] => emitOne false inPath outGb (some w)
  | ["--emit-bin", "--wallet-hex", w, inPath, outGb] => emitOne false inPath outGb (some w)
  | _ => usage
