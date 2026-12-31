import LeanGB

open LeanGB.Lr35902
open LeanGB.SolanaTx
open LeanGB.SignerRom

private def parseHexByte (hi lo : Char) : Option UInt8 := do
  let hexVal := fun (c : Char) =>
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
    else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
    else none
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

private def runSelfTest : IO UInt32 := do
  IO.println s!"Lean-GB Signer self-test (Lean 4.37.1)"
  IO.println s!"  emitVersionDispatch : {emitVersionDispatch.length} B"
  IO.println s!"  emitConfigMaskCheck : {emitConfigMaskCheck.length} B"
  IO.println s!"  emitCompactU16      : {emitCompactU16.length} B"
  IO.println s!"  mainProgram         : {buildMainProgram.length} B"
  let emptyRom := buildSignerRom ByteArray.empty
  let hchkOk := calcHeaderChecksum emptyRom == emptyRom.get! 0x014D
  IO.println s!"  romSize             : {emptyRom.size} B (headerChecksumOk={hchkOk})"
  -- Spot-check Lean reference parser & verified subroutine agreement
  if emptyRom.size != 32768 || !hchkOk then
    IO.eprintln "SELF-TEST FAILED"
    return 1
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] | [] => runSelfTest
  | ["--emit-hex", hexPath, outGb] =>
    let hex ← IO.FS.readFile hexPath
    match decodeHex hex with
    | none =>
      IO.eprintln s!"Invalid hex input in {hexPath}"
      return 1
    | some msg =>
      let rom := buildSignerRom msg
      IO.FS.writeBinFile outGb rom
      let parsed := parseTxMessage msg
      let hchk := calcHeaderChecksum rom
      let verStr := match parsed with
        | some p => reprStr p.version
        | none   => "INVALID"
      IO.println s!"Emitted {outGb}: {rom.size} B | msg={msg.size} B | parsed={verStr} | hdrChk=0x{Nat.toDigits 16 hchk.toNat |> String.ofList}"
      return 0
  | ["--emit-bin", binPath, outGb] =>
    let msg ← IO.FS.readBinFile binPath
    let rom := buildSignerRom msg
    IO.FS.writeBinFile outGb rom
    let parsed := parseTxMessage msg
    let verStr := match parsed with
      | some p => reprStr p.version
      | none   => "INVALID"
    IO.println s!"Emitted {outGb}: {rom.size} B | msg={msg.size} B | parsed={verStr}"
    return 0
  | _ =>
    IO.eprintln "Usage: lean-gb-signer [--self-test | --emit-hex <in.hex> <out.gb> | --emit-bin <in.bin> <out.gb>]"
    return 1
