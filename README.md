# lean-gb-signer

Hardware wallets routinely ask users to blind-sign multi-instruction Solana transactions because parsing variable-length Legacy, V0 Address Lookup Table (ALT), V1, and Post-Quantum V2 messages on constrained devices is error-prone. `lean-gb-signer` is a Lean 4 (`v4.37.1`, pure standard library, zero external packages) compiler that emits standalone 32 KB MBC0 Nintendo Game Boy (`.gb`) clear-signer cartridges for all four Solana message formats, with 19 kernel-checked proofs covering cartridge integrity, every critical LR35902 parser and approval-gate subroutine, canonical compact-u16 decoding, trailing-byte rejection, and multi-page signing safety.

The exact same unmodified 32 KB `.gb` cartridge runs both on original Game Boy / ModRetro Chromatic hardware and live on-chain inside the included 19,896 B sBPFv3 Game Boy emulator ([emulator/build/gameboy.so](emulator/build/gameboy.so)) on unmodified Agave 4.5.0.

![Live Agave 4.5.0 on-chain Game Boy clear-signer frames](build/lean_gb_signer_showcase.png)

## How Clear Signing Works on the Cartridge

At boot, the Game Boy ROM parses the embedded Solana message at `0x4000` (length at `0x3FFE..0x3FFF`) against the 32-byte wallet public key stored at `0x3FDC..0x3FFB` (never derived from key 0 of the transaction). It validates the message version, header bounds, required-signer membership, all instruction headers and account indices (up to 16 instructions; zero or more than 16 instructions are rejected), V0 Address Lookup Table totals (`totalKeys <= 256`, hard-rejecting `progIdx >= numStaticKeys`), and exact end-of-buffer consumption with zero trailing bytes.

Each instruction is classified into a 16-slot summary table (`0xC140..0xC53F`) covering System Program (`CreateAccount`, `Transfer`, `Allocate`, and `Assign` flagged `DANGER`), SPL Token and Token-2022 (`Transfer`, `TransferChecked`, `Burn` and `BurnChecked` flagged `WARN`, and `Approve`, `ApproveChecked`, `SetAuthority`, and `CloseAccount` flagged `DANGER`), Compute Budget, Memo v1/v2, and `UNKNOWN PROG` with 8-byte program prefix, account role bits, and raw payload preview. When a transaction has multiple instructions, the user pages through every instruction with D-pad Right/Left (`PG k/N`); pressing A before reaching and viewing the final page stays locked, any `DANGER` or `WARN` flag stays sticky across page switches, and invalid or non-signer transactions permanently block approval.

## Formally Verified Theorems (19 Total)

All 19 proofs live across [LeanGB/Proofs.lean](LeanGB/Proofs.lean), [LeanGB/ProofsByte.lean](LeanGB/ProofsByte.lean), [LeanGB/ProofsCompactU16.lean](LeanGB/ProofsCompactU16.lean), [LeanGB/ProofsTrailing.lean](LeanGB/ProofsTrailing.lean), and [LeanGB/Lr35902.lean](LeanGB/Lr35902.lean). The repository has zero `sorry`, zero custom axioms, zero `native_decide`, and zero `bv_decide`. Every theorem depends strictly on a subset of the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.

| Group | Theorem | Verified Property | Axioms |
| --- | --- | --- | --- |
| Cartridge | `rom_size_32768` | Emitted `.gb` cartridge length is always `32768` bytes | `[propext, Classical.choice, Quot.sound]` |
| Cartridge | `rom_header_checksum_ok` | Header byte `0x014D` satisfies the Nintendo complement checksum over `0x0134..0x014C` | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `versionDispatch_rom_bytes_correct` | Executing `emitVersionDispatch` (19 B at `0x0160`) matches `SolanaTx.classifyVersion` for all 256 leading bytes | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `configMask_rom_bytes_correct` | Executing `emitConfigMaskCheck` (58 B at `0x0180`) matches `SolanaTx.parseConfigMask` for all `2^32` 32-bit LE masks | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `checkedAdvance_rom_bytes_correct` | Executing `emitCheckedAdvance` (21 B at `0x01C0`) clears Carry iff `HL + BC < 65536` and `HL + BC <= DE`, rejecting 16-bit wraparound and OOB reads | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `checkExactEnd_rom_bytes_correct` | Executing `emitCheckExactEnd` (12 B at `0x01E0`) clears Carry iff `HL == DE`, rejecting trailing or short buffers | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `compactU16_rom_bytes_correct` | Executing `emitCompactU16` (91 B at `0x0200`) matches canonical 1/2/3-byte `decodeCompactU16` (`0..65535`) with in-routine bounds checks | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `approvalGate_rom_bytes_correct` | Executing `emitApprovalGate` (38 B at `0x0260`) clears Carry iff `status == 0x01`, `walletIsSigner == 1`, `numIx > 0`, and `curPage == maxViewed == numIx - 1` | `[propext, Classical.choice, Quot.sound]` |
| Parser Spec | `compactU16_roundtrip_65536` | `encodeCompactU16` and `decodeCompactU16` round-trip every value `0..65535` with exact consumed length | `[propext, Classical.choice, Quot.sound]` |
| Parser Spec | `compactU16_rejects_overlong_2` | `decodeCompactU16` rejects non-canonical 2-byte encodings (`b0 >= 0x80`, `b1 == 0`) | `[propext, Classical.choice, Quot.sound]` |
| Parser Spec | `compactU16_rejects_overlong_3` | `decodeCompactU16` rejects non-canonical 3-byte encodings (`b0, b1 >= 0x80`, `b2 == 0`) | `[propext, Classical.choice, Quot.sound]` |
| Parser Spec | `compactU16_rejects_gt_65535` | `decodeCompactU16` rejects 3-byte encodings with `b2 >= 0x04` (values above `65535`) | `[propext, Classical.choice, Quot.sound]` |
| Parser Spec | `checkedAdvance_rejects_wraparound` | `checkedAdvance` returns `none` whenever `pos + len > 65535` | `[propext, Classical.choice, Quot.sound]` |
| Parser Spec | `parseTxMessage_rejects_trailing_bytes` | Appending any trailing byte to a valid transaction message causes `parseTxMessage` to return `none` across Legacy, V0, V1, and V2 | `[propext, Classical.choice, Quot.sound]` |
| State Machine | `cannot_approve_before_all_pages_viewed` | `stepClearSigner` cannot transition to `.approved` while `curPage + 1 < numIx` or `maxViewedPage + 1 < numIx` | `[propext, Classical.choice, Quot.sound]` |
| State Machine | `cannot_approve_if_not_signer` | `stepClearSigner` cannot transition to `.approved` when `walletIsSigner = false` | `[propext]` |
| State Machine | `cannot_approve_invalid_tx` | `stepClearSigner` cannot transition to `.approved` when `txValid = false` | `[propext]` |
| State Machine | `cannot_approve_invalid_tx_trace` | Any sequence of navigation and button inputs preserves non-approval when `txValid = false` | `[propext]` |
| State Machine | `danger_flag_sticky` | Any sequence of navigation and button inputs preserves `stickyDanger = true` once latched | none |

The six verified LR35902 byte lists (`emitVersionDispatch`, `emitConfigMaskCheck`, `emitCheckedAdvance`, `emitCheckExactEnd`, `emitCompactU16`, and `emitApprovalGate`) proven above are the exact constants patched into `0x0160..0x029F` of the 32 KB cartridge by `buildSignerRom`. Bank 0 code ends at `0x1537` (`4,759 B` main program at `0x02A0`), leaving over `10.5 KB` free in Bank 0.

## WRAM Layout

The 8 KB WRAM map (`0xC000..0xDFFF`) keeps `0xC100..0xC13F` (64 B) and `0xC540..0xDF7F` (6,720 B) contiguous and untouched so on-device Ed25519 + SHA-512 signing can be added without moving the parser layout:

- `0xC000..0xC01F` (32 B): Status, version, header counts, active page summary mirror (`amount`, `toAddr8`, `blockhash8`).
- `0xC020..0xC0FF` (224 B): Parser cursors, ALT counts, `walletIsSigner` (`0xC048`), `curPage` (`0xC049`), `maxViewed` (`0xC04A`), `stickyDanger` (`0xC04B`), `stickyWarn` (`0xC04C`), and row formatting scratch.
- `0xC100..0xC13F` (64 B): Reserved for 64-byte Ed25519 signature (`R || S`).
- `0xC140..0xC53F` (1,024 B): 16 x 64 B parsed instruction summary slots.
- `0xC540..0xDF7F` (6,720 B): Contiguous scratchpad reserved for on-device SHA-512 and Ed25519 arithmetic.
- `0xDF80..0xDFFF` (128 B): Reserved stack area.

## Live Agave 4.5.0 Verification Results

All 7 ROMs were verified both against the reference LR35902 emulator (`python3 test_and_demo.py --emit`: `7/7 PASSED`) and live on-chain against an ephemeral `solana-test-validator 4.5.0` running [emulator/build/gameboy.so](emulator/build/gameboy.so) (`node run_live_agave.mjs`: `7/7 PASSED`, program ID `7o6AAr6FdSB4XNTkGpTJMnZ4Q63igcU5SwAW1kgfuCGU`, `19,896 B` ELF, `0/23,040` pixel diffs and exact WRAM match on every frame). The standalone emulator suite (`python3 emulator/test_gameboy.py`) also passed all ISA, 30-frame Space Invaders (`0/691,200` pixel diffs), edge-case (`6/6`), and adversarial (`13/13`) checks.

| ROM | Tx Fixture | Init CU | Frame 0 (Parse + Draw) | Interactive Frames (Agave 4.5.0) | Pixel Diffs |
| --- | --- | --- | --- | --- | --- |
| `build/signer_v2_pq.gb` | 164 B V2 PQ (`0x82`), `cfgMask=0x0C` (8 B), `1.5000 SOL` | 332 CU | 445,809 CU (10,773 insns, `st=0x01`) | F1 `BTN_A`: 76,981 CU (367 insns, `st=0xA1` APPROVED) | `0/23,040` (all 2 frames) |
| `build/signer_v1.gb` | 160 B V1 (`0x81`), `cfgMask=0x04` (4 B), `0.2500 SOL` | 332 CU | 450,556 CU (10,905 insns, `st=0x01`) | F1 `BTN_B`: 76,375 CU (350 insns, `st=0xB0` REJECTED) | `0/23,040` (all 2 frames) |
| `build/signer_legacy_multi_danger.gb` | 236 B 3-ix Legacy (ComputeBudget + SPL `Approve` DANGER + Transfer) | 332 CU | 454,465 CU (10,991 insns, `st=0x01`, PG 1/3) | F1 `BTN_A` blocked on PG 1/3 (65,395 CU, 43 insns, `st=0x01`); F2 Right PG 2/3 (176,389 CU); F3 Right PG 3/3 (175,036 CU); F4 `BTN_A` (76,979 CU, `st=0xA1`) | `0/23,040` (all 5 frames) |
| `build/signer_v0_alt.gb` | 236 B 2-ix V0 with ALT (`ALT#04` unresolved recipient) | 332 CU | 433,189 CU (10,391 insns, `st=0x01`, PG 1/2) | F1 Right PG 2/2 (174,988 CU, 3,081 insns, `st=0x01`); F2 `BTN_A` (76,979 CU, `st=0xA1`) | `0/23,040` (all 3 frames) |
| `build/signer_attack_badmask.gb` | 164 B V2 (`0x82`), illegal `cfgMask=0x01` | 332 CU | 320,556 CU (7,307 insns, `st=0xEE`) | F1 `BTN_A`: 63,887 CU (5 insns, `st=0xEE` BLOCKED) | `0/23,040` (all 2 frames) |
| `build/signer_attack_trailing.gb` | 165 B V2 (`0x82`) + 1 trailing byte `0xFF` | 332 CU | 363,439 CU (8,496 insns, `st=0xEE`) | F1 `BTN_A`: 63,887 CU (5 insns, `st=0xEE` BLOCKED) | `0/23,040` (all 2 frames) |
| `build/signer_attack_notsigner.gb` | 164 B V2 (`0x82`), wallet pubkey absent from required signers | 332 CU | 364,784 CU (8,540 insns, `st=0xEE`) | F1 `BTN_A`: 63,887 CU (5 insns, `st=0xEE` BLOCKED) | `0/23,040` (all 2 frames) |

Generated visual artifacts:
- [build/lean_gb_signer_showcase.png](build/lean_gb_signer_showcase.png): `1032x1560`, 6-panel grid rendered directly from live Agave 4.5.0 framebuffers.
- [build/lean_gb_v2_approve.gif](build/lean_gb_v2_approve.gif): `480x432`, animated V2 PQ ready-to-approved transition.

## Project Layout

- `LeanGB/SolanaTx.lean`: Pure Lean 4 multi-version parser, instruction classifier (`SystemProgram`, `SPL Token`, `Token-2022`, `ComputeBudget`, `Memo v1/v2`, `UNKNOWN PROG`), `parseConfigMask`, canonical 1/2/3-byte `decodeCompactU16`, and `ClearSignerState` state machine.
- `LeanGB/Lr35902.lean`: Sharp LR35902 operational semantics (`CpuState`, `step`, `runFuel`), two-pass ROM assembler, and 32 KB MBC0 header/checksum finalizer.
- `LeanGB/SignerRom.lean`: The 6 formally verified low-ROM subroutines (`0x0160..0x029F`), multi-instruction parser and classifier (`addrMain` at `0x02A0`), 54-tile 8x8 bitmap font, lamport/token formatter, multi-page JOYP loop, and `buildSignerRom`.
- `LeanGB/Proofs.lean`, `LeanGB/ProofsByte.lean`, `LeanGB/ProofsCompactU16.lean`, `LeanGB/ProofsTrailing.lean`: All 19 kernel-checked proofs.
- `Main.lean`: CLI (`lake exe lean-gb-signer --self-test | (--emit-hex | --emit-bin) [--wallet-hex <64-hex>] <in> <out.gb>`). When `--wallet-hex` is omitted, it defaults to the fixed RFC 8032 test public key (`d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a`).
- `gen_tx_fixtures.mjs`, `test_and_demo.py`, `run_live_agave.mjs`: Fixture generator (all 7 messages), reference LR35902 verifier + showcase renderer, and live Agave 4.5.0 on-chain verification harness.
- `emulator/` and `common/`: Standalone 19,896 B sBPFv3 Game Boy emulator (`gameboy.so`), Python reference emulator (`ref_gameboy.py`), and sBPFv3 ELF assembler/simulator.

## Hardware Compatibility (ModRetro Chromatic / DMG)

Each emitted `.gb` file is a standard 32 KB MBC0 ROM with no banking, the official 48-byte Nintendo boot logo at `0x0104..0x0133`, valid header checksum at `0x014D`, valid global checksum at `0x014E..0x014F`, unsigned `0x8000` tile data, standard `0x9800` BG tilemap (`LCDC = 0x91`, `BGP = 0xE4`), VBlank interrupt wake (`IE = 0x01; EI; HALT`), and active-low `0xFF00` JOYP polling. It can be flashed directly to a 32 KB MBC0 cartridge for original Game Boy (DMG), Game Boy Color, or ModRetro Chromatic hardware.

## Honest Scope & Caveats

This release covers full multi-instruction clear-signing parsing, risk classification, multi-page approval locking, and 19 pure-kernel Lean 4 proofs for the cartridge and critical LR35902 parser/gate routines. It does not yet perform Ed25519 scalar multiplication or ML-DSA-44 signature generation on the 8-bit LR35902 CPU (WRAM `0xC100..0xC13F` and `0xC540..0xDF7F` are reserved for on-device Ed25519 + SHA-512 in a follow-up step). The outer LR35902 traversal, instruction classification, and tilemap rendering routines in `LeanGB/SignerRom.lean` are verified end-to-end across all 7 real and adversarial transactions on both `ref_gameboy.py` and live Agave 4.5.0 rather than refined to machine code inside Lean.

## Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd gameboy
lake build
lake exe lean-gb-signer --self-test
node gen_tx_fixtures.mjs
python3 test_and_demo.py --emit
python3 emulator/test_gameboy.py
node run_live_agave.mjs
```
