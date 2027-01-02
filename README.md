# lean-gb-signer

Hardware wallets routinely ask users to blind-sign multi-instruction Solana transactions because parsing variable-length Legacy, V0 Address Lookup Table (ALT), V1, and Post-Quantum V2 messages on constrained devices is error-prone. `lean-gb-signer` is a pure Lean 4 (`v4.37.1`, standard library only, zero external packages) compiler that emits standalone **32 KB MBC0** Nintendo Game Boy / ModRetro Chromatic (`.gb`) hardware-wallet cartridges with full multi-instruction clear-signing, **26 pure-kernel Lean 4 proofs**, and **clean-room 8-bit Sharp LR35902 RFC 8032 Ed25519 + SHA-512 signing** right inside the Game Boy CPU.

Live deployment: Solana mainnet-beta program `GameBoyCabB2d46jYHJtLF9njCQjzHFNd2KDZzEXBTwv`, with the interactive showcase at **https://gameboy.hrmt.cc/**. Deployed ROM accounts (`docs/deployment.json`): the 4-in-1 keyless signer cartridge `docs/roms/signer_multi4.gb` at `7Z2z8t2yrFxNrEB9kvrf1EJJRFT2LxpvDiMghsw7mmro` (slots `v2_pq`, `legacy_multi_danger`, `v0_alt`, and `v1`) and Tetris `docs/roms/gb_tetris.gb` at `5kXQHvdejMopY7P84RjdgZo8VdDCNPxZmCN8EWRqa1bu`.

The exact same unmodified 32 KB `.gb` cartridge boots on original 1989 Game Boy (DMG-01), runs at 8.38 MHz double-speed on Game Boy Color (CGB-001) and ModRetro Chromatic hardware, and executes live on-chain inside the included 46,920 B sBPFv3 Game Boy emulator ([emulator/build/gameboy.so](emulator/build/gameboy.so), supporting 32 KB MBC0 and 64 KB to 512 KB MBC1 cartridges) on unmodified Agave 4.5.0. State accounts support both full `22,560 B` buffers and `8,192 B` (`0.0214 SOL` rent) lossless 64-bit Zero-RLE compact slots whose `160x144` LCD framebuffer is reconstructed locally from VRAM and OAM. A full keyless V2 PQ Ed25519 signature executes ~17.5M LR35902 instructions (`~16.9M` for RFC 8032 signing plus the 8-round RAM scrub) at `~10.16 CU/insn` = `~178M CU`, streamed across `~170` pipelined 2-ix transactions.

The emulator also models scanline `LY` progression (456 T-cycles/line, 0..153), hardware VBlank interrupt delivery at `LY=144`, and an idle-loop fast-forward detector (repeated branch target with no memory write while interrupts are armed) that skips busy-wait spins straight to VBlank just like `HALT`. On **https://gameboy.hrmt.cc/** (desktop browser showcase), the top dock separates instant 60 FPS clear-signing simulation (`Signatures`) from the live Mainnet **Tetris (World) (Rev A)** (`docs/roms/gb_tetris.gb`, CRC `46DF91AD`) arcade (`Tetris`) sponsored by the community wallet `Compete…` (`Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA`). Five `8,192 B` Mainnet cabinets are pinned at the L1 program level to `gb_tetris.gb` and authority-locked to `Compete…`: visitors enter a leaderboard name to claim an open cabinet for one free Mainnet game (`14` frames batched per transaction), release the cabinet automatically on Game Over with their BCD score verified directly from on-chain RAM onto the live leaderboard, and can link a sending wallet in Step 1 before sending SOL to `Compete…` (`0.01 SOL ≈ 20 games`) to add more runs.

![Live Agave 4.5.0 on-chain Game Boy clear-signer and Ed25519 signing frames](build/lean_gb_signer_showcase.png)

## How Clear Signing & On-Device Ed25519 Work

At boot, the cartridge detects ModRetro Chromatic / GBC hardware via `KEY1` (`0xFF4D`), switches into 8.38 MHz double-speed mode, initializes a high-contrast DMG olive-green GBC palette (`0xFF68`/`0xFF69`), turns the LCD off during VBlank for hardware-safe VRAM writes, and parses the embedded Solana message at `0x4000..0x4FFF` (up to 4,096 B, length at `0x3FFE..0x3FFF`) against the 32-byte wallet public key at `0x3FDC..0x3FFB` (derived natively in Lean from `--seed-hex` or `--pass-hex`, or supplied via `--wallet-hex`, never read from key 0 of the transaction).

The parser validates all four Solana message formats (Legacy, V0 with ALTs up to 256 total keys and hard-rejection of `progIdx >= numStaticKeys`, V1 `0x81`, and Post-Quantum V2 `0x82`), enforces required-signer membership, rejects zero or more than 16 instructions, and enforces exact end-of-buffer consumption with zero trailing bytes. Each instruction is classified into a 16-slot table (`0xC140..0xC53F`) covering System Program, SPL Token, Token-2022, Compute Budget, Memo v1/v2, and `UNKNOWN PROG`, latching sticky `!DANGER!` and `!WARN!` flags across pages.

Users step through every instruction with rising-edge-debounced D-pad Right/Left (`PG k/N`). Pressing A calls the formally verified low-ROM approval gate at `0x0260`, which stays locked until every page has been viewed on a valid transaction where the wallet is a required signer. Once approved, the 8-bit LR35902 CPU computes a real 64-byte RFC 8032 Ed25519 signature (`R || S`) over the transaction message using the 32-byte ROM seed at `0x3FBC..0x3FDB`, or in keyless mode the 32-byte ephemeral seed at `0xCE20..0xCE3F`, writes the signature to WRAM `0xC100..0xC13F`, and displays `SIGNED! ED25519` along with the signature hex prefix (`S:...`) on screen.

## Keyless Mode and RAM Scrub

In keyless mode the cartridge stores 32 zero bytes at `0x3FBC..0x3FDB` and no private key; `stateless_rom_zero_seed` in [LeanGB/ProofsWipe.lean](LeanGB/ProofsWipe.lean) proves this for the empty-seed build. At boot the cartridge detects the all-zero seed and sets `wramKeyMode` (`0xC052`) to 1. After transaction approval it prompts for a 4-button passphrase, stores each accepted press in `edPassBuf` (`0xCE40`), hashes the four bytes with on-device SHA-512, and copies the first 32 bytes of the digest to the ephemeral signing seed at `0xCE20` (`edEphemeralSeed`). The Ed25519 signer hashes that 32-byte seed to derive the clamped scalar and nonce prefix. The embedded public key at `0x3FDC..0x3FFB` for the deployed cartridge is derived from the demo passphrase `UP, DOWN, LEFT, RIGHT`.

After every signature the Ed25519 signer tail-calls the 83-byte routine at `0x02A0` ([LeanGB/ScrubRom.lean](LeanGB/ScrubRom.lean)). The routine performs 8 rounds of noise seeded from `DIV` (`0xFF04`) and the boot/button-press entropy seed at `0xC050` over signing WRAM `0xC600..0xCEFF` and HRAM `0xFF80..0xFF9F` (2,336 bytes), then writes zeros over all 2,336 bytes and sets `wramScrubRounds` (`0xC051`) to 8. The 64-byte signature at `0xC100..0xC13F` is outside the scrub range and is preserved.

## 32 KB Cartridge & WRAM Architecture

Fitting full clear-signing, 8-bit streaming SHA-512, `GF(2^255 - 19)`, and constant-time Ed25519 inside the minimum 32 KB MBC0 cartridge (zero mapper, zero external RAM) uses four layout optimizations:

- **1 KB quarter-square table (`0x3A00..0x3DFF`):** Replaces slow bit-by-bit 8x8 multiply loops with 256-byte-aligned `floor((a+b)^2/4) - floor(|a-b|^2/4)` lookups.
- **3-level Karatsuba `fe_mul` + 2-level symmetric Karatsuba `fe_sq` + Bernstein 11-mul `fe_inv`:** 256-byte-aligned WRAM operands (`0xC600`, `0xC700`) and HRAM accumulators (`0xFF80..0xFF9F`, with `SP = 0xDFFE`) cut `fe_mul` from ~52k to ~21.1k instructions and `fe_sq` from ~29k to ~14.3k instructions.
- **12,288 B 16-table radix-16 precomputed comb (`0x5000..0x7FFF`):** Stores 16 x 8 affine multiples `(y+x, y-x, 2dxy)` of `65536^t * B`, computing `[r]B` in 64 constant-time mixed additions and 12 doublings with branchless `fe_cmov`/`fe_cswap` and constant-time bitwise `mod L`.
- **Single scalar multiplication:** Reuses the embedded wallet public key `A` at `0x3FDC` when hashing `k = SHA-512(R || A || M)`.

32 KB ROM map (`32,768 B`, `0x0143 = 0x80` DMG+GBC dual-mode, `0x0147 = 0x00` MBC0):
- `0x0160..0x02FF`: 7 formally verified low-ROM subroutines at fixed slots (6 parser/gate routines totaling 239 B, plus the 83 B RAM scrub at `0x02A0..0x02F2`).
- `0x0300..0x39CD`: Main parser, UI, ModRetro hardware init, streaming SHA-512, `GF(2^255-19)` (3-level Karatsuba `fe_mul` / 2-level symmetric Karatsuba `fe_sq`), and Ed25519 signer (`14,030 B` total for the main program, leaving `50 B` free before `0x3A00`).
- `0x3A00..0x3DFF`: 1,024 B quarter-square multiplication table.
- `0x3FB0..0x3FBB`: 4 x 16-bit LE multi-tx slot lengths (`0x3FB0..0x3FB7`) and `M4` magic (`0x3FB8..0x3FB9`).
- `0x3FBC..0x3FFF`: 32 B seed (`0x3FBC`, all zero in keyless mode), 32 B pubkey (`0x3FDC`), 2 B tx length (`0x3FFE`).
- `0x4000..0x4FFF`: Solana transaction message payload (up to 4,096 B).
- `0x5000..0x7FFF`: 12,288 B precomputed Ed25519 basepoint comb table.

WRAM map (`0xC000..0xDFFF`, 8 KB):
- `0xC000..0xC084`: Parser header, cursors, multi-page state, active page mirror, shared keyless/scrub state at `0xC050..0xC053` (entropy seed, scrub round counter, keyless mode flag, passphrase length), and `wramPrevPad` (`0xC084`).
- `0xC100..0xC13F`: 64-byte Ed25519 signature output (`R || S`).
- `0xC140..0xC53F`: 16 x 64 B parsed instruction summary slots.
- `0xC600..0xC8FF`: 256-byte-aligned `GF(2^255 - 19)` workspace (`feOpA`, `feOpB`, `feProd`, `feTmp0..4`).
- `0xC900..0xCAFF`: Streaming SHA-512 workspace (`H0..H7`, `a..h`, 128 B ring buffer `W[0..15]`).
- `0xCB00..0xCE1F`: Ed25519 extended point, comb selection, signed radix-16 digits, and `mod L` scratch.
- `0xCE20..0xCE3F`: 32 B ephemeral keyless signing seed (`edEphemeralSeed`).
- `0xCE40..0xCEFF`: Keyless passphrase buffer (`edPassBuf` at `0xCE40`) and the rest of the scrubbed signing range.
- `0xDF80..0xDFFF`: Stack (`SP = 0xDFFE`, keeping HRAM `0xFF80..0xFFFE` free; outside the scrub range).

## Formally Verified Theorems (26 Total)

All 26 proofs live across [LeanGB/Proofs.lean](LeanGB/Proofs.lean), [LeanGB/ProofsByte.lean](LeanGB/ProofsByte.lean), [LeanGB/ProofsCompactU16.lean](LeanGB/ProofsCompactU16.lean), [LeanGB/ProofsTrailing.lean](LeanGB/ProofsTrailing.lean), and [LeanGB/ProofsWipe.lean](LeanGB/ProofsWipe.lean), building on the LR35902 semantics in [LeanGB/Lr35902.lean](LeanGB/Lr35902.lean). The repository has zero `sorry`, zero custom axioms, zero `native_decide`, and zero `bv_decide`. Every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.

| Group | Theorem | Verified Property | Axioms |
| --- | --- | --- | --- |
| Cartridge | `rom_size_32768` | Emitted `.gb` cartridge length from `buildSignerRomWithSeed` is always `32768` bytes | `[propext, Classical.choice, Quot.sound]` |
| Cartridge | `rom_header_checksum_ok` | Header byte `0x014D` satisfies the Nintendo complement checksum over `0x0134..0x014C` | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `versionDispatch_rom_bytes_correct` | Executing `emitVersionDispatch` (19 B at `0x0160`) matches `SolanaTx.classifyVersion` for all 256 leading bytes | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `configMask_rom_bytes_correct` | Executing `emitConfigMaskCheck` (58 B at `0x0180`) matches `SolanaTx.parseConfigMask` for all `2^32` 32-bit LE masks | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `checkedAdvance_rom_bytes_correct` | Executing `emitCheckedAdvance` (21 B at `0x01C0`) clears Carry iff `HL + BC < 65536` and `HL + BC <= DE` | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `checkExactEnd_rom_bytes_correct` | Executing `emitCheckExactEnd` (12 B at `0x01E0`) clears Carry iff `HL == DE` | `[propext, Classical.choice, Quot.sound]` |
| LR35902 Bytes | `compactU16_rom_bytes_correct` | Executing `emitCompactU16` (91 B at `0x0200`) matches canonical 1/2/3-byte `decodeCompactU16` (`0..65535`) with bounds checks | `[propext, Classical.choice, Quot.sound]` |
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
| Cartridge | `rom_no_sram_header` | Emitted 32 KB header has `0x0147 = 0x00` (ROM ONLY) and `0x0149 = 0x00` (0 KB Save RAM) | `[propext, Classical.choice, Quot.sound]` |
| Keyless Mode | `stateless_rom_zero_seed` | Cartridge built with an empty seed stores `0x00` in all 32 bytes of `0x3FBC..0x3FDB` | `[propext, Classical.choice, Quot.sound]` |
| RAM Scrub | `scrub_rom_len_le_96` | `emitScrubSigningRam` is at most 96 bytes long (83 B actual, fits the `0x02A0..0x02FF` slot) | none |
| RAM Scrub | `scrub_no_static_sram_writes` | Decoded scrub instruction stream has no `0xEA`/`0x08` static writes to `0x0000..0x1FFF` or `0xA000..0xBFFF` | `[propext, Classical.choice]` |
| RAM Scrub | `scrub_phase1_noise_writes_all` | Phase 1 writes `DIV` OR `mem[0xC050]`-seeded noise to every byte of `0xC600..0xCEFF` and `0xFF80..0xFF9F` before zeroization | `[propext, Classical.choice, Quot.sound]` |
| RAM Scrub | `scrub_rom_bytes_correct` | Executing the exact routine zeroes `0xC600..0xCEFF` and `0xFF80..0xFF9F`, sets `0xC051 = 8`, and leaves all other addresses unchanged | `[propext, Classical.choice, Quot.sound]` |
| RAM Scrub | `scrub_rom_bytes_noninterference` | States agreeing outside the scrubbed range produce identical final memory after the scrub | `[propext, Classical.choice, Quot.sound]` |

## Historical Test-Validator & Cryptographic Verification Results (Agave 4.5.0, 22,544 B ELF era)

The on-chain results below are historical measurements from an ephemeral `solana-test-validator 4.5.0` run against the local `build/signer_*.gb` fixture cartridges and the earlier `22,544 B` ELF, prior to the `46,920 B` mainnet-beta deployment. Every cryptographic primitive and all 7 fixture cartridges were verified end to end:
- `tests/test_ed25519_tables.py`: `21/21 PASSED` (pure Lean SHA-512, RFC 8032 keypair & signing vectors 1 to 3, 12,288 B comb table generated in `55.6 ms`).
- `tests/test_sha512.py`: `12/12 PASSED` bit-exact against `hashlib.sha512` across empty, single-block, 111/112/127/128/129 B boundaries, and multi-chunk streaming.
- `tests/test_field25519.py`: `ALL PASSED` (`310` add/sub/neg, `50` mul, `33` sq, `11` canon, `9` inv, constant-time `fe_cmov` `400` insns and `fe_cswap` `496` insns).
- `tests/test_ed25519_sign.py`: `3/3 PASSED` bit-for-bit on RFC 8032 Test Vectors 1, 2, and 3 (`~39.3M` LR35902 instructions).
- `emulator/test_gameboy.py`: `ALL PASSED` on the upgraded `22,544 B` sBPFv3 ELF (`gb_isa_test.gb`, 30-frame `gb_invaders.gb` `0/691,200` pixel diffs, `6/6` edge cases, `17/17` adversarial checks, 64 KB 4-bank MBC1 + GBC `KEY1`/`STOP` test `gb_mbc1_test.gb` with `0/22,560` state diffs, synthetic busy-wait VBlank IRQ test, and 4 real Tetris boot frames + 2 steady frames bit-exact with the 1,959 B copyright screen rendered and steady-frame CU asserted < 150,000).
- `test_and_demo.py --emit`: `7/7 PASSED` on `ref_gameboy.py`, with all 3 signed Solana transactions verified by Node.js OpenSSL `crypto.verify('ed25519')`.
- `run_live_agave.mjs`: `7/7 PASSED` live on ephemeral `solana-test-validator 4.5.0` (`22,544 B` ELF, `0/23,040` pixel diffs and exact WRAM + 64-byte Ed25519 signature match verified by OpenSSL on every approved cartridge; signing batches use 34,000-insn steps to stay under the 1.4M CU tx cap).

| ROM | Tx Fixture | Init CU | Frame 0 (Parse + Draw) | Interactive & On-Chain Ed25519 Result (Agave 4.5.0) | Pixel Diffs |
| --- | --- | --- | --- | --- | --- |
| `build/signer_v2_pq.gb` | 164 B V2 PQ (`0x82`), `cfgMask=0x0C` (8 B), `1.5000 SOL` | 338 CU | 449,347 CU (10,806 insns, `st=0x01`) | `BTN_A`: full on-chain Ed25519 (`1,140` txs, `22.6s`, `40,034,783` insns, `st=0xA1`, OpenSSL verified `36fe04694db25728...`) | `0/23,040` (all frames) |
| `build/signer_v1.gb` | 160 B V1 (`0x81`), `cfgMask=0x04` (4 B), `0.2500 SOL` | 338 CU | 454,112 CU (10,938 insns, `st=0x01`) | F1 `BTN_B`: 76,951 CU (364 insns, `st=0xB0` REJECTED) | `0/23,040` (all frames) |
| `build/signer_legacy_multi_danger.gb` | 236 B 3-ix Legacy (ComputeBudget + SPL `Approve` DANGER + Transfer) | 338 CU | 458,804 CU (11,024 insns, `st=0x01`, PG 1/3) | F1 `BTN_A` blocked on PG 1/3 (`65,697 CU`); F2 Right PG 2/3 (`177,541 CU`); F3 release (`65,117 CU`); F4 Right PG 3/3 (`176,182 CU`); F5 `BTN_A` full on-chain Ed25519 (`1,161` txs, `28.7s`, `40,758,863` insns, `st=0xA1`, OpenSSL verified `7dfefb74580a98c7...`) | `0/23,040` (all frames) |
| `build/signer_v0_alt.gb` | 236 B 2-ix V0 with ALT (`ALT#04` unresolved recipient) | 338 CU | 437,023 CU (10,424 insns, `st=0x01`, PG 1/2) | F1 Right PG 2/2 (`176,114 CU`, 3,100 insns); F2 `BTN_A` full on-chain Ed25519 (`1,161` txs, `28.7s`, `40,743,600` insns, `st=0xA1`, OpenSSL verified `0b8ac9d13a7e0f83...`) | `0/23,040` (all frames) |
| `build/signer_attack_badmask.gb` | 164 B V2 (`0x82`), illegal `cfgMask=0x01` | 338 CU | 322,848 CU (7,342 insns, `st=0xEE`) | F1 `BTN_A`: 63,892 CU (5 insns, `st=0xEE` BLOCKED) | `0/23,040` (all frames) |
| `build/signer_attack_trailing.gb` | 165 B V2 (`0x82`) + 1 trailing byte `0x00` | 338 CU | 366,689 CU (8,531 insns, `st=0xEE`) | F1 `BTN_A`: 63,892 CU (5 insns, `st=0xEE` BLOCKED) | `0/23,040` (all frames) |
| `build/signer_attack_notsigner.gb` | 164 B V2 (`0x82`), wallet absent from required signers | 338 CU | 367,787 CU (8,575 insns, `st=0xEE`) | F1 `BTN_A`: 63,892 CU (5 insns, `st=0xEE` BLOCKED) | `0/23,040` (all frames) |

Generated visual artifacts:
- [build/lean_gb_signer_showcase.png](build/lean_gb_signer_showcase.png): `1032x1560`, 6-panel grid rendered directly from live Agave 4.5.0 framebuffers.
- [build/lean_gb_v2_approve.gif](build/lean_gb_v2_approve.gif): `480x432`, animated V2 PQ ready-to-signed transition.

## Project Layout

- `LeanGB/SolanaTx.lean`: Pure Lean 4 multi-version parser, instruction classifier, `parseConfigMask`, canonical 1/2/3-byte `decodeCompactU16`, and `ClearSignerState` state machine.
- `LeanGB/Lr35902.lean`: Sharp LR35902 operational semantics (`CpuState`, `step`, `runFuel`), two-pass ROM builder, and 32 KB `.gb` header/checksum finalizer.
- `LeanGB/Sha512Rom.lean`: Clean-room 8-bit LR35902 streaming SHA-512 with unrolled word/shift helpers.
- `LeanGB/Field25519Rom.lean`: Clean-room 8-bit `GF(2^255 - 19)` (3-level Karatsuba `fe_mul`, 2-level symmetric Karatsuba `fe_sq`, + 1 KB quarter-square table).
- `LeanGB/Ed25519Tables.lean`: Pure Lean 4 SHA-512, RFC 8032 keypair/signing reference, and 12,288 B 16-table radix-16 comb generator.
- `LeanGB/Ed25519SignRom.lean`: Clean-room 8-bit LR35902 constant-time RFC 8032 Ed25519 signer.
- `LeanGB/SignerRom.lean`: Verified low-ROM subroutines, multi-instruction parser, boot and keyless state, 4-button passphrase entry, ModRetro Chromatic hardware init, UI, and `buildSignerRomWithSeed`.
- `LeanGB/ScrubRom.lean`: Verified 83 B LR35902 8-round signing-RAM scrub routine and fixed scrub/keyless WRAM constants.
- `LeanGB/Proofs.lean`, `LeanGB/ProofsByte.lean`, `LeanGB/ProofsCompactU16.lean`, `LeanGB/ProofsTrailing.lean`, `LeanGB/ProofsWipe.lean`: All 26 pure-kernel Lean 4 proofs.
- `Main.lean`: CLI (`lake exe lean-gb-signer --self-test | (--emit-hex | --emit-bin) [--stateless] [--pass-hex <hex>] [--seed-hex <64-hex>] [--wallet-hex <64-hex>] <in> <out.gb>`).
- `tests/`: Standalone bit-exact unit suites for `Ed25519Tables`, `Sha512Rom`, `Field25519Rom`, and RFC 8032 `Ed25519SignRom`.
- `emulator/` and `common/`: Standalone `46,920 B` sBPFv3 Game Boy emulator (`gameboy.so`) supporting `8,192 B` Zero-RLE compact and `22,560 B` full `StateAcct` accounts, ROM/authority pinning, 32 KB MBC0 and 64 KB to 512 KB MBC1 cartridges, GBC `KEY1`/`STOP`, scanline `LY`/VBlank IRQ, and idle-loop fast-forward, plus Python reference oracle (`ref_gameboy.py`) and sBPFv3 assembler/simulator.
- `functions/` and `migrations/`: Cloudflare Pages Functions and D1 schema powering the `Compete…` sponsored Mainnet Tetris arcade, 1:1 sender-wallet credit ledger, and verified on-chain leaderboard.
- `docs/roms/signer_multi4.gb`: 32 KB 4-in-1 keyless signer cartridge (slots `v2_pq`, `legacy_multi_danger`, `v0_alt`, and `v1`), deployed on Solana mainnet-beta as a 32 KB RomAcct `7Z2z8t2yrFxNrEB9kvrf1EJJRFT2LxpvDiMghsw7mmro` (`docs/deployment.json`).
- `docs/roms/gb_tetris.gb`: 32 KB Tetris (World) (Rev A) cartridge (CRC `46DF91AD`) for the showcase; deployed on Solana mainnet-beta as a 32 KB RomAcct `5kXQHvdejMopY7P84RjdgZo8VdDCNPxZmCN8EWRqa1bu` (`docs/deployment.json`).

## Verification & Security Model

- **Key material:** Default seeded builds embed RFC 8032 test-vector seeds for public demonstration. Keyless builds (`--stateless` or `--pass-hex`) store 32 zero bytes at `0x3FBC..0x3FDB`; the deployed `signer_multi4.gb` is keyless. Production builds supply their own seed offline via `--seed-hex`.
- **Verification scope:** The 26 Lean 4 kernel proofs cover cartridge size/checksum, header zero SRAM, keyless zero seed, the 7 low-ROM LR35902 routines at the byte level (version dispatch, config mask, checked advance, exact end, compact-u16, approval gate, and RAM scrub), canonical compact-u16, trailing-byte rejection on the Lean reference parser, and the clear-signing state machine. The outer traversal/UI code and the 8-bit SHA-512 / Ed25519 routines are verified end to end against RFC 8032, OpenSSL `crypto.verify('ed25519')`, `ref_gameboy.py`, and live Agave 4.5.0.
- **Hardware I/O:** The `.gb` cartridge embeds the transaction at `0x4000..0x4FFF`, writes the 64-byte signature to WRAM `0xC100..0xC13F`, and displays the signature prefix on screen. Game Link Cable transport is a separate hardware integration layer.
- **Signing algorithms:** Post-Quantum V2 (`0x82`) transactions are clear-signed and Ed25519-signed; ML-DSA-44 on-device signing is outside this cartridge's instruction set.
- **Web showcase:** The `Signatures` view runs the clear-signer cartridges in local 60 FPS simulation after verifying on-chain ROM SHA-256 digests (`docs/deployment.json`). The `Tetris` view runs live on Solana Mainnet across five authority-locked `8,192 B` Zero-RLE `StateAcct` cabinets sponsored by `Compete…`, matches 1:1 SOL deposits by registered sending wallet with Ed25519 signature recovery across browsers, pins the vendored `@solana/web3.js` bundle by SHA-256, and enforces a self-only Content-Security-Policy.

## Scope & Security Model

- **Keyless passphrase entropy:** The 4-press keyless demo passphrase accepts six buttons per press (`R`, `L`, `U`, `D`, `A`, `B`), so single-button sequences total 6^4 = 1,296 (63^4 stored sequences if simultaneous button chords are counted). The wallet public key is in the ROM at `0x3FDC..0x3FFB`, so anyone holding the cartridge or knowing the address can brute-force the passphrase. The demo passphrase is public and the derived address is not intended for custody of funds.
- **Scrub excludes the stack:** The scrub range (`0xC600..0xCEFF` and `0xFF80..0xFF9F`) does not include the CPU stack at `0xDF80..0xDFFF`, which the SHA-512 and Ed25519 code pushes to.
- **Proof coverage boundary:** The machine-code-level proofs cover the core routines (version dispatch, config mask, compact-u16, checked advance, exact end, approval gate, and scrub). The trailing-byte rejection theorem is on the Lean reference parser, not the ROM's machine code.

## Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd gameboy
lake build
lake exe lean-gb-signer --self-test
python3 tests/test_ed25519_tables.py
python3 tests/test_sha512.py
python3 tests/test_field25519.py
python3 tests/test_ed25519_sign.py
python3 emulator/test_gameboy.py
node gen_tx_fixtures.mjs
python3 test_and_demo.py --emit
node run_live_agave.mjs
```

## 3D Model Credits

- **ModRetro Chromatic shell & buttons (`docs/assets/modretro.glb`):** Converted from ModRetro's open-source Chromatic CAD release.
- **Game Boy cartridge (`docs/assets/cartridge.glb`):** [Gameboy Cartridge](https://sketchfab.com/3d-models/gameboy-cartridge-7c0160c8097a43e0a5e146bf4d7e01a1) by Karolina D, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
