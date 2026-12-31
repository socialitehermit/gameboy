# lean-gb-signer

A formally verified Lean 4 (`v4.37.1`, pure stdlib, zero external packages) compiler that emits standalone 32 KB MBC0 Nintendo Game Boy (`.gb`) clear-signer ROMs for Solana transactions: Legacy, V0, V1 (`0x81`), and Post-Quantum V2 (`0x82`, SIMD-0759).

The exact same unmodified 32 KB `.gb` cartridge runs both on real DMG / ModRetro Chromatic hardware and live on-chain inside the existing sBPFv3 Game Boy emulator ([emulator/build/gameboy.so](emulator/build/gameboy.so), 19,896 B ELF) on unmodified Agave 4.5.0.

![Live Agave 4.5.0 on-chain Game Boy clear-signer frames](build/lean_gb_signer_showcase.png)

## What Is Formally Verified

All proofs live in [LeanGB/Proofs.lean](LeanGB/Proofs.lean) and [LeanGB/Lr35902.lean](LeanGB/Lr35902.lean) with **zero `sorry`** and **zero custom axioms**. Every theorem below depends only on the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]` (no `native_decide`, no `Lean.ofReduceBool`):

| Theorem | Scope | Axioms |
| --- | --- | --- |
| `rom_size_32768` | Emitted `.gb` cartridge length is always `32768` bytes | `[propext, Classical.choice, Quot.sound]` |
| `rom_header_checksum_ok` | Header byte `0x014D` satisfies the Nintendo complement checksum over `0x0134..0x014C` | `[propext, Classical.choice, Quot.sound]` |
| `versionDispatch_rom_bytes_correct` | Executing the exact emitted 19-byte LR35902 routine `emitVersionDispatch` matches `SolanaTx.classifyVersion` for all 256 possible leading bytes `b : UInt8` | `[propext, Classical.choice, Quot.sound]` |
| `configMask_rom_bytes_correct` | Executing the exact emitted 58-byte LR35902 routine `emitConfigMaskCheck` matches `SolanaTx.parseConfigMask` for all `2^32` possible 32-bit LE masks (rejects `0b01`, `0b10`, and any nonzero bit in `5..31`, computes exact config byte length `0..20`, and advances `HL` by 4) | `[propext, Classical.choice, Quot.sound]` |
| `compactU16_rejects_overlong` | `decodeCompactU16` rejects non-canonical 2-byte encodings (`b0 >= 0x80` with `b1 == 0`) | `[propext, Classical.choice, Quot.sound]` |
| `compactU16_roundtrip` | `encodeCompactU16` and `decodeCompactU16` round-trip canonical values `0..16383` with exact consumed length | `[propext, Classical.choice, Quot.sound]` |
| `invalid_tx_blocks_approval` | `stepApproval .invalidTx joy != .approved` for every joypad mask `joy : UInt8` | `[propext, Classical.choice, Quot.sound]` |
| `invalid_tx_blocks_approval_trace` | Any sequence of joypad frames leaves `.invalidTx` unchanged | `[propext, Classical.choice, Quot.sound]` |

The exact byte sequences `emitVersionDispatch` (19 B at `0x0160`), `emitConfigMaskCheck` (58 B at `0x0180`), and `emitCompactU16` (36 B at `0x01C0`) proven in `LeanGB/Proofs.lean` are the same constants patched into the final 32 KB cartridge by `buildSignerRom`.

## Project Layout

- `emulator/`: Full 19,896 B sBPFv3 Nintendo Game Boy emulator (`gameboy.so`, Sharp LR35902 CPU + 160x144 2bpp DMG PPU, reference emulator, and ROM tests).
- `common/`: Minimal pure-Python sBPFv3 ELF assembler (`sbpf.py`) and Agave-calibrated VM (`sbpf_sim.py`).

- `LeanGB/SolanaTx.lean`: Pure Lean 4 reference parser and state machine for Legacy, V0, V1, and V2 (`0x82`) messages, `parseConfigMask`, `decodeCompactU16`, `SystemProgram::Transfer` and SPL Token `Transfer` recognition, and `stepApproval`.
- `LeanGB/Lr35902.lean`: Operational semantics (`CpuState`, `step`, `runFuel`), two-pass LR35902 builder, and 32 KB MBC0 `.gb` header/checksum finalizer with size and checksum theorems.
- `LeanGB/SignerRom.lean`: Verified subroutine byte lists, WRAM layout (`0xC000..0xC03F`), 54-tile 8x8 bitmap font (1bpp expanded to 2bpp at boot), 64-bit decimal lamport-to-SOL formatter, interactive JOYP loop, and `buildSignerRom`.
- `LeanGB/Proofs.lean`: Kernel-checked proofs of all 8 theorems above.
- `Main.lean`: CLI (`lake exe lean-gb-signer --self-test | --emit-hex | --emit-bin`).
- `gen_tx_fixtures.mjs`: Builds 4 real Solana message fixtures (`v2_pq` via `compileV2Message`, `v1`, `legacy`, and adversarial `attack_badmask` with illegal `configMask = 0x01`).
- `test_and_demo.py`: Verifies all 4 emitted ROMs against [emulator/ref_gameboy.py](emulator/ref_gameboy.py) and renders `build/lean_gb_signer_showcase.png` and `build/lean_gb_v2_approve.gif` from live Agave 4.5.0 framebuffers.
- `run_live_agave.mjs`: Deploys `gameboy.so` to an ephemeral Agave 4.5.0 validator and executes all 4 ROMs on-chain with bit-exact pixel and WRAM checks.

## Live Agave 4.5.0 Verification Results

Program deployed during verification: `9s7yC5LjTE3Ps2cntJJ8eYcivRuJfntUTvzBuhiGPBYC` (`19,896 B` sBPFv3 ELF).
Reference emulator suite (`test_and_demo.py`): `4/4 PASSED`.
Live Agave 4.5.0 suite (`run_live_agave.mjs`): `4/4 PASSED`, `0/23,040` pixel diffs on every frame, exact WRAM match on every frame.

| ROM | Tx Message | Init CU | Frame 0 (Parse + Draw) | Frame 1 (Joypad Action) | Pixel Diffs |
| --- | --- | --- | --- | --- | --- |
| `build/signer_v2_pq.gb` | 164 B V2 PQ (`0x82`), `cfgMask=0x0C` (8 B), `1.5000 SOL` | 332 CU | 385,043 CU (9,097 insns, `st=0x01`) | 68,486 CU (136 insns, `BTN_A`, `st=0x01 -> 0xA1` APPROVED) | `0/23,040` (F0 & F1) |
| `build/signer_v1.gb` | 160 B V1 (`0x81`), `cfgMask=0x04` (4 B), `0.2500 SOL` | 332 CU | 389,579 CU (9,223 insns, `st=0x01`) | 68,665 CU (140 insns, `BTN_B`, `st=0x01 -> 0xB0` REJECTED) | `0/23,040` (F0 & F1) |
| `build/signer_legacy.gb` | 150 B Legacy, `2.0000 SOL` | 332 CU | 362,690 CU (8,484 insns, `st=0x01`) | 68,486 CU (136 insns, `BTN_A`, `st=0x01 -> 0xA1` APPROVED) | `0/23,040` (F0 & F1) |
| `build/signer_attack_badmask.gb` | 164 B V2 (`0x82`), illegal `cfgMask=0x01` | 332 CU | 309,117 CU (7,001 insns, `st=0xEE`) | 63,891 CU (5 insns, `BTN_A`, `st=0xEE -> 0xEE` BLOCKED) | `0/23,040` (F0 & F1) |

Generated media artifacts:
- `build/lean_gb_signer_showcase.png` (1032x1058, 2x2 grid of live Agave 4.5.0 frames)
- `build/lean_gb_v2_approve.gif` (animated V2 PQ ready to approved transition)

## Hardware Compatibility (ModRetro Chromatic / DMG)

Each emitted `.gb` file is a standard 32 KB MBC0 ROM with no banking, the official 48-byte Nintendo boot logo at `0x0104..0x0133`, valid header checksum at `0x014D`, valid global checksum at `0x014E..0x014F`, unsigned `0x8000` tile data, standard `0x9800` BG tilemap (`LCDC = 0x91`, `BGP = 0xE4`), VBlank interrupt wake on `HALT`, and active-low `0xFF00` JOYP reads. It can be flashed directly to a 32 KB MBC0 cartridge for original Game Boy (DMG), Game Boy Color, or ModRetro Chromatic hardware.

## Honest Scope & Caveats

This build delivers a formally verified clear-signing parser core and interactive approval UI that embeds the transaction message at ROM offset `0x4000` (with 2-byte LE length at `0x3FFE..0x3FFF`). It does **not** perform Ed25519 scalar multiplication or ML-DSA-44 signature generation/verification on the 8-bit LR35902 CPU, and the remaining LR35902 glue routines (hex/decimal formatting, tilemap drawing, and the outer message traversal loop in `LeanGB/SignerRom.lean`) are tested end-to-end against real transactions on both `ref_gameboy.py` and live Agave 4.5.0 rather than refined to machine code inside Lean.

## Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd gameboy
lake build
lake exe lean-gb-signer --self-test
node gen_tx_fixtures.mjs
lake exe lean-gb-signer --emit-hex build/tx_v2_pq.hex build/signer_v2_pq.gb
lake exe lean-gb-signer --emit-hex build/tx_v1.hex build/signer_v1.gb
lake exe lean-gb-signer --emit-hex build/tx_legacy.hex build/signer_legacy.gb
lake exe lean-gb-signer --emit-hex build/tx_attack_badmask.hex build/signer_attack_badmask.gb
python3 test_and_demo.py
```
