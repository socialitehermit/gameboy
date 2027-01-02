# Game Boy on Solana

This repository puts a full 8-bit Nintendo Game Boy (Sharp LR35902 CPU, 16 KB RAM, tile/window/sprite graphics, timers, VBlank interrupts, and cartridges up to 512 KB) inside a `46,920 B` Solana Mainnet program written directly in hand-assembled sBPFv3 bytecode, executing at **`10.16 CU` per CPU instruction**.

That VM runs three unmodified `.gb` cartridges stored in on-chain Solana accounts:

1. **1989 Tetris (`gb_tetris.gb`) and GrokBoy Bit Hopper (`gb_hopper.gb`) live on Solana Mainnet at `56 FPS`:** Five `8,192 B` compressed arcade cabinets live on Mainnet, shared across the `32 KB` 1989 Tetris ROM and a `2,048 B` native LR35902 port of `tracework1`'s GrokBoy **Bit Hopper** (`~77,000 CU` per active frame, half the compute of Tetris). The community gas wallet `Compete…` sponsors one free Mainnet game per player (`~0.001 SOL` in network fees per full Tetris game, or `~0.0005 SOL` for Bit Hopper), with per-game scores verified straight from on-chain Game Boy RAM onto each public leaderboard at **[gameboy.hrmt.cc](https://gameboy.hrmt.cc/)**.
2. **A `32 KB` keyless ModRetro / Game Boy hardware-wallet cartridge (`signer_multi4.gb`) compiled from pure Lean 4:** The exact same unmodified `32,768 B` `.gb` binary flashes onto a physical rewritable ModRetro Chromatic or 1989 DMG cartridge (no bank switching, zero save RAM) and runs on-chain inside `gameboy.so`. It parses Legacy, V0 (with Address Lookup Tables), V1, and Post-Quantum V2 (`0x82`, SIMD-0759) Solana transactions, derives an ephemeral signing key in RAM from your button presses, computes real RFC 8032 Ed25519 + SHA-512 on the 8-bit CPU, and wipes all `2,336 B` of signing RAM across 8 entropy passes before zeroing it, backed by **26 pure-kernel Lean 4 proofs**.

![Live Agave 4.5.0 on-chain Game Boy clear-signer and Ed25519 signing frames](build/lean_gb_signer_showcase.png)

## Live Mainnet Deployment & Verified Transactions

| Asset | Mainnet Address / Link | Notes |
| --- | --- | --- |
| **Web Arcade & Showcase** | [https://gameboy.hrmt.cc/](https://gameboy.hrmt.cc/) | Live Mainnet Tetris & Bit Hopper arcade + 60 FPS local clear-signing simulator |
| **Game Boy VM Program** | [`GameBoyCabB2d46jYHJtLF9njCQjzHFNd2KDZzEXBTwv`](https://solscan.io/account/GameBoyCabB2d46jYHJtLF9njCQjzHFNd2KDZzEXBTwv) | `46,920 B` sBPFv3 ELF (`emulator/build/gameboy.so`) |
| **Keyless Signer Cartridge** | [`7Z2z8t2yrFxNrEB9kvrf1EJJRFT2LxpvDiMghsw7mmro`](https://solscan.io/account/7Z2z8t2yrFxNrEB9kvrf1EJJRFT2LxpvDiMghsw7mmro) | `32,768 B` on-chain ROM (`docs/roms/signer_multi4.gb`) |
| **Tetris Cartridge** | [`5kXQHvdejMopY7P84RjdgZo8VdDCNPxZmCN8EWRqa1bu`](https://solscan.io/account/5kXQHvdejMopY7P84RjdgZo8VdDCNPxZmCN8EWRqa1bu) | `32,768 B` Tetris (World) (Rev A) ROM (`CRC 46DF91AD`) |
| **GrokBoy Bit Hopper Cartridge** | [`4tY8WZZ7uLVqmhoaddxEWnPevg6LmeNytHaA1kvqqDWa`](https://solscan.io/account/4tY8WZZ7uLVqmhoaddxEWnPevg6LmeNytHaA1kvqqDWa) | `2,048 B` LR35902 port of `tracework1`'s GrokBoy Bit Hopper (`docs/roms/gb_hopper.gb`) |
| **Arcade Gas Wallet (`Compete…`)** | [`Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA`](https://solscan.io/account/Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA) | Sponsors 1 free Mainnet game per player (`0.01 SOL ≈ 20 games` after) |
| **Mainnet V2 PQ Signature + Wipe** | [`4rcNPxVJrBy1ns…AgzJTV1N`](https://solscan.io/tx/4rcNPxVJrBy1nsN2nrPRvs7QkjSn2abNHnjDXHKZTdeqCemNBwcQ5dQZfc3keHwuz47GpscdfDg4d2HiAgzJTV1N) | `17,576,896` CPU instructions on Mainnet (`0.00132 SOL`, OpenSSL verified, `8/8` wipe passes) |
| **Mainnet Tetris Boot Tx** | [`4P4DKSuXdHfUuv…uraVS8mc4`](https://solscan.io/tx/4P4DKSuXdHfUuvDNQAPbpBpoVLpqgwb8FXo1vcD4Mg6K4NLxjvC8GUYNi8rSFuZsyxKuoMeCwZCX2LsuraVS8mc4) | 1-tx fast boot onto pre-warmed cabinet `7GLQHu…MYg7` |
| **Mainnet Tetris Game Over Tx** | [`VACzqxN3es1vct…4utkNo6R`](https://solscan.io/tx/VACzqxN3es1vctHW62ELVn57RQphmmN71GnDtSYyiyG5nJt1YBAVyjDp6b2ZmZLbyZVZbbqQA2upivU4utkNo6R) | Final tx of a 221-tx Mainnet game (`Score 298`, `3` lines) |

## How an 8-Bit 1989 CPU Runs at `56 FPS` on Solana Mainnet

Standard Rust or C emulators burn `35+ CU` per guest instruction on register spills, bounds checks, and frame rendering, and paying Solana rent on full `22,560 B` console state accounts costs `0.0584 SOL` per cabinet. Three layers bring the cost down to `10.16 CU` per instruction, `0.0214 SOL` refundable rent per cabinet, and zero input lag in the browser:

### 1. Hand-Assembled sBPFv3 Bytecode (`emulator/gen_gameboy_sbpf.py`)
The Solana program is emitted straight into raw 8-byte sBPFv3 instructions by a 261-line Python assembler (`common/sbpf.py`) with zero Rust, C, Anchor, or LLVM overhead. Hot Game Boy state (`A`, `F`, host `PC`, remaining step budget, ROM base, state pointer, and flat-ROM bounds) stays pinned in 64-bit sBPF registers inside a 16x unrolled fetch loop. Main opcodes dispatch in one hop through a 256-entry `.rodata` jump table while the 256 `0xCB` bit-ops decode from their bit patterns, multi-byte 8-bit arithmetic sequences fuse on the fly, CPU flag updates and 2bpp tile rows run on lookup tables (decoding 8 pixels in `5 CU`), and VBlank busy-wait loops fast-forward straight to the next frame just like `HALT`.

### 2. 8 KB Compressed Cabinets + Solana's Free 32 KB Scratch Heap
Everyone plays off the single shared `32 KB` Tetris ROM account. Each cabinet stores its console state compressed nearly 3x into an `8,192 B` account (`0.0214 SOL` refundable rent) using lossless 64-bit Zero-RLE, pinned at the L1 program level to the Tetris ROM and authority-locked to `Compete…`. During execution, `gameboy.so` unpacks the `16,800 B` console RAM and registers directly into Solana's free `32 KB` per-transaction scratch heap (`0x300000000`), runs at full uncompressed speed, and packs the delta back into `8 KB` while the browser reconstructs the `160x144` LCD image locally from VRAM and OAM.

### 3. Pre-Warmed Cabinets, Atomic Jito Bundles & Deterministic Prediction
Freed cabinets automatically pre-warm in the background to Frame `265` (the `TETRIS` title screen), letting new players boot in a single fast transaction (`~780 ms`) with random title-screen frame jitter for piece RNG. During play, the browser runs the identical LR35902 core locally at `56 FPS` (`0 ms` input lag) while streaming up to 5 ordered transactions (`30–35` frames) per atomic Jito bundle in a single Solana slot (`~450–650 ms`), verifying every local snapshot byte-for-byte against the authoritative on-chain `StateAcct`.

## How the 32 KB Keyless Wallet Cartridge Works

`lean-gb-signer` is written in pure Lean 4 (`v4.37.1`, standard library only, zero external packages) and compiles transaction fixtures or custom builds straight into standalone `32,768 B` MBC0 `.gb` cartridges.

### Clear Signing Across Legacy, V0, V1 & Post-Quantum V2
At boot, the cartridge switches Game Boy Color and ModRetro Chromatic hardware into `8.38 MHz` double-speed mode (`KEY1` at `0xFF4D`) while remaining backwards-compatible with original 1989 monochrome DMG hardware. The parser validates Legacy, V0 (with Address Lookup Tables up to 256 keys), V1 (`0x81`), and Post-Quantum V2 (`0x82`) messages against the embedded 32-byte wallet public key (`0x3FDC..0x3FFB`), enforces required-signer membership, rejects trailing bytes or overlong `compact-u16` lengths, and classifies up to 16 instructions across System Program, SPL Token, Token-2022, Compute Budget, and Memo v1/v2. Unknown programs or dangerous SPL approvals latch a sticky `!DANGER!` banner, and the formally verified approval gate at `0x0260` physically blocks signing until you scroll through every instruction page.

### Keyless Passphrase & 8-Pass Entropy RAM Wipe
In keyless mode (`--stateless`, used by the deployed `signer_multi4.gb`), the cartridge stores 32 zero bytes in the seed slot (`0x3FBC..0x3FDB`) and disables external Save RAM in the header (`0x0147 = 0x00`, `0x0149 = 0x00`), leaving zero secret bytes on the physical cartridge if lost or stolen. After you review all pages and press `A`, you enter a button sequence (`UP, DOWN, LEFT, RIGHT` on the public demo ROM) that is hashed with on-device SHA-512 to derive a one-shot 32-byte signing seed in WRAM (`0xCE20..0xCE3F`). Immediately after writing the 64-byte Ed25519 signature to `0xC100..0xC13F`, the signer tail-calls an 83-byte scrub routine at `0x02A0` (`LeanGB/ScrubRom.lean`) that overwrites all `2,336 B` of signing WRAM (`0xC600..0xCEFF`) and HRAM (`0xFF80..0xFF9F`) across 8 passes of hardware-timer (`DIV`) and button-timing entropy noise, then zeroes all `2,336` bytes.

### Fast Ed25519 on a CPU With No Multiply Instruction (`40.0M -> 17.5M` Instructions)
The 1989 Game Boy CPU has no hardware multiply instruction, so naive 8-bit Curve25519 takes ~40 million instructions. To cut signing + RAM wipe down to `~17.5M` instructions (`~178M CU` on-chain) while fitting clear-signing, streaming 64-bit SHA-512, `GF(2^255 - 19)`, and constant-time RFC 8032 Ed25519 inside a single unbanked `32 KB` ROM (with `50 B` to spare before `0x3A00`), the cartridge combines four techniques:

- A page-aligned **`1 KB` quarter-square lookup table (`0x3A00..0x3DFF`)** turns every 8x8 multiply into `floor((a+b)^2 / 4) - floor(|a-b|^2 / 4)`.
- **3-level Karatsuba field multiplication and 2-level symmetric squaring** keep hot accumulators inside the CPU's `128 B` high-speed scratchpad (`HRAM 0xFF80..0xFF9F`, with `SP = 0xDFFE`), cutting `fe_mul` from `~52k` to `~21.1k` instructions and `fe_sq` from `~29k` to `~14.3k` instructions.
- A **`12 KB` radix-16 precomputed basepoint comb (`0x5000..0x7FFF`)** stores `16 x 8` multiples of `65536^t * B`, computing `[r]B` in 64 constant-time mixed additions and 12 doublings with branchless `fe_cmov`/`fe_cswap`.
- Reusing the embedded public key `A` at `0x3FDC` during `k = SHA-512(R || A || M)` avoids a second scalar multiplication.

## Formally Verified Lean 4 Theorems (26 Total)

All 26 proofs live in `LeanGB/Proofs*.lean` over the LR35902 machine semantics in `LeanGB/Lr35902.lean`. The repository contains **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and **zero `bv_decide`**; every theorem depends strictly on a subset of Lean's standard kernel axioms `[propext, Classical.choice, Quot.sound]`.

| Group | Theorem | Verified Property | Axioms |
| --- | --- | --- | --- |
| Cartridge | `rom_size_32768` | Emitted `.gb` cartridge length from `buildSignerRomWithSeed` is always `32768` bytes | `[propext, Classical.choice, Quot.sound]` |
| Cartridge | `rom_header_checksum_ok` | Header byte `0x014D` satisfies the Nintendo complement checksum over `0x0134..0x014C` | `[propext, Classical.choice, Quot.sound]` |
| Cartridge | `rom_no_sram_header` | Emitted 32 KB header locks `0x0147 = 0x00` (ROM ONLY) and `0x0149 = 0x00` (0 KB Save RAM) | `[propext, Classical.choice, Quot.sound]` |
| Keyless Mode | `stateless_rom_zero_seed` | Cartridge built with an empty seed stores `0x00` in all 32 bytes of `0x3FBC..0x3FDB` | `[propext, Classical.choice, Quot.sound]` |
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
| RAM Scrub | `scrub_rom_len_le_96` | `emitScrubSigningRam` is at most 96 bytes long (83 B actual, fits `0x02A0..0x02FF`) | none |
| RAM Scrub | `scrub_no_static_sram_writes` | Decoded scrub instruction stream contains zero `0xEA`/`0x08` static writes to `0x0000..0x1FFF` or `0xA000..0xBFFF` | `[propext, Classical.choice]` |
| RAM Scrub | `scrub_phase1_noise_writes_all` | Phase 1 writes `DIV` / `mem[0xC050]`-seeded noise to every byte of `0xC600..0xCEFF` and `0xFF80..0xFF9F` before zeroization | `[propext, Classical.choice, Quot.sound]` |
| RAM Scrub | `scrub_rom_bytes_correct` | Executing the exact routine zeroes `0xC600..0xCEFF` and `0xFF80..0xFF9F`, sets `0xC051 = 8`, and preserves the signature at `0xC100..0xC13F` | `[propext, Classical.choice, Quot.sound]` |
| RAM Scrub | `scrub_rom_bytes_noninterference` | Final memory after the scrub is mathematically independent of any prior secret key bytes in signing RAM | `[propext, Classical.choice, Quot.sound]` |

## Security Model & Scope Limits

- **Live Mainnet vs. simulated showcase views:** On [gameboy.hrmt.cc](https://gameboy.hrmt.cc/), the `Tetris` and `Bit Hopper` tabs execute live on Solana Mainnet across five authority-locked `8,192 B` cabinets sponsored by `Compete…`. The `Signatures` tab runs the verified on-chain `signer_multi4.gb` ROM locally at 60 FPS (signing in a Web Worker in `~0.65s`) so visitors can test clear-signing and the 8-pass wipe instantly without spending SOL.
- **Proof boundary vs. differential verification:** The 26 Lean 4 kernel theorems prove cartridge layout, zero-SRAM/zero-seed invariants, the clear-signing state machine, trailing-byte rejection on the Lean reference parser (`LeanGB/SolanaTx.lean`), and machine-code correctness of the 7 core binary routines (`0x0160..0x02F2`). The outer UI traversal loop and the 8-bit SHA-512 / Ed25519 assembly are verified end to end against RFC 8032 test vectors, OpenSSL `crypto.verify('ed25519')`, `emulator/ref_gameboy.py`, and live Agave 4.5.0 execution.
- **Demo passphrase entropy:** The 4-press public demo sequence (`UP, DOWN, LEFT, RIGHT`) only has `6^4 = 1,296` single-button combinations (`63^4` with button chords), and the wallet public key at `0x3FDC..0x3FFB` allows offline brute-forcing of short PINs if a cartridge is lost. Real custody requires a high-entropy sequence (~20+ presses) or an offline `--seed-hex` build; the demo address is strictly for public testing.
- **RAM scrub range & hardware I/O:** The 2,336-byte scrub covers the entire signing workspace (`0xC600..0xCEFF` and `0xFF80..0xFF9F`), excluding the general CPU call stack (`0xDF80..0xDFFF`) in volatile console WRAM. Post-Quantum V2 (`0x82`) envelopes are clear-parsed and signed with Ed25519 (ML-DSA-44 is outside the 8-bit CPU's scope), and Game Link Cable serial transport is separate from the standalone cartridge image.

## Project Layout

- `LeanGB/`: Pure Lean 4 LR35902 CPU model (`Lr35902.lean`), multi-version Solana parser (`SolanaTx.lean`), 8-bit SHA-512 / Karatsuba `GF(2^255-19)` / Ed25519 / 8-pass RAM scrub ROM emitters (`Sha512Rom.lean`, `Field25519Rom.lean`, `Ed25519Tables.lean`, `Ed25519SignRom.lean`, `ScrubRom.lean`, `SignerRom.lean`), and all 26 kernel proofs (`Proofs*.lean`).
- `emulator/` & `common/`: Hand-assembled `46,920 B` sBPFv3 Game Boy VM (`gen_gameboy_sbpf.py`, `build/gameboy.so`), `2,048 B` Bit Hopper LR35902 ROM assembler (`build_hopper_rom.py`), Zero-RLE state codec (`constants.py`), custom sBPFv3 assembler & simulator (`common/sbpf.py`, `common/sbpf_sim.py`), and Python reference oracle (`ref_gameboy.py`).
- `docs/`: Zero-build 3D ModRetro Chromatic WebGL frontend (`app.js`, `viewer3d.js`, `cartridge_art.js`, `gb.js`, `gb_worker.js`), deployed ROMs (`docs/roms/`), and Mainnet manifest (`docs/deployment.json`).
- `functions/` & `migrations/`: Cloudflare Pages Functions and D1 schema powering the `Compete…` sponsored Mainnet Tetris and Bit Hopper arcade, Jito atomic bundle submitter, background cabinet pre-warmer, 1:1 sender-wallet deposit ledger, and per-game verified leaderboards.
- `tests/` & `scripts/`: Cryptographic, emulator, batching, Worker handoff, and Cloudflare arcade API test suites (`1,157` API assertions + `1,046` frontend/batching assertions + `40` Bit Hopper 400-frame bit-exact assertions + RFC 8032 & Agave suites).

## Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake exe lean-gb-signer --self-test
python3 tests/test_ed25519_tables.py
python3 tests/test_sha512.py
python3 tests/test_field25519.py
python3 tests/test_ed25519_sign.py
python3 emulator/test_gameboy.py
python3 emulator/build_hopper_rom.py --verify
node tests/test_hopper_rom.mjs
node tests/test_worker_handoff.mjs
node tests/test_onchain_batching.mjs
node tests/test_arcade_api.mjs
```

## 3D Model & Game Credits

- **GrokBoy Bit Hopper (`emulator/build_hopper_rom.py`, `docs/roms/gb_hopper.gb`):** Ported to native LR35902 machine code with permission from [`tracework1`](https://tracework1.github.io/grokboy/).

- **ModRetro Chromatic shell & buttons (`docs/assets/modretro.glb`):** Converted from ModRetro's open-source Chromatic CAD release.
- **Game Boy cartridge (`docs/assets/cartridge.glb`):** [Gameboy Cartridge](https://sketchfab.com/3d-models/gameboy-cartridge-7c0160c8097a43e0a5e146bf4d7e01a1) by Karolina D, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
