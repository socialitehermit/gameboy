#!/usr/bin/env python3
"""
sbpf-gameboy: Real Nintendo Game Boy (Sharp LR35902 CPU + 160x144 2bpp Tile/Window/OAM PPU)
Emulator in Hand-Tuned sBPFv3 Assembly for Solana L1!

Executes genuine 32 KB `.gb` ROM binaries directly on Solana validators and renders
160x144 4-shade classic DMG LCD frames into `StateAcct.FB`.
"""
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "common"))
from sbpf import Asm

from constants import (
    MAGIC_U64, MIN_ROM_SIZE, ROM_SIZE, MAX_ROM_SIZE, STATE_SIZE,
    OFF_MAGIC, OFF_C, OFF_B, OFF_BC, OFF_E, OFF_D, OFF_DE,
    OFF_L, OFF_H, OFF_HL, OFF_F, OFF_A, OFF_AF, OFF_SP, OFF_PC,
    OFF_IME, OFF_HALTED, OFF_EI_DELAY, OFF_JOYP_SEL,
    OFF_ROM_BANK, OFF_KEY1,
    OFF_LY, OFF_LYC, OFF_DIV, OFF_TIMA, OFF_TMA, OFF_TAC, OFF_IF, OFF_IE,
    OFF_LCDC, OFF_STAT, OFF_SCY, OFF_SCX, OFF_BGP, OFF_OBP0, OFF_OBP1,
    OFF_WY, OFF_WX, OFF_JOYP_STATE, OFF_DIV_COUNTER, OFF_TIMA_COUNTER,
    OFF_FRAME_COUNT, OFF_TOTAL_INSNS, OFF_TOTAL_CYCLES,
    OFF_LAST_INSNS, OFF_LAST_HALT_FF, OFF_INITIALIZED,
    OFF_LOOP_READ, OFF_LOOP_WRITE,
    OFF_VRAM, OFF_WRAM, OFF_OAM, OFF_HRAM, OFF_FB,
    FB_WIDTH, FB_HEIGHT, FB_STRIDE, FB_SIZE,
    IX_INIT, IX_WRITE_ROM_CHUNK, IX_STEP_FRAME, IX_CLOSE_ACCT,
    ERR_BAD_IX, ERR_BAD_ACCT, ERR_BAD_ROM, ERR_UNINIT, ERR_ILLEGAL_OP,
    NINTENDO_LOGO,
    DMG_INIT_AF, DMG_INIT_BC, DMG_INIT_DE, DMG_INIT_HL, DMG_INIT_SP, DMG_INIT_PC,
    DMG_INIT_LCDC, DMG_INIT_STAT, DMG_INIT_BGP, DMG_INIT_OBP0, DMG_INIT_OBP1,
    T_CYCLES_PER_INSN, T_CYCLES_PER_FRAME, DIV_DELTA_VBLANK,
)

# Solana 32 KB zero-initialized Heap layout (0x300000000..0x300008000)
HEAP_META       = 0x300000000  # 64 B scratch/meta accessible from helpers
H_MAX_INSNS     = 0
H_RENDER_PPU    = 8
H_IN_VBLANK_ISR = 16
H_HALT_FF       = 24
H_MEMCMP_RES    = 32
H_NUM_BANKS     = 40
H_ROM_LEN       = 48
H_FAST_LIM      = 56
H_FAST_LIM16    = 64
H_VBLANK_DONE   = 72
H_VB_R9         = 80
H_LOOP_TGT      = 88
H_LOOP_CNT      = 96
H_LOOP_READ     = 104
H_LOOP_WRITE    = 112
H_RET_R9        = 120

HEAP_BGP_LUT    = 0x300000100  # 256 B: 4-pixel raw 2bpp -> 4-pixel BGP-mapped 2bpp
HEAP_BG_RAW     = 0x300000400  # 5,760 B: raw 2bpp BG/Window colors for OAM BG-priority bit 7

# Stack slots inside entrypoint (main frame)
STK_A0_PTR   = -8
STK_A0_LEN   = -16
STK_A0_WR    = -24
STK_A1_PTR   = -32
STK_A1_LEN   = -40
STK_A1_WR    = -48
STK_NUM_ACCT = -56
STK_IX_PTR   = -64
STK_IX_LEN   = -72
STK_TMP0     = -80
STK_TMP1     = -88
STK_TMP2     = -96
STK_A0_SIGNER = -104
STK_FAST_LIM   = -112
STK_FAST_LIM16 = -120
STK_S0         = -136


def build_interleave_luts() -> tuple[bytes, bytes, bytes, bytes]:
    """Build 256-entry u16 bit-interleave LUTs (LE and BE) for 5-CU 8-pixel tile row decode."""
    le_lo = bytearray(512)
    le_hi = bytearray(512)
    be_lo = bytearray(512)
    be_hi = bytearray(512)
    for b in range(256):
        b0 = (((b >> 7) & 1) << 6) | (((b >> 6) & 1) << 4) | (((b >> 5) & 1) << 2) | ((b >> 4) & 1)
        b1 = (((b >> 3) & 1) << 6) | (((b >> 2) & 1) << 4) | (((b >> 1) & 1) << 2) | ((b >> 0) & 1)
        v_le = b0 | (b1 << 8)
        v_be = (b0 << 8) | b1
        struct.pack_into("<H", le_lo, b * 2, v_le)
        struct.pack_into("<H", le_hi, b * 2, v_le << 1)
        struct.pack_into("<H", be_lo, b * 2, v_be)
        struct.pack_into("<H", be_hi, b * 2, v_be << 1)
    return bytes(le_lo), bytes(le_hi), bytes(be_lo), bytes(be_hi)


def build_gameboy_elf() -> bytes:
    a = Asm()

    # =========================================================================
    # .rodata (virtual address 0x0 — direct indexed loads with zero base reg!)
    # =========================================================================
    le_lo, le_hi, be_lo, be_hi = build_interleave_luts()
    ro_le_lo = a.ro_bytes(le_lo, align=8)       # offset 0
    ro_le_hi = a.ro_bytes(le_hi, align=8)       # offset 512
    ro_be_lo = a.ro_bytes(be_lo, align=8)       # offset 1024
    ro_be_hi = a.ro_bytes(be_hi, align=8)       # offset 1536
    assert ro_le_lo == 0 and ro_le_hi == 512 and ro_be_lo == 1024 and ro_be_hi == 1536

    ro_reg8_off   = a.ro_bytes(bytes([OFF_B, OFF_C, OFF_D, OFF_E, OFF_H, OFF_L, 0, OFF_A]), align=8)
    ro_reg16_off  = a.ro_bytes(bytes([OFF_BC, OFF_DE, OFF_HL, OFF_SP]), align=4)
    ro_push16_off = a.ro_bytes(bytes([OFF_BC, OFF_DE, OFF_HL, OFF_AF]), align=4)
    ro_timer_per  = a.ro_bytes(struct.pack("<4H", 1024, 16, 64, 256), align=8)
    ro_nintendo   = a.ro_bytes(NINTENDO_LOGO, align=8)
    # 32-entry condition-code tables indexed by raw (opcode >> 3): covers 0x20..0x3F (4..7)
    # and 0xC0..0xDF (24..27). mask[cc] isolates the flag; val[cc] is the PASS value.
    ro_cc_mask    = a.ro_bytes(bytes([0x80 if (i & 2) == 0 else 0x10 for i in range(32)]), align=8)
    ro_cc_val     = a.ro_bytes(bytes([(0, 0x80, 0, 0x10)[i & 3] for i in range(32)]), align=8)
    ro_low3       = a.ro_bytes(bytes([i & 7 for i in range(256)]), align=8)
    ro_xor_mask   = a.ro_bytes(struct.pack("<4H", 0, 0x5555, 0xAAAA, 0xFFFF), align=8)

    _uid = [0]
    def uid(prefix: str) -> str:
        _uid[0] += 1
        return f"{prefix}_{_uid[0]}"

    def sext8(r: int):
        a.lsh64_i(r, 56)
        a.arsh64_i(r, 56)

    slow8_stubs = []
    slow16_stubs = []

    def emit_fetch8(dst: int, tmp: int, preserve: int | None = None):
        """Fetch byte at PC (r8) into dst, increment r8. Fast path only clobbers dst/tmp;
        slow-path stub preserves `preserve` (if given) at STK_S0; otherwise clobbers r0..r5."""
        assert dst != 8 and tmp != 8 and dst != tmp and tmp != 10
        lbl_slow = uid("f8_s")
        lbl_cont = uid("f8_c")
        a.ldxdw(tmp, 10, STK_FAST_LIM)
        a.jge_r(8, tmp, lbl_slow)
        a.mov64_r(tmp, 6); a.add64_r(tmp, 8)
        a.ldxb(dst, tmp, 0)
        a.add64_i(8, 1)
        a.label(lbl_cont)
        slow8_stubs.append((lbl_slow, lbl_cont, dst, preserve))

    def emit_fetch16(dst: int, tmp: int, preserve: int | None = None):
        """Fetch u16 LE at PC (r8) into dst, increment r8. Fast path only clobbers dst/tmp;
        slow-path stub preserves `preserve` (if given) at STK_S0; otherwise clobbers r0..r5."""
        assert dst != 8 and tmp != 8 and dst != tmp and tmp != 10
        lbl_slow = uid("f16_s")
        lbl_cont = uid("f16_c")
        a.ldxdw(tmp, 10, STK_FAST_LIM16)
        a.jge_r(8, tmp, lbl_slow)
        a.mov64_r(tmp, 6); a.add64_r(tmp, 8)
        a.ldxh(dst, tmp, 0)
        a.add64_i(8, 2)
        a.label(lbl_cont)
        slow16_stubs.append((lbl_slow, lbl_cont, dst, preserve))

    def emit_check_cc_fail(cc_reg: int, fail_label: str):
        """Jump to fail_label if LR35902 condition is FALSE. cc_reg = raw (opcode>>3), 0..31.
        Preserves cc_reg and r2; clobbers r3, r4."""
        assert cc_reg not in (3, 4)
        a.ldxb(4, 7, OFF_F)
        a.ldxb(3, cc_reg, ro_cc_mask)
        a.and64_r(4, 3)
        a.ldxb(3, cc_reg, ro_cc_val)
        a.jne_r(4, 3, fail_label)

    # =========================================================================
    # Entrypoint: parse Accounts 0 & 1 and Instruction Data
    # =========================================================================
    a.mov64_r(6, 1)                                # r6 = input_base
    a.ldxdw(7, 6, 0)                               # r7 = num_accounts
    a.stxdw(10, STK_NUM_ACCT, 7)
    a.jeq_i(7, 0, "err_bad_acct")

    # Account 0 (RomAcct) at r6 + 8
    a.ldxb(0, 6, 8); a.jne_i(0, 0xFF, "err_bad_acct")
    a.ldxb(0, 6, 9); a.stxdw(10, STK_A0_SIGNER, 0)
    a.ldxb(0, 6, 10); a.stxdw(10, STK_A0_WR, 0)
    a.ldxdw(8, 6, 88); a.stxdw(10, STK_A0_LEN, 8)
    a.mov64_r(9, 6); a.add64_i(9, 96)
    a.stxdw(10, STK_A0_PTR, 9)

    # Walk accounts to capture Account 1 (if present) and locate ix_data
    a.mov64_r(2, 6); a.add64_i(2, 8)
    a.mov64_i(5, 0)
    a.stdw(10, STK_A1_LEN, 0)
    a.stdw(10, STK_A1_PTR, 0)
    a.stdw(10, STK_A1_WR, 0)

    a.label("walk_acct")
    a.ldxb(0, 2, 0); a.jeq_i(0, 0xFF, "walk_full")
    a.add64_i(2, 8); a.ja("walk_next")
    a.label("walk_full")
    a.jne_i(5, 1, "walk_skip_a1")
    a.ldxb(0, 2, 2); a.stxdw(10, STK_A1_WR, 0)
    a.ldxdw(4, 2, 80); a.stxdw(10, STK_A1_LEN, 4)
    a.mov64_r(0, 2); a.add64_i(0, 88); a.stxdw(10, STK_A1_PTR, 0)
    a.label("walk_skip_a1")
    a.ldxdw(4, 2, 80)
    a.add64_i(2, 88 + 10240)
    a.add64_r(2, 4)
    a.add64_i(2, 7)
    a.and64_i(2, -8)
    a.add64_i(2, 8)
    a.label("walk_next")
    a.add64_i(5, 1)
    a.jlt_r(5, 7, "walk_acct")

    a.ldxdw(3, 2, 0); a.jeq_i(3, 0, "err_bad_ix")
    a.add64_i(2, 8)
    a.stxdw(10, STK_IX_PTR, 2)
    a.stxdw(10, STK_IX_LEN, 3)

    a.ldxb(0, 2, 0)
    a.jeq_i(0, IX_STEP_FRAME, "ix_step_frame")
    a.jeq_i(0, IX_WRITE_ROM_CHUNK, "ix_write_rom")
    a.jeq_i(0, IX_INIT, "ix_init")
    a.jeq_i(0, IX_CLOSE_ACCT, "ix_close_acct")
    a.ja("err_bad_ix")

    # Error exits
    a.label("err_bad_ix");     a.mov64_i(0, ERR_BAD_IX);     a.exit()
    a.label("err_bad_acct");   a.mov64_i(0, ERR_BAD_ACCT);   a.exit()
    a.label("err_bad_rom");    a.mov64_i(0, ERR_BAD_ROM);    a.exit()
    a.label("err_uninit");     a.mov64_i(0, ERR_UNINIT);     a.exit()
    a.label("err_illegal_op"); a.mov64_i(0, ERR_ILLEGAL_OP); a.exit()

    # =========================================================================
    # Op 1: WriteRomChunk(offset: u32, bytes...) — requires RomAcct signer!
    # =========================================================================
    a.label("ix_write_rom")
    a.ldxdw(0, 10, STK_A0_WR); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A0_SIGNER); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A0_LEN); a.jlt_i(0, MIN_ROM_SIZE, "err_bad_acct")
    a.jgt_i(0, MAX_ROM_SIZE, "wrom_cap")
    a.ja("wrom_limit_ok")
    a.label("wrom_cap")
    a.mov64_i(0, MAX_ROM_SIZE)
    a.label("wrom_limit_ok")
    a.jlt_i(3, 5, "err_bad_ix")
    a.ldxw(4, 2, 1)
    a.sub64_i(3, 5)
    a.jgt_r(4, 0, "err_bad_ix")
    a.mov64_r(5, 4); a.add64_r(5, 3)
    a.jgt_r(5, 0, "err_bad_ix")
    a.jeq_i(3, 0, "wrom_done")
    a.ldxdw(1, 10, STK_A0_PTR); a.add64_r(1, 4)
    a.add64_i(2, 5)
    a.syscall("sol_memcpy_")
    a.label("wrom_done")
    a.mov64_i(0, 0); a.exit()

    # =========================================================================
    # Op 3: CloseAccount(acct0: target [writable, signer], acct1: dest [writable])
    # =========================================================================
    a.label("ix_close_acct")
    a.ldxdw(0, 10, STK_NUM_ACCT); a.jlt_i(0, 2, "err_bad_acct")
    a.ldxdw(0, 10, STK_A0_WR); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A0_SIGNER); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A1_PTR); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A1_WR); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(1, 10, STK_A0_PTR)
    a.ldxdw(2, 1, -16)                             # r2 = a0.lamports
    a.ldxdw(3, 10, STK_A1_PTR)
    a.ldxdw(4, 3, -16)                             # r4 = a1.lamports
    a.mov64_r(5, 4); a.add64_r(5, 2)               # r5 = a1.lamports + a0.lamports
    a.jlt_r(5, 4, "err_bad_acct")                  # reject u64 overflow
    a.stdw(1, -16, 0)                              # a0.lamports = 0
    a.stxdw(3, -16, 5)                             # a1.lamports = sum
    a.ldxdw(0, 10, STK_A0_LEN)
    a.jlt_i(0, 8, "close_skip_zero")
    a.stdw(1, 0, 0)                                # clear MAGIC_U64 header
    a.label("close_skip_zero")
    a.stdw(1, -8, 0)                               # a0.data_len = 0
    a.mov64_i(0, 0); a.exit()

    # =========================================================================
    # Op 0: Init
    # =========================================================================
    a.label("ix_init")
    a.ldxdw(0, 10, STK_NUM_ACCT); a.jlt_i(0, 2, "err_bad_acct")
    a.ldxdw(0, 10, STK_A0_LEN); a.jlt_i(0, MIN_ROM_SIZE, "err_bad_acct")
    a.jgt_i(0, MAX_ROM_SIZE, "err_bad_acct")
    a.jlt_i(0, ROM_SIZE, "init_rom_size_ok")
    a.mov64_r(1, 0); a.and64_i(1, 0x3FFF); a.jne_i(1, 0, "err_bad_acct")
    a.label("init_rom_size_ok")
    a.ldxdw(0, 10, STK_A1_PTR); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A1_WR);  a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A1_LEN); a.jlt_i(0, STATE_SIZE, "err_bad_acct")

    a.ldxdw(6, 10, STK_A0_PTR)
    a.ldxdw(7, 10, STK_A1_PTR)

    # Verify 48-byte Nintendo logo at 0x0104..0x0133
    a.mov64_r(1, 6); a.add64_i(1, 0x0104)
    a.mov64_i(2, ro_nintendo)
    a.mov64_i(3, 48)
    a.lddw(4, HEAP_META + H_MEMCMP_RES)
    a.syscall("sol_memcmp_")
    a.lddw(4, HEAP_META + H_MEMCMP_RES)
    a.ldxw(0, 4, 0)
    a.jne_i(0, 0, "err_bad_rom")

    # Verify header checksum at 0x014D over 0x0134..0x014C
    a.mov64_i(0, 0)
    a.mov64_r(1, 6); a.add64_i(1, 0x0134)
    a.mov64_r(2, 6); a.add64_i(2, 0x014D)
    a.label("init_chk_loop")
    a.ldxb(3, 1, 0)
    a.sub64_r(0, 3); a.sub64_i(0, 1)
    a.add64_i(1, 1)
    a.jlt_r(1, 2, "init_chk_loop")
    a.and64_i(0, 0xFF)
    a.ldxb(3, 6, 0x014D)
    a.jne_r(0, 3, "err_bad_rom")

    # Zero entire StateAcct
    a.mov64_r(1, 7); a.mov64_i(2, 0); a.mov64_i(3, STATE_SIZE)
    a.syscall("sol_memset_")

    # Post-boot DMG hardware state
    a.lddw(0, MAGIC_U64); a.stxdw(7, OFF_MAGIC, 0)
    a.sth(7, OFF_AF, DMG_INIT_AF)
    a.sth(7, OFF_BC, DMG_INIT_BC)
    a.sth(7, OFF_DE, DMG_INIT_DE)
    a.sth(7, OFF_HL, DMG_INIT_HL)
    a.sth(7, OFF_SP, DMG_INIT_SP)
    a.sth(7, OFF_PC, DMG_INIT_PC)
    a.stb(7, OFF_JOYP_SEL, 0x30)
    a.stb(7, OFF_LCDC, DMG_INIT_LCDC)
    a.stb(7, OFF_STAT, DMG_INIT_STAT)
    a.stb(7, OFF_BGP,  DMG_INIT_BGP)
    a.stb(7, OFF_OBP0, DMG_INIT_OBP0)
    a.stb(7, OFF_OBP1, DMG_INIT_OBP1)
    a.stb(7, OFF_ROM_BANK, 1)
    a.stb(7, OFF_KEY1, 0)
    a.stb(7, OFF_INITIALIZED, 1)
    a.mov64_i(0, 0); a.exit()

    # =========================================================================
    # Op 2: StepFrame(joypad_mask: u8, max_insns: u16, render_ppu: u8)
    # =========================================================================
    a.label("ix_step_frame")
    a.ldxdw(0, 10, STK_NUM_ACCT); a.jlt_i(0, 2, "err_bad_acct")
    a.ldxdw(0, 10, STK_A0_LEN); a.jlt_i(0, MIN_ROM_SIZE, "err_bad_acct")
    a.ldxdw(0, 10, STK_A1_PTR); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A1_WR);  a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(0, 10, STK_A1_LEN); a.jlt_i(0, STATE_SIZE, "err_bad_acct")
    a.jlt_i(3, 5, "err_bad_ix")

    a.ldxdw(6, 10, STK_A0_PTR)                     # r6 = rom_ptr (PINNED)
    a.ldxdw(7, 10, STK_A1_PTR)                     # r7 = state_ptr (PINNED)

    a.ldxdw(0, 7, OFF_MAGIC)
    a.lddw(1, MAGIC_U64)
    a.jne_r(0, 1, "err_uninit")
    a.ldxb(0, 7, OFF_INITIALIZED)
    a.jne_i(0, 1, "err_uninit")

    a.ldxb(0, 2, 1); a.stxb(7, OFF_JOYP_STATE, 0)
    a.ldxh(9, 2, 2)                                # r9 = max_insns (PINNED steps_left)
    a.ldxb(4, 2, 4)                                # r4 = render_ppu

    a.lddw(5, HEAP_META)
    a.ldxdw(0, 10, STK_A0_LEN)
    a.jle_i(0, MAX_ROM_SIZE, "sf_rlen_ok")
    a.mov64_i(0, MAX_ROM_SIZE)
    a.label("sf_rlen_ok")
    a.stxdw(5, H_ROM_LEN, 0)
    a.mov64_r(1, 0)
    a.jle_i(1, 0x4000, "sf_flim_ok")
    a.mov64_i(1, 0x4000)
    a.label("sf_flim_ok")
    a.stxdw(5, H_FAST_LIM, 1)
    a.stxdw(10, STK_FAST_LIM, 1)
    a.sub64_i(1, 1)
    a.stxdw(5, H_FAST_LIM16, 1)
    a.stxdw(10, STK_FAST_LIM16, 1)
    a.rsh64_i(0, 14)
    a.jne_i(0, 0, "sf_nb_ok")
    a.mov64_i(0, 1)
    a.label("sf_nb_ok")
    a.stxdw(5, H_NUM_BANKS, 0)
    a.stxdw(5, H_MAX_INSNS, 9)
    a.stxdw(5, H_RENDER_PPU, 4)
    a.stdw(5, H_IN_VBLANK_ISR, 0)
    a.stdw(5, H_HALT_FF, 0)
    a.stdw(5, H_VBLANK_DONE, 0)
    a.ldxdw(0, 5, H_MAX_INSNS); a.sub64_i(0, 16416); a.stxdw(5, H_VB_R9, 0)
    a.mov64_i(0, -1); a.stxdw(5, H_LOOP_TGT, 0)
    a.stdw(5, H_LOOP_CNT, 0)
    a.stb(7, OFF_LOOP_READ, 0)
    a.stb(7, OFF_LOOP_WRITE, 0)

    a.ldxb(0, 7, OFF_LY)
    a.jlt_i(0, 144, "sf_ly_ok")
    a.stb(7, OFF_LY, 0)
    a.label("sf_ly_ok")

    # r5 EI encoding: 0=off, 1=pending(delay2), 2=armed(IME on), 3=pending(delay1)
    a.ldxb(5, 7, OFF_EI_DELAY)
    a.jeq_i(5, 0, "sf_ei_ok")
    a.jeq_i(5, 3, "sf_ei_armed")
    a.jeq_i(5, 1, "sf_ei_p1")
    a.mov64_i(5, 1)
    a.ja("sf_ei_ok")
    a.label("sf_ei_p1")
    a.mov64_i(5, 3)
    a.ja("sf_ei_ok")
    a.label("sf_ei_armed")
    a.mov64_i(5, 2)
    a.label("sf_ei_ok")

    a.ldxh(8, 7, OFF_PC)                           # r8 = PC (PINNED)

    a.ldxb(0, 7, OFF_HALTED)
    a.jeq_i(0, 0, "cpu_loop")
    a.ldxb(0, 7, OFF_IE)
    a.jset_i(0, 1, "sf_wake_halt")
    a.lddw(2, HEAP_META); a.stdw(2, H_MAX_INSNS, 0)
    a.mov64_i(9, 0)
    a.ja("cpu_done")
    a.label("sf_wake_halt")
    a.stb(7, OFF_HALTED, 0)

    # =========================================================================
    # HOT LR35902 CPU LOOP (r6=rom_ptr, r7=state_ptr, r8=PC, r9=steps_left, r5=EI pending)
    # =========================================================================
    a.label("cpu_loop")
    a.jeq_i(9, 0, "cpu_done")

    a.jset_i(5, 1, "handle_ei_delay")
    a.label("after_ei_delay")

    a.sub64_i(9, 1)

    a.jge_i(8, 0x4000, "fetch_op_slow")
    a.mov64_r(0, 6); a.add64_r(0, 8)
    a.ldxb(0, 0, 0)
    a.add64_i(8, 1)
    a.label("dispatch_op")

    a.jge_i(0, 0x80, "op_hi")
    a.jge_i(0, 0x40, "op_q1")

    # =========================================================================
    # QUADRANT 0: 0x00..0x3F (low3 order by measured frequency: 2,3,5,0,6,4,1,7)
    # =========================================================================
    a.ldxb(4, 0, ro_low3)
    a.jeq_i(4, 2, "q0_ld_mem_a")
    a.jeq_i(4, 0, "q0_lo0")
    a.jeq_i(4, 3, "q0_incdec_rr")
    a.jeq_i(4, 5, "q0_dec_r")
    a.jeq_i(4, 6, "q0_ld_r_d8")
    a.jeq_i(4, 4, "q0_inc_r")
    a.jeq_i(4, 1, "q0_lo1")
    a.ja("q0_lo7")

    # pending EI in r5 (1=delay2 -> 3=delay1 -> 2=armed); keep state OFF_EI_DELAY in sync
    a.label("handle_ei_delay")
    a.jset_i(5, 2, "ei_to_armed")
    a.mov64_i(5, 3)
    a.stb(7, OFF_EI_DELAY, 1)
    a.ja("after_ei_delay")
    a.label("ei_to_armed")
    a.mov64_i(5, 2)
    a.stb(7, OFF_IME, 1)
    a.stb(7, OFF_EI_DELAY, 3)
    a.ja("after_ei_delay")

    a.label("fetch_op_slow")
    a.mov64_r(1, 8)
    a.call_rel("fn_read8")
    a.add64_i(8, 1); a.and64_i(8, 0xFFFF)
    a.ja("dispatch_op")

    # --- Q0: LD r, d8 ---
    a.label("q0_ld_r_d8")
    a.rsh64_i(0, 3)                                # op < 0x40: (op>>3) already in 0..7
    emit_fetch8(2, 3, preserve=0)
    a.jeq_i(0, 6, "q0_ld_hl_d8")
    a.ldxb(3, 0, ro_reg8_off); a.add64_r(3, 7)
    a.stxb(3, 0, 2)
    a.ja("cpu_loop")
    a.label("q0_ld_hl_d8")
    a.ldxh(1, 7, OFF_HL)
    a.call_rel("fn_write8")
    a.ja("cpu_loop")

    # --- Q0: INC r ---
    a.label("q0_inc_r")
    a.rsh64_i(0, 3)
    a.jeq_i(0, 6, "q0_inc_hl_rd")
    a.ldxb(3, 0, ro_reg8_off); a.add64_r(3, 7)
    a.ldxb(2, 3, 0)
    a.add64_i(2, 1); a.and64_i(2, 0xFF)
    a.stxb(3, 0, 2)
    a.label("q0_inc_flags")
    a.ldxb(1, 7, OFF_F); a.and64_i(1, 0x10)
    a.jne_i(2, 0, "q0_inc_nz")
    a.or64_i(1, 0x80)
    a.label("q0_inc_nz")
    a.and64_i(2, 0x0F); a.jne_i(2, 0, "q0_inc_nh")
    a.or64_i(1, 0x20)
    a.label("q0_inc_nh")
    a.stxb(7, OFF_F, 1)
    a.ja("cpu_loop")
    a.label("q0_inc_hl_rd")
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_read8")
    a.mov64_r(2, 0)
    a.add64_i(2, 1); a.and64_i(2, 0xFF)
    a.stxdw(10, STK_TMP0, 2)
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_write8")
    a.ldxdw(2, 10, STK_TMP0)
    a.ja("q0_inc_flags")

    # --- Q0: DEC r ---
    a.label("q0_dec_r")
    a.rsh64_i(0, 3)
    a.jeq_i(0, 6, "q0_dec_hl_rd")
    a.ldxb(3, 0, ro_reg8_off); a.add64_r(3, 7)
    a.ldxb(2, 3, 0)
    a.sub64_i(2, 1); a.and64_i(2, 0xFF)
    a.stxb(3, 0, 2)
    a.label("q0_dec_flags")
    a.ldxb(1, 7, OFF_F); a.and64_i(1, 0x10); a.or64_i(1, 0x40)
    a.jne_i(2, 0, "q0_dec_nz")
    a.or64_i(1, 0x80)
    a.label("q0_dec_nz")
    a.and64_i(2, 0x0F); a.jne_i(2, 0x0F, "q0_dec_nh")  # H iff old low nibble was 0 -> new is 0xF
    a.or64_i(1, 0x20)
    a.label("q0_dec_nh")
    a.stxb(7, OFF_F, 1)
    a.ja("cpu_loop")
    a.label("q0_dec_hl_rd")
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_read8")
    a.mov64_r(2, 0)
    a.sub64_i(2, 1); a.and64_i(2, 0xFF)
    a.stxdw(10, STK_TMP0, 2)
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_write8")
    a.ldxdw(2, 10, STK_TMP0)
    a.ja("q0_dec_flags")

    # --- Q0: LD (BC/DE/HL+/HL-), A and LD A, (BC/DE/HL+/HL-) ---
    a.label("q0_ld_mem_a")
    a.jeq_i(0, 0x32, "op_ldd_hl_a")
    a.jeq_i(0, 0x2A, "op_ldi_a_hl")
    a.jeq_i(0, 0x12, "op_ld_de_a")
    a.jeq_i(0, 0x22, "op_ldi_hl_a")
    a.jeq_i(0, 0x1A, "op_ld_a_de")
    a.jeq_i(0, 0x0A, "op_ld_a_bc")
    a.jeq_i(0, 0x02, "op_ld_bc_a")
    # fallthrough: 0x3A LD A, (HL-)
    a.ldxh(1, 7, OFF_HL); a.mov64_r(3, 1); a.sub64_i(3, 1); a.stxh(7, OFF_HL, 3)
    a.call_rel("fn_read8"); a.stxb(7, OFF_A, 0); a.ja("cpu_loop")
    a.label("op_ld_a_de")
    a.ldxh(1, 7, OFF_DE); a.call_rel("fn_read8"); a.stxb(7, OFF_A, 0); a.ja("cpu_loop")
    a.label("op_ld_a_bc")
    a.ldxh(1, 7, OFF_BC); a.call_rel("fn_read8"); a.stxb(7, OFF_A, 0); a.ja("cpu_loop")
    a.label("op_ld_bc_a")
    a.ldxh(1, 7, OFF_BC); a.ldxb(2, 7, OFF_A); a.call_rel("fn_write8"); a.ja("cpu_loop")
    a.label("op_ld_de_a")
    a.ldxh(1, 7, OFF_DE); a.ldxb(2, 7, OFF_A); a.call_rel("fn_write8"); a.ja("cpu_loop")
    a.label("op_ldi_hl_a")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(3, 1); a.add64_i(3, 1); a.stxh(7, OFF_HL, 3)
    a.ldxb(2, 7, OFF_A); a.call_rel("fn_write8"); a.ja("cpu_loop")
    a.label("op_ldd_hl_a")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(3, 1); a.sub64_i(3, 1); a.stxh(7, OFF_HL, 3)
    a.ldxb(2, 7, OFF_A); a.call_rel("fn_write8"); a.ja("cpu_loop")
    a.label("op_ldi_a_hl")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(3, 1); a.add64_i(3, 1); a.stxh(7, OFF_HL, 3)
    a.call_rel("fn_read8"); a.stxb(7, OFF_A, 0); a.ja("cpu_loop")
    a.label("op_ldd_a_hl")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(3, 1); a.sub64_i(3, 1); a.stxh(7, OFF_HL, 3)
    a.call_rel("fn_read8"); a.stxb(7, OFF_A, 0); a.ja("cpu_loop")

    # --- Q0: lo3 == 0 (NOP, LD (a16),SP, STOP, JR, JR cc) ---
    a.label("q0_lo0")
    a.jge_i(0, 0x20, "op_jr_cc")
    a.jeq_i(0, 0x00, "cpu_loop")
    a.jeq_i(0, 0x18, "op_jr")
    a.jeq_i(0, 0x08, "op_ld_a16_sp")
    # 0x10 STOP: GBC KEY1 armed speed switch flips bit 7 and clears bit 0
    a.ldxb(1, 7, OFF_KEY1)
    a.and64_i(1, 1)
    a.jeq_i(1, 0, "stop_done")
    a.ldxb(2, 7, OFF_KEY1)
    a.xor64_i(2, 0x80); a.and64_i(2, 0x80)
    a.stxb(7, OFF_KEY1, 2)
    a.label("stop_done")
    a.add64_i(8, 1); a.and64_i(8, 0xFFFF); a.ja("cpu_loop")

    a.label("op_jr")
    emit_fetch8(1, 2)
    sext8(1)
    a.add64_r(8, 1); a.and64_i(8, 0xFFFF)
    a.jne_i(5, 2, "cpu_loop")
    a.call_rel("fn_vb_branch"); a.mov64_r(8, 0); a.mov64_r(9, 1)
    a.ja("cpu_loop")

    a.label("op_jr_cc")
    a.rsh64_i(0, 3)                                # cc index = 4..7 (table accepts raw)
    emit_fetch8(2, 3, preserve=0)
    emit_check_cc_fail(0, "cpu_loop")
    sext8(2)
    a.add64_r(8, 2); a.and64_i(8, 0xFFFF)
    a.jne_i(5, 2, "cpu_loop")
    a.call_rel("fn_vb_branch"); a.mov64_r(8, 0); a.mov64_r(9, 1)
    a.ja("cpu_loop")

    a.label("op_ld_a16_sp")
    emit_fetch16(1, 2)
    a.stxdw(10, STK_TMP0, 1)
    a.ldxh(2, 7, OFF_SP); a.and64_i(2, 0xFF)
    a.call_rel("fn_write8")
    a.ldxdw(1, 10, STK_TMP0); a.add64_i(1, 1); a.and64_i(1, 0xFFFF)
    a.ldxh(2, 7, OFF_SP); a.rsh64_i(2, 8)
    a.call_rel("fn_write8")
    a.ja("cpu_loop")

    # --- Q0: lo3 == 1 (LD rr, d16 / ADD HL, rr) ---
    a.label("q0_lo1")
    a.mov64_r(4, 0); a.rsh64_i(4, 4)
    a.ldxb(4, 4, ro_reg16_off)                     # r4 = offset of rr in StateAcct
    a.jset_i(0, 0x08, "op_add_hl_rr")
    # LD rr, d16
    emit_fetch16(2, 3, preserve=4)
    a.add64_r(4, 7)
    a.stxh(4, 0, 2)
    a.ja("cpu_loop")

    a.label("op_add_hl_rr")
    a.add64_r(4, 7); a.ldxh(2, 4, 0)               # r2 = rr
    a.ldxh(1, 7, OFF_HL)                           # r1 = HL
    a.mov64_r(3, 1); a.add64_r(3, 2)               # r3 = HL + rr
    a.stxh(7, OFF_HL, 3)
    a.ldxb(0, 7, OFF_F); a.and64_i(0, 0x80)        # keep Z, N=0
    a.and64_i(1, 0xFFF); a.and64_i(2, 0xFFF); a.add64_r(1, 2)
    a.jle_i(1, 0xFFF, "addhl_nh")
    a.or64_i(0, 0x20)
    a.label("addhl_nh")
    a.jle_i(3, 0xFFFF, "addhl_nc")
    a.or64_i(0, 0x10)
    a.label("addhl_nc")
    a.stxb(7, OFF_F, 0)
    a.ja("cpu_loop")

    # --- Q0: lo3 == 3 (INC rr / DEC rr) ---
    a.label("q0_incdec_rr")
    a.jset_i(0, 0x08, "op_dec_rr")
    a.rsh64_i(0, 4)
    a.ldxb(0, 0, ro_reg16_off); a.add64_r(0, 7)
    a.ldxh(1, 0, 0)
    a.add64_i(1, 1); a.stxh(0, 0, 1); a.ja("cpu_loop")
    a.label("op_dec_rr")
    a.rsh64_i(0, 4)
    a.ldxb(0, 0, ro_reg16_off); a.add64_r(0, 7)
    a.ldxh(1, 0, 0)
    a.sub64_i(1, 1); a.stxh(0, 0, 1); a.ja("cpu_loop")

    # --- Q0: lo3 == 7 (RLCA, RRCA, RLA, RRA, DAA, CPL, SCF, CCF) ---
    a.label("q0_lo7")
    a.jeq_i(0, 0x07, "op_rlca")
    a.jeq_i(0, 0x0F, "op_rrca")
    a.jeq_i(0, 0x17, "op_rla")
    a.jeq_i(0, 0x1F, "op_rra")
    a.jeq_i(0, 0x27, "op_daa")
    a.jeq_i(0, 0x2F, "op_cpl")
    a.jeq_i(0, 0x37, "op_scf")
    # 0x3F CCF
    a.ldxb(1, 7, OFF_F); a.and64_i(1, 0x90); a.xor64_i(1, 0x10); a.stxb(7, OFF_F, 1); a.ja("cpu_loop")

    a.label("op_scf")
    a.ldxb(1, 7, OFF_F); a.and64_i(1, 0x80); a.or64_i(1, 0x10); a.stxb(7, OFF_F, 1); a.ja("cpu_loop")

    a.label("op_cpl")
    a.ldxb(1, 7, OFF_A); a.xor64_i(1, 0xFF); a.stxb(7, OFF_A, 1)
    a.ldxb(1, 7, OFF_F); a.and64_i(1, 0x90); a.or64_i(1, 0x60); a.stxb(7, OFF_F, 1); a.ja("cpu_loop")

    a.label("op_rlca")
    a.ldxb(1, 7, OFF_A)
    a.mov64_r(2, 1); a.rsh64_i(2, 7)               # c = A >> 7
    a.lsh64_i(1, 1); a.or64_r(1, 2); a.stxb(7, OFF_A, 1)
    a.lsh64_i(2, 4); a.stxb(7, OFF_F, 2); a.ja("cpu_loop")

    a.label("op_rrca")
    a.ldxb(1, 7, OFF_A)
    a.mov64_r(2, 1); a.and64_i(2, 1)               # c = A & 1
    a.rsh64_i(1, 1); a.mov64_r(3, 2); a.lsh64_i(3, 7); a.or64_r(1, 3); a.stxb(7, OFF_A, 1)
    a.lsh64_i(2, 4); a.stxb(7, OFF_F, 2); a.ja("cpu_loop")

    a.label("op_rla")
    a.ldxb(1, 7, OFF_A)
    a.ldxb(3, 7, OFF_F); a.rsh64_i(3, 4); a.and64_i(3, 1)  # old_c
    a.mov64_r(2, 1); a.rsh64_i(2, 7)               # new_c
    a.lsh64_i(1, 1); a.or64_r(1, 3); a.stxb(7, OFF_A, 1)
    a.lsh64_i(2, 4); a.stxb(7, OFF_F, 2); a.ja("cpu_loop")

    a.label("op_rra")
    a.ldxb(1, 7, OFF_A)
    a.ldxb(3, 7, OFF_F); a.rsh64_i(3, 4); a.and64_i(3, 1); a.lsh64_i(3, 7)  # old_c << 7
    a.mov64_r(2, 1); a.and64_i(2, 1)               # new_c
    a.rsh64_i(1, 1); a.or64_r(1, 3); a.stxb(7, OFF_A, 1)
    a.lsh64_i(2, 4); a.stxb(7, OFF_F, 2); a.ja("cpu_loop")

    a.label("op_daa")
    a.ldxb(1, 7, OFF_A)                            # r1 = a
    a.ldxb(2, 7, OFF_F)                            # r2 = f
    a.jset_i(2, 0x40, "daa_sub")
    # After ADD/ADC
    a.jset_i(2, 0x10, "daa_add60")
    a.jle_i(1, 0x99, "daa_chk_lo")
    a.label("daa_add60")
    a.add64_i(1, 0x60); a.and64_i(1, 0xFF); a.or64_i(2, 0x10)
    a.label("daa_chk_lo")
    a.jset_i(2, 0x20, "daa_add06")
    a.mov64_r(3, 1); a.and64_i(3, 0x0F); a.jle_i(3, 9, "daa_fin")
    a.label("daa_add06")
    a.add64_i(1, 0x06); a.and64_i(1, 0xFF)
    a.ja("daa_fin")
    a.label("daa_sub")
    a.jset_i(2, 0x10, "daa_sub60")
    a.ja("daa_sub_chk_h")
    a.label("daa_sub60")
    a.sub64_i(1, 0x60); a.and64_i(1, 0xFF)
    a.label("daa_sub_chk_h")
    a.jset_i(2, 0x20, "daa_sub06")
    a.ja("daa_fin")
    a.label("daa_sub06")
    a.sub64_i(1, 0x06); a.and64_i(1, 0xFF)
    a.label("daa_fin")
    a.stxb(7, OFF_A, 1)
    a.and64_i(2, 0x50)
    a.jne_i(1, 0, "daa_nz")
    a.or64_i(2, 0x80)
    a.label("daa_nz")
    a.stxb(7, OFF_F, 2)
    a.ja("cpu_loop")

    # =========================================================================
    # QUADRANT 1: 0x40..0x7F (LD r, r' and 0x76 HALT)
    # =========================================================================
    a.label("op_q1")
    a.jeq_i(0, 0x76, "op_halt")
    a.mov64_r(2, 0); a.rsh64_i(2, 3); a.and64_i(2, 7)  # dst idx
    a.and64_i(0, 7)                                # r0 = src idx
    a.jeq_i(0, 6, "q1_src_hl")
    a.ldxb(3, 0, ro_reg8_off); a.add64_r(3, 7); a.ldxb(3, 3, 0)  # r3 = val
    a.jeq_i(2, 6, "q1_dst_hl")
    a.ldxb(4, 2, ro_reg8_off); a.add64_r(4, 7); a.stxb(4, 0, 3)
    a.ja("cpu_loop")
    a.label("q1_src_hl")
    # src == (HL), dst != 6 (since dst==6 && src==6 is HALT 0x76!)
    a.stxdw(10, STK_TMP0, 2)
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_read8")
    a.ldxdw(2, 10, STK_TMP0)
    a.ldxb(4, 2, ro_reg8_off); a.add64_r(4, 7); a.stxb(4, 0, 0)
    a.ja("cpu_loop")
    a.label("q1_dst_hl")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(2, 3); a.call_rel("fn_write8")
    a.ja("cpu_loop")

    # --- HALT (0x76) with smart HALT-to-VBlank fast-forward! ---
    a.label("op_halt")
    a.jset_i(5, 1, "halt_ei_set")
    a.ja("halt_ei_ok")
    a.label("halt_ei_set")
    a.stb(7, OFF_IME, 1)
    a.stb(7, OFF_EI_DELAY, 3)
    a.mov64_i(5, 2)
    a.label("halt_ei_ok")
    a.ldxb(0, 7, OFF_IE)
    a.jset_i(0, 1, "halt_vblank_chk")
    a.label("halt_perm")
    a.stb(7, OFF_HALTED, 1)
    a.ja("cpu_done")

    a.label("halt_vblank_chk")
    a.lddw(2, HEAP_META)
    a.ldxdw(0, 2, H_IN_VBLANK_ISR)
    a.jne_i(0, 0, "halt_perm")
    # Fast-forward to VBlank!
    a.stb(7, OFF_LY, 144)
    a.ldxb(0, 7, OFF_IF); a.or64_i(0, 1); a.and64_i(0, 0x1F); a.stxb(7, OFF_IF, 0)
    a.stdw(2, H_HALT_FF, 1)
    a.stdw(2, H_VBLANK_DONE, 1)
    a.ldxb(1, 7, OFF_IME)
    a.jeq_i(1, 0, "halt_ime_off")
    # IME == 1: dispatch VBlank ISR 0x0040!
    a.stb(7, OFF_IME, 0)
    a.stb(7, OFF_EI_DELAY, 0)
    a.mov64_i(5, 0)
    a.and64_i(0, 0x1E); a.stxb(7, OFF_IF, 0)
    a.stb(7, OFF_HALTED, 0)
    a.stdw(2, H_IN_VBLANK_ISR, 1)
    a.mov64_r(1, 8)
    a.call_rel("fn_push16")
    a.mov64_i(8, 0x0040)
    a.ja("cpu_loop")
    a.label("halt_ime_off")
    a.stb(7, OFF_HALTED, 0)
    a.ja("cpu_done")

    # =========================================================================
    # HIGH HALF: 0x80..0xFF -> split Q2 (0x80..0xBF) vs Q3 (0xC0..0xFF)
    # =========================================================================
    a.label("op_hi")
    a.jge_i(0, 0xC0, "op_q3")

    # =========================================================================
    # QUADRANT 2: 0x80..0xBF (ALU A, r)
    # =========================================================================
    a.mov64_r(3, 0); a.rsh64_i(3, 3); a.and64_i(3, 7)  # r3 = alu_op (0..7)
    a.and64_i(0, 7)                                # r0 = src idx
    a.jeq_i(0, 6, "q2_alu_hl")
    a.ldxb(2, 0, ro_reg8_off); a.add64_r(2, 7); a.ldxb(2, 2, 0)  # r2 = operand x
    a.ja("alu_dispatch")
    a.label("q2_alu_hl")
    a.stxdw(10, STK_TMP0, 3)
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_read8")
    a.mov64_r(2, 0)
    a.ldxdw(3, 10, STK_TMP0)

    # --- Shared 8-bit ALU dispatch: r3 = alu_op (0..7), r2 = operand x (0..255) ---
    a.label("alu_dispatch")
    a.ldxb(1, 7, OFF_A)                            # r1 = A
    a.jeq_i(3, 6, "alu_or")
    a.jeq_i(3, 7, "alu_cp")
    a.jeq_i(3, 0, "alu_add")
    a.jeq_i(3, 2, "alu_sub")
    a.jeq_i(3, 5, "alu_xor")
    a.jeq_i(3, 4, "alu_and")
    a.jeq_i(3, 1, "alu_adc")
    # 3: SBC (signed 64-bit diff carries borrow in bit 63)
    a.ldxb(4, 7, OFF_F); a.rsh64_i(4, 4); a.and64_i(4, 1)  # r4 = cy
    a.mov64_r(0, 1); a.sub64_r(0, 2); a.sub64_r(0, 4)
    a.mov64_r(3, 0); a.and64_i(3, 0xFF)
    a.stxb(7, OFF_A, 3)
    a.mov64_i(4, 0x40)
    a.jne_i(3, 0, "sbc_nz"); a.or64_i(4, 0x80); a.label("sbc_nz")
    a.xor64_r(1, 2); a.xor64_r(1, 3); a.and64_i(1, 0x10)
    a.jeq_i(1, 0, "sbc_nh"); a.or64_i(4, 0x20); a.label("sbc_nh")
    a.rsh64_i(0, 63)
    a.jeq_i(0, 0, "sbc_nc"); a.or64_i(4, 0x10); a.label("sbc_nc")
    a.stxb(7, OFF_F, 4); a.ja("cpu_loop")

    a.label("alu_add")
    a.mov64_r(0, 1); a.add64_r(0, 2)               # s = A + x
    a.mov64_r(4, 0); a.and64_i(4, 0xFF)
    a.stxb(7, OFF_A, 4)
    a.mov64_i(3, 0)
    a.jne_i(4, 0, "add_nz"); a.or64_i(3, 0x80); a.label("add_nz")
    a.and64_i(1, 0xF); a.and64_i(2, 0xF); a.add64_r(1, 2)
    a.jle_i(1, 0xF, "add_nh"); a.or64_i(3, 0x20); a.label("add_nh")
    a.jle_i(0, 0xFF, "add_nc"); a.or64_i(3, 0x10); a.label("add_nc")
    a.stxb(7, OFF_F, 3); a.ja("cpu_loop")

    a.label("alu_adc")
    a.ldxb(4, 7, OFF_F); a.rsh64_i(4, 4); a.and64_i(4, 1)  # r4 = cy
    a.mov64_r(0, 1); a.add64_r(0, 2); a.add64_r(0, 4)
    a.mov64_r(3, 0); a.and64_i(3, 0xFF)
    a.stxb(7, OFF_A, 3)
    a.mov64_i(4, 0)
    a.jne_i(3, 0, "adc_nz"); a.or64_i(4, 0x80); a.label("adc_nz")
    a.xor64_r(1, 2); a.xor64_r(1, 3); a.and64_i(1, 0x10)
    a.jeq_i(1, 0, "adc_nh"); a.or64_i(4, 0x20); a.label("adc_nh")
    a.jle_i(0, 0xFF, "adc_nc"); a.or64_i(4, 0x10); a.label("adc_nc")
    a.stxb(7, OFF_F, 4); a.ja("cpu_loop")

    a.label("alu_sub")
    a.mov64_r(0, 1); a.sub64_r(0, 2)
    a.mov64_r(3, 0); a.and64_i(3, 0xFF)
    a.stxb(7, OFF_A, 3)
    a.ja("sub_flags")

    a.label("alu_cp")
    a.mov64_r(0, 1); a.sub64_r(0, 2)
    a.mov64_r(3, 0); a.and64_i(3, 0xFF)
    a.label("sub_flags")
    a.mov64_i(4, 0x40)
    a.jne_i(3, 0, "sub_nz"); a.or64_i(4, 0x80); a.label("sub_nz")
    a.xor64_r(1, 2); a.xor64_r(1, 3); a.and64_i(1, 0x10)
    a.jeq_i(1, 0, "sub_nh"); a.or64_i(4, 0x20); a.label("sub_nh")
    a.rsh64_i(0, 63)
    a.jeq_i(0, 0, "sub_nc"); a.or64_i(4, 0x10); a.label("sub_nc")
    a.stxb(7, OFF_F, 4); a.ja("cpu_loop")

    a.label("alu_and")
    a.and64_r(1, 2); a.stxb(7, OFF_A, 1)
    a.mov64_i(3, 0x20); a.jne_i(1, 0, "and_nz"); a.mov64_i(3, 0xA0); a.label("and_nz")
    a.stxb(7, OFF_F, 3); a.ja("cpu_loop")

    a.label("alu_xor")
    a.xor64_r(1, 2); a.stxb(7, OFF_A, 1)
    a.mov64_i(3, 0); a.jne_i(1, 0, "xor_nz"); a.mov64_i(3, 0x80); a.label("xor_nz")
    a.stxb(7, OFF_F, 3); a.ja("cpu_loop")

    a.label("alu_or")
    a.or64_r(1, 2); a.stxb(7, OFF_A, 1)
    a.mov64_i(3, 0); a.jne_i(1, 0, "or_nz"); a.mov64_i(3, 0x80); a.label("or_nz")
    a.stxb(7, OFF_F, 3); a.ja("cpu_loop")

    # =========================================================================
    # QUADRANT 3: 0xC0..0xFF
    # =========================================================================
    a.label("op_q3")
    a.ldxb(4, 0, ro_low3)
    a.jeq_i(4, 6, "q3_alu_d8")
    a.jeq_i(4, 2, "q3_lo2")
    a.jeq_i(4, 0, "q3_lo0")
    a.jeq_i(4, 5, "q3_lo5")
    a.jeq_i(4, 3, "q3_lo3")
    a.jeq_i(4, 1, "q3_lo1")
    a.jeq_i(4, 4, "q3_lo4")
    # lo3 == 7: RST vec
    a.and64_i(0, 0x38); a.stxdw(10, STK_TMP0, 0)
    a.mov64_r(1, 8); a.call_rel("fn_push16")
    a.ldxdw(8, 10, STK_TMP0)
    a.ja("cpu_loop")

    # --- Q3: lo3 == 6 (ALU A, d8) ---
    a.label("q3_alu_d8")
    emit_fetch8(2, 3, preserve=0)
    a.mov64_r(3, 0); a.rsh64_i(3, 3); a.and64_i(3, 7)
    a.ja("alu_dispatch")

    # --- Q3: lo3 == 0 (RET cc, LDH (a8),A, ADD SP,r8, LDH A,(a8), LD HL,SP+r8) ---
    a.label("q3_lo0")
    a.jeq_i(0, 0xF0, "op_ldh_a_a8")
    a.jeq_i(0, 0xE0, "op_ldh_a8_a")
    a.jlt_i(0, 0xE0, "op_ret_cc")
    # 0xE8 ADD SP, r8 or 0xF8 LD HL, SP+r8
    emit_fetch8(2, 3, preserve=0)                  # r2 = u8 (0..255), r0 = opcode
    a.ldxh(1, 7, OFF_SP)                           # r1 = SP
    # Flags on unsigned low byte
    a.mov64_r(3, 1); a.and64_i(3, 0xF)
    a.mov64_r(4, 2); a.and64_i(4, 0xF); a.add64_r(3, 4)
    a.mov64_i(4, 0)
    a.jle_i(3, 0xF, "addsp_nh"); a.or64_i(4, 0x20); a.label("addsp_nh")
    a.mov64_r(3, 1); a.and64_i(3, 0xFF); a.add64_r(3, 2)
    a.jle_i(3, 0xFF, "addsp_nc"); a.or64_i(4, 0x10); a.label("addsp_nc")
    a.stxb(7, OFF_F, 4)
    sext8(2)
    a.add64_r(1, 2)                                # (SP + s8) & 0xFFFF via stxh
    a.jeq_i(0, 0xE8, "addsp_to_sp")
    a.stxh(7, OFF_HL, 1); a.ja("cpu_loop")
    a.label("addsp_to_sp")
    a.stxh(7, OFF_SP, 1); a.ja("cpu_loop")

    a.label("op_ldh_a8_a")
    emit_fetch8(1, 2)
    a.or64_i(1, 0xFF00)
    a.ldxb(2, 7, OFF_A)
    a.call_rel("fn_write8")
    a.ja("cpu_loop")

    a.label("op_ldh_a_a8")
    emit_fetch8(1, 2)
    a.or64_i(1, 0xFF00)
    a.jeq_i(1, 0xFF44, "ldh_ly")
    a.jlt_i(1, 0xFF80, "ldh_slow")
    a.jeq_i(1, 0xFFFF, "ldh_ie")
    a.sub64_i(1, 0xFF80 - OFF_HRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0)
    a.ja("ldh_store")
    a.label("ldh_ie")
    a.ldxb(0, 7, OFF_IE)
    a.ja("ldh_store")
    a.label("ldh_ly")
    a.call_rel("fn_get_ly")
    a.label("ldh_store")
    a.stxb(7, OFF_A, 0); a.ja("cpu_loop")
    a.label("ldh_slow")
    a.call_rel("fn_read8")
    a.ja("ldh_store")

    a.label("op_ret_cc")
    a.rsh64_i(0, 3)                                # 24..27 (table accepts raw)
    emit_check_cc_fail(0, "cpu_loop")
    a.call_rel("fn_pop16")
    a.mov64_r(8, 0)
    a.ja("cpu_loop")

    # --- Q3: lo3 == 1 (POP rr, RET, RETI, JP (HL), LD SP, HL) ---
    a.label("q3_lo1")
    a.jeq_i(0, 0xC9, "op_ret")
    a.jeq_i(0, 0xD9, "op_reti")
    a.jeq_i(0, 0xE9, "op_jp_hl")
    a.jeq_i(0, 0xF9, "op_ld_sp_hl")
    # POP rr (C1, D1, E1, F1)
    a.rsh64_i(0, 4); a.and64_i(0, 3)
    a.stxdw(10, STK_TMP0, 0)
    a.call_rel("fn_pop16")
    a.ldxdw(1, 10, STK_TMP0)
    a.jne_i(1, 3, "pop_not_af")
    a.and64_i(0, 0xFFF0)                           # low 4 bits of F always 0!
    a.label("pop_not_af")
    a.ldxb(2, 1, ro_push16_off); a.add64_r(2, 7)
    a.stxh(2, 0, 0)
    a.ja("cpu_loop")

    a.label("op_ret")
    a.call_rel("fn_pop16"); a.mov64_r(8, 0); a.ja("cpu_loop")

    a.label("op_reti")
    a.call_rel("fn_pop16"); a.mov64_r(8, 0)
    a.stb(7, OFF_IME, 1)
    a.mov64_i(5, 2)
    a.stb(7, OFF_EI_DELAY, 3)
    a.lddw(1, HEAP_META); a.ldxdw(0, 1, H_IN_VBLANK_ISR)
    a.jne_i(0, 0, "cpu_done")                      # VBlank ISR finished -> frame complete!
    a.ja("cpu_loop")

    a.label("op_jp_hl")
    a.ldxh(8, 7, OFF_HL); a.ja("cpu_loop")

    a.label("op_ld_sp_hl")
    a.ldxh(0, 7, OFF_HL); a.stxh(7, OFF_SP, 0); a.ja("cpu_loop")

    # --- Q3: lo3 == 2 (JP cc, a16; LD (C),A; LD (a16),A; LD A,(C); LD A,(a16)) ---
    a.label("q3_lo2")
    a.jeq_i(0, 0xEA, "op_ld_a16_a")
    a.jeq_i(0, 0xFA, "op_ld_a_a16")
    a.jeq_i(0, 0xE2, "op_ld_c_a")
    a.jeq_i(0, 0xF2, "op_ld_a_c")
    # JP cc, a16
    a.rsh64_i(0, 3)                                # 24..27 (table accepts raw)
    emit_fetch16(2, 3, preserve=0)
    emit_check_cc_fail(0, "cpu_loop")
    a.mov64_r(8, 2)
    a.jne_i(5, 2, "cpu_loop")
    a.call_rel("fn_vb_branch"); a.mov64_r(8, 0); a.mov64_r(9, 1)
    a.ja("cpu_loop")

    a.label("op_ld_a16_a")
    emit_fetch16(1, 2)
    a.ldxb(2, 7, OFF_A); a.call_rel("fn_write8"); a.ja("cpu_loop")

    a.label("op_ld_a_a16")
    emit_fetch16(1, 2)
    a.call_rel("fn_read8"); a.stxb(7, OFF_A, 0); a.ja("cpu_loop")

    a.label("op_ld_c_a")
    a.ldxb(1, 7, OFF_C); a.or64_i(1, 0xFF00)
    a.ldxb(2, 7, OFF_A); a.call_rel("fn_write8"); a.ja("cpu_loop")

    a.label("op_ld_a_c")
    a.ldxb(1, 7, OFF_C); a.or64_i(1, 0xFF00)
    a.call_rel("fn_read8"); a.stxb(7, OFF_A, 0); a.ja("cpu_loop")

    # --- Q3: lo3 == 3 (JP a16, CB prefix, DI, EI, illegal D3/DB/E3/EB) ---
    a.label("q3_lo3")
    a.jeq_i(0, 0xC3, "op_jp")
    a.jeq_i(0, 0xCB, "op_cb")
    a.jeq_i(0, 0xF3, "op_di")
    a.jeq_i(0, 0xFB, "op_ei")
    a.ja("err_illegal_op")

    a.label("op_jp")
    emit_fetch16(1, 2); a.mov64_r(8, 1); a.jne_i(5, 2, "cpu_loop"); a.call_rel("fn_vb_branch"); a.mov64_r(8, 0); a.mov64_r(9, 1); a.ja("cpu_loop")

    a.label("op_di")
    a.stb(7, OFF_IME, 0); a.stb(7, OFF_EI_DELAY, 0); a.mov64_i(5, 0); a.ja("cpu_loop")

    a.label("op_ei")
    a.stb(7, OFF_EI_DELAY, 2); a.mov64_i(5, 1); a.ja("cpu_loop")

    # --- Q3: lo3 == 4 (CALL cc, a16; illegal E4/EC/F4/FC) ---
    a.label("q3_lo4")
    a.jge_i(0, 0xE0, "err_illegal_op")
    a.rsh64_i(0, 3)                                # 24..27 (table accepts raw)
    emit_fetch16(2, 3, preserve=0)
    emit_check_cc_fail(0, "cpu_loop")
    a.stxdw(10, STK_TMP1, 2)
    a.mov64_r(1, 8); a.call_rel("fn_push16")
    a.ldxdw(8, 10, STK_TMP1)
    a.ja("cpu_loop")

    # --- Q3: lo3 == 5 (PUSH rr, CALL a16, illegal DD/ED/FD) ---
    a.label("q3_lo5")
    a.jeq_i(0, 0xCD, "op_call")
    a.jset_i(0, 0x08, "err_illegal_op")            # DD, ED, FD
    # PUSH rr (C5, D5, E5, F5)
    a.rsh64_i(0, 4); a.and64_i(0, 3)
    a.ldxb(2, 0, ro_push16_off); a.add64_r(2, 7)
    a.ldxh(1, 2, 0)
    a.call_rel("fn_push16")
    a.ja("cpu_loop")

    a.label("op_call")
    emit_fetch16(2, 3)
    a.stxdw(10, STK_TMP1, 2)
    a.mov64_r(1, 8); a.call_rel("fn_push16")
    a.ldxdw(8, 10, STK_TMP1)
    a.ja("cpu_loop")

    # =========================================================================
    # 0xCB PREFIX (all 256 bit/shift/rotate/swap ops!)
    # =========================================================================
    a.label("op_cb")
    emit_fetch8(0, 2)                              # r0 = cb opcode
    a.stxdw(10, STK_TMP0, 0)                       # save cb
    a.mov64_r(1, 0); a.and64_i(1, 7)               # r1 = ridx
    a.jeq_i(1, 6, "cb_rd_hl")
    a.ldxb(2, 1, ro_reg8_off); a.add64_r(2, 7); a.ldxb(2, 2, 0)  # r2 = v
    a.ja("cb_dispatch")
    a.label("cb_rd_hl")
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_read8")
    a.mov64_r(2, 0)                                # r2 = v
    a.ldxdw(0, 10, STK_TMP0)                       # r0 = cb

    a.label("cb_dispatch")
    # r0 = cb, r2 = v (0..255)
    a.mov64_r(3, 0); a.rsh64_i(3, 3); a.and64_i(3, 7)  # r3 = sub/bit (0..7)
    a.jge_i(0, 0x80, "cb_res_set")
    a.jge_i(0, 0x40, "cb_bit")

    # 0x00..0x3F: shifts/rotates/swap
    a.jeq_i(3, 0, "cb_rlc")
    a.jeq_i(3, 1, "cb_rrc")
    a.jeq_i(3, 2, "cb_rl")
    a.jeq_i(3, 3, "cb_rr")
    a.jeq_i(3, 4, "cb_sla")
    a.jeq_i(3, 5, "cb_sra")
    a.jeq_i(3, 6, "cb_swap")
    # 7: SRL
    a.mov64_r(4, 2); a.and64_i(4, 1); a.lsh64_i(4, 4)  # c << 4
    a.rsh64_i(2, 1)
    a.ja("cb_shift_wb")

    a.label("cb_rlc")
    a.mov64_r(4, 2); a.rsh64_i(4, 7)               # c
    a.lsh64_i(2, 1); a.or64_r(2, 4); a.and64_i(2, 0xFF)
    a.lsh64_i(4, 4); a.ja("cb_shift_wb")

    a.label("cb_rrc")
    a.mov64_r(4, 2); a.and64_i(4, 1)               # c
    a.rsh64_i(2, 1); a.mov64_r(3, 4); a.lsh64_i(3, 7); a.or64_r(2, 3)
    a.lsh64_i(4, 4); a.ja("cb_shift_wb")

    a.label("cb_rl")
    a.ldxb(3, 7, OFF_F); a.rsh64_i(3, 4); a.and64_i(3, 1)  # old_c
    a.mov64_r(4, 2); a.rsh64_i(4, 7); a.lsh64_i(4, 4)      # new_c << 4
    a.lsh64_i(2, 1); a.or64_r(2, 3); a.and64_i(2, 0xFF)
    a.ja("cb_shift_wb")

    a.label("cb_rr")
    a.ldxb(3, 7, OFF_F); a.rsh64_i(3, 4); a.and64_i(3, 1); a.lsh64_i(3, 7)
    a.mov64_r(4, 2); a.and64_i(4, 1); a.lsh64_i(4, 4)
    a.rsh64_i(2, 1); a.or64_r(2, 3)
    a.ja("cb_shift_wb")

    a.label("cb_sla")
    a.mov64_r(4, 2); a.rsh64_i(4, 7); a.lsh64_i(4, 4)
    a.lsh64_i(2, 1); a.and64_i(2, 0xFF)
    a.ja("cb_shift_wb")

    a.label("cb_sra")
    a.mov64_r(4, 2); a.and64_i(4, 1); a.lsh64_i(4, 4)
    a.mov64_r(3, 2); a.and64_i(3, 0x80)
    a.rsh64_i(2, 1); a.or64_r(2, 3)
    a.ja("cb_shift_wb")

    a.label("cb_swap")
    a.mov64_r(4, 2); a.and64_i(4, 0x0F); a.lsh64_i(4, 4)
    a.rsh64_i(2, 4); a.or64_r(2, 4)
    a.mov64_i(4, 0)                                # C=0

    a.label("cb_shift_wb")
    # r2 = res (0..255), r4 = c << 4
    a.jne_i(2, 0, "cb_sh_nz"); a.or64_i(4, 0x80); a.label("cb_sh_nz")
    a.stxb(7, OFF_F, 4)
    a.ja("cb_wb_r2")

    a.label("cb_bit")
    # BIT r3, r2
    a.rsh64_r(2, 3); a.and64_i(2, 1)
    a.ldxb(4, 7, OFF_F); a.and64_i(4, 0x10); a.or64_i(4, 0x20)
    a.jne_i(2, 0, "cb_bit_nz"); a.or64_i(4, 0x80); a.label("cb_bit_nz")
    a.stxb(7, OFF_F, 4)
    a.ja("cpu_loop")

    a.label("cb_res_set")
    a.mov64_i(4, 1); a.lsh64_r(4, 3)               # mask = 1 << b
    a.jge_i(0, 0xC0, "cb_set")
    a.xor64_i(4, 0xFF); a.and64_r(2, 4); a.ja("cb_wb_r2")
    a.label("cb_set")
    a.or64_r(2, 4)

    a.label("cb_wb_r2")
    a.ldxdw(1, 10, STK_TMP0); a.and64_i(1, 7)
    a.jeq_i(1, 6, "cb_wb_hl")
    a.ldxb(3, 1, ro_reg8_off); a.add64_r(3, 7); a.stxb(3, 0, 2)
    a.ja("cpu_loop")
    a.label("cb_wb_hl")
    a.ldxh(1, 7, OFF_HL); a.call_rel("fn_write8")
    a.ja("cpu_loop")

    # =========================================================================
    # CPU EPILOGUE: persist PC, counters, DIV, TIMA, then optionally render PPU
    # =========================================================================
    a.label("cpu_done")
    a.stxh(7, OFF_PC, 8)
    a.lddw(5, HEAP_META)
    a.ldxdw(1, 5, H_MAX_INSNS)
    a.sub64_r(1, 9)                                # r1 = executed
    a.ldxdw(2, 5, H_HALT_FF)                       # r2 = halt_ff (0 or 1)

    # Persist scanline progress for non-HALT frames
    a.jne_i(2, 0, "ep_ly_done")
    a.ldxb(0, 7, OFF_LCDC); a.and64_i(0, 0x80); a.jeq_i(0, 0, "ep_ly_zero")
    a.mov64_r(0, 1); a.mov64_i(4, 114); a.div64_r(0, 4)
    a.jlt_i(0, 154, "ep_ly_store"); a.mov64_i(0, 153)
    a.label("ep_ly_store"); a.stxb(7, OFF_LY, 0); a.ja("ep_ly_done")
    a.label("ep_ly_zero"); a.stb(7, OFF_LY, 0)
    a.label("ep_ly_done")

    # frame_count += 1, total_insns += executed, last_insns = executed, last_halt_ff = halt_ff
    a.ldxdw(0, 7, OFF_FRAME_COUNT); a.add64_i(0, 1); a.stxdw(7, OFF_FRAME_COUNT, 0)
    a.ldxdw(0, 7, OFF_TOTAL_INSNS); a.add64_r(0, 1); a.stxdw(7, OFF_TOTAL_INSNS, 0)
    a.stxw(7, OFF_LAST_INSNS, 1)
    a.stxb(7, OFF_LAST_HALT_FF, 2)

    # delta_t = executed * 4 + (70224 if halt_ff else 0)
    a.mov64_r(3, 1); a.lsh64_i(3, 2)               # r3 = executed * 4
    a.mov64_r(4, 3)                                # r4 = executed * 4 (for DIV)
    a.jeq_i(2, 0, "ep_no_ff")
    a.add64_i(3, T_CYCLES_PER_FRAME)
    a.add64_i(4, DIV_DELTA_VBLANK)
    a.label("ep_no_ff")
    a.ldxdw(0, 7, OFF_TOTAL_CYCLES); a.add64_r(0, 3); a.stxdw(7, OFF_TOTAL_CYCLES, 0)

    # Update DIV_COUNTER & DIV
    a.ldxh(0, 7, OFF_DIV_COUNTER); a.add64_r(0, 4); a.and64_i(0, 0xFFFF)
    a.stxh(7, OFF_DIV_COUNTER, 0)
    a.rsh64_i(0, 8); a.stxb(7, OFF_DIV, 0)

    # Update TIMA if TAC & 0x04
    a.ldxb(0, 7, OFF_TAC)
    a.jset_i(0, 0x04, "ep_tima")
    a.ja("ep_ppu_chk")
    a.label("ep_tima")
    a.and64_i(0, 3); a.lsh64_i(0, 1)
    a.ldxh(4, 0, ro_timer_per)                     # r4 = period
    a.ldxh(0, 7, OFF_TIMA_COUNTER); a.add64_r(0, 3)  # r0 = acc
    a.mov64_r(1, 0); a.div64_r(1, 4)               # r1 = ticks
    a.mod64_r(0, 4); a.stxh(7, OFF_TIMA_COUNTER, 0)
    a.jeq_i(1, 0, "ep_ppu_chk")
    a.ldxb(2, 7, OFF_TIMA); a.add64_r(2, 1)        # r2 = rem = TIMA + ticks
    a.jge_i(2, 256, "ep_tima_ovf")
    a.stxb(7, OFF_TIMA, 2); a.ja("ep_ppu_chk")
    a.label("ep_tima_ovf")
    a.ldxb(0, 7, OFF_IF); a.or64_i(0, 0x04); a.and64_i(0, 0x1F); a.stxb(7, OFF_IF, 0)
    a.ldxb(3, 7, OFF_TMA)
    a.mov64_i(4, 256); a.sub64_r(4, 3)             # span = 256 - TMA
    a.sub64_i(2, 256); a.mod64_r(2, 4); a.add64_r(2, 3)
    a.stxb(7, OFF_TIMA, 2)

    # Render 160x144 2bpp PPU if requested
    a.label("ep_ppu_chk")
    a.lddw(5, HEAP_META); a.ldxdw(0, 5, H_RENDER_PPU)
    a.jeq_i(0, 0, "sf_exit_ok")
    a.call_rel("fn_render_ppu")

    a.label("sf_exit_ok")
    a.mov64_i(0, 0); a.exit()

    # =========================================================================
    # HELPER: fn_vb_branch() -> r0 = new PC (0x0040 if VBlank IRQ taken, else r8)
    # Armed iff EI_DELAY==3 (IME==1); due once steps_left <= max_insns-16416.
    # Idle-loop fast-forward: repeated branch to the same target with an IO/HRAM read and
    # no memory write (e.g. LDH A,(n); AND A; JR Z) skips the spin straight to VBlank.
    # =========================================================================
    a.label("fn_vb_branch")
    a.mov64_r(1, 9)
    a.lddw(3, HEAP_META)
    # --- idle-loop detection (check write flag first: hot on non-idle loops) ---
    a.ldxb(0, 7, OFF_LOOP_WRITE)
    a.jne_i(0, 0, "vbb_newloop")
    a.ldxdw(4, 3, H_LOOP_TGT)
    a.jne_r(8, 4, "vbb_newloop")
    a.ldxdw(4, 3, H_LOOP_CNT)
    a.add64_i(4, 1)
    a.ja("vbb_cnt_set")
    a.label("vbb_newloop")
    a.mov64_i(4, 0)
    a.label("vbb_cnt_set")
    a.stxdw(3, H_LOOP_CNT, 4)
    a.stxdw(3, H_LOOP_TGT, 8)
    a.stb(7, OFF_LOOP_WRITE, 0)
    a.jlt_i(4, 2, "vbb_no_ff")
    a.ldxdw(0, 3, H_VBLANK_DONE)
    a.jne_i(0, 0, "vbb_no_ff")
    a.ldxb(0, 7, OFF_LCDC)
    a.and64_i(0, 0x80)
    a.jeq_i(0, 0, "vbb_no_ff")
    a.ldxdw(0, 3, H_VB_R9)
    a.jslt_i(0, 0, "vbb_no_ff")
    a.mov64_r(2, 9)
    a.sub64_r(2, 0)
    a.jsle_i(2, 0, "vbb_no_ff")
    a.mov64_r(9, 0)
    a.mov64_r(1, 0)
    a.label("vbb_no_ff")
    # --- VBlank IRQ due? ---
    a.ldxdw(0, 3, H_VB_R9)
    a.sub64_r(0, 9)
    a.jslt_i(0, 0, "vbb_same")
    a.ldxdw(0, 3, H_VBLANK_DONE)
    a.jne_i(0, 0, "vbb_same")
    a.ldxb(0, 7, OFF_LCDC)
    a.and64_i(0, 0x80)
    a.jeq_i(0, 0, "vbb_same")
    a.stdw(3, H_VBLANK_DONE, 1)
    a.ldxb(0, 7, OFF_IF); a.or64_i(0, 0x01); a.and64_i(0, 0x1F); a.stxb(7, OFF_IF, 0)
    a.ldxb(0, 7, OFF_IE)
    a.jset_i(0, 0x01, "vbb_dispatch")
    a.mov64_r(0, 8)
    a.exit()
    a.label("vbb_dispatch")
    a.stb(7, OFF_IME, 0)
    a.stb(7, OFF_EI_DELAY, 0)
    a.mov64_i(5, 0)
    a.ldxb(0, 7, OFF_IF); a.and64_i(0, 0x1E); a.stxb(7, OFF_IF, 0)
    a.stdw(3, H_IN_VBLANK_ISR, 1)
    a.stxdw(3, H_RET_R9, 1)
    a.mov64_r(1, 8)
    a.call_rel("fn_push16")
    a.lddw(3, HEAP_META); a.ldxdw(1, 3, H_RET_R9)
    a.mov64_i(0, 0x0040)
    a.exit()
    a.label("vbb_same")
    a.mov64_r(0, 8)
    a.exit()

    # =========================================================================
    # HELPER: fn_get_ly() -> r0 = current LY 0..153 (clobbers r0,r2,r3,r4)
    # =========================================================================
    a.label("fn_get_ly")
    a.ldxb(0, 7, OFF_LCDC); a.and64_i(0, 0x80); a.jeq_i(0, 0, "getly_zero")
    a.lddw(3, HEAP_META); a.ldxdw(0, 3, H_HALT_FF); a.jne_i(0, 0, "getly_stored")
    a.ldxdw(0, 3, H_MAX_INSNS); a.sub64_r(0, 9)
    a.mov64_i(2, 114); a.div64_r(0, 2)
    a.jlt_i(0, 154, "getly_store"); a.mov64_i(0, 153)
    a.label("getly_store")
    a.stxb(7, OFF_LY, 0); a.exit()
    a.label("getly_stored")
    a.ldxb(0, 7, OFF_LY); a.exit()
    a.label("getly_zero")
    a.stb(7, OFF_LY, 0); a.mov64_i(0, 0); a.exit()

    # =========================================================================
    # HELPER: fn_read8(r1=addr) -> r0=byte  (uses pinned r6=rom, r7=state, r9=steps_left)
    # =========================================================================
    a.label("fn_read8")
    a.jge_i(1, 0x8000, "r8_hi")
    # ROM 0x0000..0x3FFF (bank 0 fixed; compact ROMs zero-padded above H_ROM_LEN)
    a.jge_i(1, 0x4000, "r8_rom_bank")
    a.lddw(4, HEAP_META); a.ldxdw(3, 4, H_ROM_LEN)
    a.jge_r(1, 3, "r8_zero")
    a.add64_r(1, 6); a.ldxb(0, 1, 0); a.exit()
    # ROM 0x4000..0x7FFF (MBC1 banked; compact ROMs <= 16 KB return 0)
    a.label("r8_rom_bank")
    a.lddw(4, HEAP_META); a.ldxdw(3, 4, H_ROM_LEN)
    a.jle_i(3, 0x4000, "r8_zero")
    a.jeq_i(3, 0x8000, "r8_flat")                  # exact 32 KB: bank is always 1
    a.jlt_i(3, 0x8000, "r8_banked")                # 16..32 KB ROMs map bank 0 at 0x4000
    a.ldxb(2, 7, OFF_ROM_BANK)
    a.jne_i(2, 1, "r8_banked")                     # fast path: bank 1 == contiguous at 0x4000
    a.label("r8_flat")
    a.jge_r(1, 3, "r8_zero")
    a.add64_r(1, 6); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_banked")
    a.ldxb(2, 7, OFF_ROM_BANK)
    a.ldxdw(0, 4, H_NUM_BANKS)
    a.mod64_r(2, 0)
    a.lsh64_i(2, 14)
    a.sub64_i(1, 0x4000)
    a.add64_r(1, 2)
    a.jge_r(1, 3, "r8_zero")
    a.add64_r(1, 6)
    a.ldxb(0, 1, 0); a.exit()
    a.label("r8_hi")
    a.jge_i(1, 0xC000, "r8_c0")
    a.jge_i(1, 0xA000, "r8_ff")
    # VRAM 0x8000..0x9FFF
    a.sub64_i(1, 0x8000 - OFF_VRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_c0")
    a.jge_i(1, 0xE000, "r8_e0")
    # WRAM 0xC000..0xDFFF
    a.sub64_i(1, 0xC000 - OFF_WRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_e0")
    a.jge_i(1, 0xFE00, "r8_fe")
    # Echo RAM 0xE000..0xFDFF -> WRAM
    a.sub64_i(1, 0xE000 - OFF_WRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_fe")
    a.jlt_i(1, 0xFF00, "r8_fe_lo")
    a.jge_i(1, 0xFF80, "r8_hram")
    a.ja("r8_io_reg")
    a.label("r8_fe_lo")
    a.jge_i(1, 0xFEA0, "r8_zero")
    # OAM 0xFE00..0xFE9F
    a.sub64_i(1, 0xFE00 - OFF_OAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_zero")
    a.mov64_i(0, 0); a.exit()
    a.label("r8_ff")
    a.mov64_i(0, 0xFF); a.exit()

    a.label("r8_hram")
    a.jeq_i(1, 0xFFFF, "r8_ie")
    # HRAM 0xFF80..0xFFFE
    a.sub64_i(1, 0xFF80 - OFF_HRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_ie")
    a.ldxb(0, 7, OFF_IE); a.exit()

    a.label("r8_io_reg")
    a.jeq_i(1, 0xFF00, "r8_joyp")
    a.jeq_i(1, 0xFF44, "r8_ly")
    a.jeq_i(1, 0xFF04, "r8_div")
    a.jeq_i(1, 0xFF0F, "r8_if")
    a.jeq_i(1, 0xFF40, "r8_lcdc")
    a.jeq_i(1, 0xFF41, "r8_stat")
    a.jeq_i(1, 0xFF42, "r8_scy")
    a.jeq_i(1, 0xFF43, "r8_scx")
    a.jeq_i(1, 0xFF45, "r8_lyc")
    a.jeq_i(1, 0xFF47, "r8_bgp")
    a.jeq_i(1, 0xFF48, "r8_obp0")
    a.jeq_i(1, 0xFF49, "r8_obp1")
    a.jeq_i(1, 0xFF4A, "r8_wy")
    a.jeq_i(1, 0xFF4B, "r8_wx")
    a.jeq_i(1, 0xFF05, "r8_tima")
    a.jeq_i(1, 0xFF06, "r8_tma")
    a.jeq_i(1, 0xFF07, "r8_tac")
    a.jeq_i(1, 0xFF4D, "r8_key1")
    a.mov64_i(0, 0xFF); a.exit()

    a.label("r8_joyp")
    a.ldxb(2, 7, OFF_JOYP_SEL); a.and64_i(2, 0x30)
    a.ldxb(3, 7, OFF_JOYP_STATE)
    a.mov64_r(0, 2); a.or64_i(0, 0xCF)
    a.jset_i(2, 0x10, "r8_jp_no_dpad")
    a.mov64_r(4, 3); a.and64_i(4, 0x0F); a.xor64_i(4, 0xFF); a.and64_r(0, 4)
    a.label("r8_jp_no_dpad")
    a.jset_i(2, 0x20, "r8_jp_done")
    a.mov64_r(4, 3); a.rsh64_i(4, 4); a.and64_i(4, 0x0F); a.xor64_i(4, 0xFF); a.and64_r(0, 4)
    a.label("r8_jp_done")
    a.and64_i(0, 0xFF); a.exit()

    a.label("r8_div")
    a.lddw(3, HEAP_META); a.ldxdw(2, 3, H_MAX_INSNS); a.sub64_r(2, 9); a.lsh64_i(2, 2)
    a.ldxh(0, 7, OFF_DIV_COUNTER); a.add64_r(0, 2); a.rsh64_i(0, 8); a.and64_i(0, 0xFF); a.exit()

    a.label("r8_stat")
    a.call_rel("fn_get_ly")
    a.mov64_r(2, 0)
    a.ldxb(0, 7, OFF_STAT); a.and64_i(0, 0x78); a.or64_i(0, 0x80)
    a.ldxb(3, 7, OFF_LYC)
    a.jne_r(2, 3, "r8_stat_nc"); a.or64_i(0, 0x04); a.label("r8_stat_nc")
    a.jlt_i(2, 144, "r8_stat_nv"); a.or64_i(0, 0x01); a.label("r8_stat_nv")
    a.exit()

    a.label("r8_ly");   a.call_rel("fn_get_ly"); a.exit()
    a.label("r8_lyc");  a.ldxb(0, 7, OFF_LYC); a.exit()
    a.label("r8_if");   a.ldxb(0, 7, OFF_IF); a.or64_i(0, 0xE0); a.exit()
    a.label("r8_lcdc"); a.ldxb(0, 7, OFF_LCDC); a.exit()
    a.label("r8_scy");  a.ldxb(0, 7, OFF_SCY); a.exit()
    a.label("r8_scx");  a.ldxb(0, 7, OFF_SCX); a.exit()
    a.label("r8_bgp");  a.ldxb(0, 7, OFF_BGP); a.exit()
    a.label("r8_obp0"); a.ldxb(0, 7, OFF_OBP0); a.exit()
    a.label("r8_obp1"); a.ldxb(0, 7, OFF_OBP1); a.exit()
    a.label("r8_wy");   a.ldxb(0, 7, OFF_WY); a.exit()
    a.label("r8_wx");   a.ldxb(0, 7, OFF_WX); a.exit()
    a.label("r8_tima"); a.ldxb(0, 7, OFF_TIMA); a.exit()
    a.label("r8_tma");  a.ldxb(0, 7, OFF_TMA); a.exit()
    a.label("r8_tac");  a.ldxb(0, 7, OFF_TAC); a.or64_i(0, 0xF8); a.exit()
    a.label("r8_key1")                             # GBC KEY1: 0xFF on DMG, state|0x7E on CGB
    a.ldxb(2, 6, 0x0143); a.and64_i(2, 0x80); a.jeq_i(2, 0, "r8_key1_ff")
    a.ldxb(0, 7, OFF_KEY1); a.or64_i(0, 0x7E); a.exit()
    a.label("r8_key1_ff")
    a.mov64_i(0, 0xFF); a.exit()

    # =========================================================================
    # HELPER: fn_write8(r1=addr, r2=val)
    # =========================================================================
    a.label("fn_write8")
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.jge_i(1, 0xC000, "w8_hi")
    a.jlt_i(1, 0x8000, "w8_rom")
    a.jge_i(1, 0xA000, "w8_ret")                   # ignore ext RAM writes
    # VRAM 0x8000..0x9FFF
    a.sub64_i(1, 0x8000 - OFF_VRAM); a.add64_r(1, 7); a.stxb(1, 0, 2); a.exit()
    a.label("w8_hi")
    a.jlt_i(1, 0xE000, "w8_wram")
    a.jge_i(1, 0xFF00, "w8_io")
    a.jge_i(1, 0xFE00, "w8_fe")
    # Echo RAM 0xE000..0xFDFF -> WRAM
    a.sub64_i(1, 0xE000 - OFF_WRAM); a.add64_r(1, 7); a.stxb(1, 0, 2); a.exit()
    a.label("w8_fe")
    a.jge_i(1, 0xFEA0, "w8_ret")
    # OAM 0xFE00..0xFE9F
    a.sub64_i(1, 0xFE00 - OFF_OAM); a.add64_r(1, 7); a.stxb(1, 0, 2); a.exit()
    a.label("w8_wram")
    # WRAM 0xC000..0xDFFF
    a.sub64_i(1, 0xC000 - OFF_WRAM); a.add64_r(1, 7); a.stxb(1, 0, 2); a.exit()
    # MBC1 5-bit ROM bank register at 0x2000..0x3FFF (only if cart type 1/2/3 and >2 banks)
    a.label("w8_rom")
    a.jlt_i(1, 0x2000, "w8_ret")
    a.jge_i(1, 0x4000, "w8_ret")
    a.ldxb(3, 6, 0x0147)
    a.jlt_i(3, 1, "w8_ret")
    a.jgt_i(3, 3, "w8_ret")
    a.lddw(0, HEAP_META); a.ldxdw(4, 0, H_NUM_BANKS)
    a.jle_i(4, 2, "w8_ret")
    a.and64_i(2, 0x1F)
    a.jne_i(2, 0, "w8_rom_nz")
    a.mov64_i(2, 1)
    a.label("w8_rom_nz")
    a.mod64_r(2, 4)
    a.stxb(7, OFF_ROM_BANK, 2)
    a.exit()

    a.label("w8_ret")
    a.exit()

    a.label("w8_io")
    a.jeq_i(1, 0xFFFF, "w8_ie")
    a.jlt_i(1, 0xFF80, "w8_io_reg")
    # HRAM 0xFF80..0xFFFE
    a.sub64_i(1, 0xFF80 - OFF_HRAM); a.add64_r(1, 7); a.stxb(1, 0, 2); a.exit()
    a.label("w8_ie")
    a.stxb(7, OFF_IE, 2); a.exit()

    a.label("w8_io_reg")
    a.jeq_i(1, 0xFF00, "w8_joyp")
    a.jeq_i(1, 0xFF46, "w8_dma")
    a.jeq_i(1, 0xFF42, "w8_scy")
    a.jeq_i(1, 0xFF43, "w8_scx")
    a.jeq_i(1, 0xFF40, "w8_lcdc")
    a.jeq_i(1, 0xFF47, "w8_bgp")
    a.jeq_i(1, 0xFF48, "w8_obp0")
    a.jeq_i(1, 0xFF49, "w8_obp1")
    a.jeq_i(1, 0xFF4A, "w8_wy")
    a.jeq_i(1, 0xFF4B, "w8_wx")
    a.jeq_i(1, 0xFF41, "w8_stat")
    a.jeq_i(1, 0xFF45, "w8_lyc")
    a.jeq_i(1, 0xFF0F, "w8_if")
    a.jeq_i(1, 0xFF04, "w8_div")
    a.jeq_i(1, 0xFF05, "w8_tima")
    a.jeq_i(1, 0xFF06, "w8_tma")
    a.jeq_i(1, 0xFF07, "w8_tac")
    a.jeq_i(1, 0xFF4D, "w8_key1")
    a.exit()

    a.label("w8_joyp"); a.and64_i(2, 0x30); a.stxb(7, OFF_JOYP_SEL, 2); a.exit()
    a.label("w8_div");  a.stb(7, OFF_DIV, 0); a.sth(7, OFF_DIV_COUNTER, 0); a.exit()
    a.label("w8_tima"); a.stxb(7, OFF_TIMA, 2); a.exit()
    a.label("w8_tma");  a.stxb(7, OFF_TMA, 2); a.exit()
    a.label("w8_tac");  a.and64_i(2, 0x07); a.stxb(7, OFF_TAC, 2); a.exit()
    a.label("w8_if");   a.and64_i(2, 0x1F); a.stxb(7, OFF_IF, 2); a.exit()
    a.label("w8_lcdc"); a.stxb(7, OFF_LCDC, 2); a.exit()
    a.label("w8_stat"); a.and64_i(2, 0x78); a.stxb(7, OFF_STAT, 2); a.exit()
    a.label("w8_scy");  a.stxb(7, OFF_SCY, 2); a.exit()
    a.label("w8_scx");  a.stxb(7, OFF_SCX, 2); a.exit()
    a.label("w8_lyc");  a.stxb(7, OFF_LYC, 2); a.exit()
    a.label("w8_bgp");  a.stxb(7, OFF_BGP, 2); a.exit()
    a.label("w8_obp0"); a.stxb(7, OFF_OBP0, 2); a.exit()
    a.label("w8_obp1"); a.stxb(7, OFF_OBP1, 2); a.exit()
    a.label("w8_wy");   a.stxb(7, OFF_WY, 2); a.exit()
    a.label("w8_wx");   a.stxb(7, OFF_WX, 2); a.exit()
    a.label("w8_key1")                             # GBC KEY1: arm speed switch bit 0 if CGB-capable
    a.ldxb(3, 6, 0x0143); a.and64_i(3, 0x80); a.jeq_i(3, 0, "w8_ret")
    a.ldxb(3, 7, OFF_KEY1); a.and64_i(3, 0x80)
    a.and64_i(2, 0x01); a.or64_r(3, 2); a.stxb(7, OFF_KEY1, 3); a.exit()

    # OAM DMA (0xFF46): fast 160-byte sol_memcpy_ into StateAcct.OAM!
    a.label("w8_dma")
    a.mov64_r(1, 7); a.add64_i(1, OFF_OAM)         # dst = OAM
    a.mov64_i(3, 160)
    a.jlt_i(2, 0x80, "dma_rom")
    a.jlt_i(2, 0xA0, "dma_vram")
    a.jlt_i(2, 0xC0, "dma_ff")
    a.jlt_i(2, 0xE0, "dma_wram")
    a.jlt_i(2, 0xF2, "dma_echo")
    a.label("dma_ff")
    a.mov64_i(2, 0xFF); a.syscall("sol_memset_"); a.exit()
    a.label("dma_rom")
    a.lsh64_i(2, 8)
    a.lddw(0, HEAP_META); a.ldxdw(4, 0, H_ROM_LEN)
    a.jge_i(2, 0x4000, "dma_rom_bank")
    a.mov64_r(0, 2); a.add64_i(0, 160)
    a.jgt_r(0, 4, "dma_zero")
    a.add64_r(2, 6); a.syscall("sol_memcpy_"); a.exit()
    a.label("dma_rom_bank")
    a.jle_i(4, 0x4000, "dma_zero")
    a.ldxb(4, 7, OFF_ROM_BANK)
    a.ldxdw(0, 0, H_NUM_BANKS)
    a.mod64_r(4, 0)
    a.lsh64_i(4, 14)
    a.sub64_i(2, 0x4000)
    a.add64_r(2, 4)
    a.lddw(0, HEAP_META); a.ldxdw(4, 0, H_ROM_LEN)
    a.mov64_r(0, 2); a.add64_i(0, 160)
    a.jgt_r(0, 4, "dma_zero")
    a.add64_r(2, 6)
    a.syscall("sol_memcpy_"); a.exit()
    a.label("dma_zero")
    a.mov64_i(2, 0); a.syscall("sol_memset_"); a.exit()
    a.label("dma_vram")
    a.sub64_i(2, 0x80); a.lsh64_i(2, 8); a.add64_i(2, OFF_VRAM); a.add64_r(2, 7)
    a.syscall("sol_memcpy_"); a.exit()
    a.label("dma_wram")
    a.sub64_i(2, 0xC0); a.lsh64_i(2, 8); a.add64_i(2, OFF_WRAM); a.add64_r(2, 7)
    a.syscall("sol_memcpy_"); a.exit()
    a.label("dma_echo")
    a.sub64_i(2, 0xE0); a.lsh64_i(2, 8); a.add64_i(2, OFF_WRAM); a.add64_r(2, 7)
    a.syscall("sol_memcpy_"); a.exit()

    # =========================================================================
    # HELPER: fn_read16_wrap(r1=addr) -> r0=u16 (handles 0xFFFF->0x0000 wrap)
    # =========================================================================
    a.label("fn_read16_wrap")
    a.stxdw(10, -8, 1)
    a.call_rel("fn_read8")
    a.stxdw(10, -16, 0)
    a.ldxdw(1, 10, -8); a.add64_i(1, 1); a.and64_i(1, 0xFFFF)
    a.call_rel("fn_read8")
    a.lsh64_i(0, 8)
    a.ldxdw(1, 10, -16); a.or64_r(0, 1)
    a.exit()

    # Slow-path fetch helpers: r1=PC -> r0=byte/word, r1=new PC (preserves r5)
    a.label("fn_fetch8_slow")
    a.stxdw(10, -8, 1)
    a.call_rel("fn_read8")
    a.ldxdw(1, 10, -8); a.add64_i(1, 1); a.and64_i(1, 0xFFFF)
    a.exit()
    a.label("fn_fetch16_slow")
    a.stxdw(10, -8, 1)
    a.call_rel("fn_read16_wrap")
    a.ldxdw(1, 10, -8); a.add64_i(1, 2); a.and64_i(1, 0xFFFF)
    a.exit()

    # =========================================================================
    # HELPERS: fn_push16(r1=val) & fn_pop16() -> r0=val (fast HRAM/WRAM paths!)
    # =========================================================================
    a.label("fn_push16")
    a.ldxh(2, 7, OFF_SP); a.sub64_i(2, 2); a.and64_i(2, 0xFFFF)
    a.stxh(7, OFF_SP, 2)
    # Fast HRAM path: 0xFF80 <= sp <= 0xFFFD
    a.jlt_i(2, 0xFF80, "push_chk_wram")
    a.jge_i(2, 0xFFFE, "push_slow")
    a.sub64_i(2, 0xFF80 - OFF_HRAM); a.add64_r(2, 7); a.stxh(2, 0, 1); a.exit()
    a.label("push_chk_wram")
    a.jlt_i(2, 0xC000, "push_slow")
    a.jge_i(2, 0xDFFF, "push_slow")
    a.sub64_i(2, 0xC000 - OFF_WRAM); a.add64_r(2, 7); a.stxh(2, 0, 1); a.exit()
    a.label("push_slow")
    a.stxdw(10, -8, 1); a.stxdw(10, -16, 2)
    a.mov64_r(3, 1); a.mov64_r(1, 2); a.mov64_r(2, 3); a.and64_i(2, 0xFF)
    a.call_rel("fn_write8")
    a.ldxdw(1, 10, -16); a.add64_i(1, 1); a.and64_i(1, 0xFFFF)
    a.ldxdw(2, 10, -8); a.rsh64_i(2, 8)
    a.call_rel("fn_write8")
    a.exit()

    a.label("fn_pop16")
    a.ldxh(1, 7, OFF_SP)
    a.mov64_r(2, 1); a.add64_i(2, 2); a.and64_i(2, 0xFFFF)
    a.stxh(7, OFF_SP, 2)
    a.jlt_i(1, 0xFF80, "pop_chk_wram")
    a.jge_i(1, 0xFFFE, "pop_slow")
    a.sub64_i(1, 0xFF80 - OFF_HRAM); a.add64_r(1, 7); a.ldxh(0, 1, 0); a.exit()
    a.label("pop_chk_wram")
    a.jlt_i(1, 0xC000, "pop_slow")
    a.jge_i(1, 0xDFFF, "pop_slow")
    a.sub64_i(1, 0xC000 - OFF_WRAM); a.add64_r(1, 7); a.ldxh(0, 1, 0); a.exit()
    a.label("pop_slow")
    a.call_rel("fn_read16_wrap")
    a.exit()

    # =========================================================================
    # ULTRA-FAST 160x144 2bpp DMG HARDWARE PPU RENDERER (fn_render_ppu)
    #   Uses 256-entry .rodata bit-interleave LUTs (5 CU per 8-pixel tile row!)
    #   Supports: LCDC enable, BG enable, 0x9800/0x9C00 maps, 0x8000/0x8800 tiles,
    #             SCX/SCY scrolling, arbitrary BGP, Window (WY/WX), 40 OAM sprites
    #             (8x8 & 8x16, X/Y flip, OBP0/OBP1, BG-priority bit 7)!
    # =========================================================================
    a.label("fn_render_ppu")
    # Stack frame layout inside fn_render_ppu (fresh 4096 B frame!)
    P_STATE    = -8
    P_VRAM     = -16
    P_FB       = -24
    P_LCDC     = -32
    P_TILE_XOR = -40
    P_TILE_BAS = -48
    P_BGP_ID   = -56    # 1 if BGP == 0xE4 (identity), else 0
    P_BG_MAP   = -64
    P_SCY      = -72
    P_SCX      = -80
    P_FINE_X   = -88
    P_SH_AMT   = -96
    P_Y        = -104
    P_MAP_ROW  = -112
    P_TB_FY    = -120
    P_TILE_COL = -128
    P_FB_ROW   = -136
    P_RAW_ROW  = -144
    P_WIN_MAP  = -152
    P_WY       = -160
    P_WX0      = -168
    P_OAM_IDX  = -176
    P_SPR_H    = -184
    P_SPR_Y0   = -192
    P_SPR_X0   = -200
    P_SPR_TILE = -208
    P_SPR_ATTR = -216
    P_SPR_PAL  = -224
    P_SPR_ROW  = -232
    P_BG_Y_END = -240
    P_NIBBLE   = -264   # 16-byte nibble table for fast 16x16 BGP LUT build
    P_BGP_XOR  = -280   # XOR palette mask, or 0x10000 for arbitrary BGP
    P_BGP_LUT  = -288   # HEAP_BGP_LUT pointer (valid in general-BGP mode)

    a.stxdw(10, P_STATE, 7)
    a.mov64_r(0, 7); a.add64_i(0, OFF_VRAM); a.stxdw(10, P_VRAM, 0)
    a.mov64_r(0, 7); a.add64_i(0, OFF_FB);   a.stxdw(10, P_FB, 0)

    a.ldxb(0, 7, OFF_LCDC)
    a.stxdw(10, P_LCDC, 0)
    a.jset_i(0, 0x80, "ppu_lcd_on")
    # LCD off -> clear FB to 0
    a.ldxdw(1, 10, P_FB); a.mov64_i(2, 0); a.mov64_i(3, FB_SIZE)
    a.syscall("sol_memset_")
    a.exit()

    a.label("ppu_lcd_on")
    # Precompute tile addressing mode (LCDC bit 4: 1=0x8000 unsigned, 0=0x8800 signed)
    a.jset_i(0, 0x10, "ppu_t8000")
    a.stdw(10, P_TILE_XOR, 0x80)
    a.ldxdw(1, 10, P_VRAM); a.add64_i(1, 0x0800); a.stxdw(10, P_TILE_BAS, 1)
    a.ja("ppu_bgp_setup")
    a.label("ppu_t8000")
    a.stdw(10, P_TILE_XOR, 0)
    a.ldxdw(1, 10, P_VRAM); a.stxdw(10, P_TILE_BAS, 1)

    # Check BGP: identity fast path, XOR-palette mask, and 256-byte LUT fallback
    a.label("ppu_bgp_setup")
    a.ldxb(1, 7, OFF_BGP)
    a.jne_i(1, 0xE4, "ppu_bgp_other")
    a.stdw(10, P_BGP_ID, 1)
    a.ja("ppu_bg_chk")
    a.label("ppu_bgp_other")
    a.stdw(10, P_BGP_ID, 0)
    # Build 16-entry 2-pixel nibble table at r10 + P_NIBBLE
    a.mov64_i(2, 0)                                # n = 0..15
    a.label("bgp_nib_loop")
    a.mov64_r(3, 2); a.rsh64_i(3, 2)               # hi pixel (0..3)
    a.lsh64_i(3, 1); a.mov64_r(4, 1); a.rsh64_r(4, 3); a.and64_i(4, 3); a.lsh64_i(4, 2)
    a.mov64_r(3, 2); a.and64_i(3, 3)               # lo pixel (0..3)
    a.lsh64_i(3, 1); a.mov64_r(5, 1); a.rsh64_r(5, 3); a.and64_i(5, 3)
    a.or64_r(4, 5)
    a.mov64_r(3, 10); a.add64_i(3, P_NIBBLE); a.add64_r(3, 2)
    a.stxb(3, 0, 4)
    a.add64_i(2, 1); a.jlt_i(2, 16, "bgp_nib_loop")

    # Expand 16x16 -> 256-byte HEAP_BGP_LUT (only 1,280 CU!)
    a.lddw(6, HEAP_BGP_LUT)
    a.stxdw(10, P_BGP_LUT, 6)
    a.mov64_r(8, 10); a.add64_i(8, P_NIBBLE)
    a.mov64_i(2, 0)                                # hi = 0..15
    a.label("bgp_hi_loop")
    a.mov64_r(3, 8); a.add64_r(3, 2); a.ldxb(4, 3, 0); a.lsh64_i(4, 4)  # hi_val << 4
    a.mov64_i(5, 0)                                # lo = 0..15
    a.label("bgp_lo_loop")
    a.mov64_r(3, 8); a.add64_r(3, 5); a.ldxb(0, 3, 0)
    a.or64_r(0, 4)
    a.stxb(6, 0, 0)
    a.add64_i(6, 1)
    a.add64_i(5, 1); a.jlt_i(5, 16, "bgp_lo_loop")
    a.add64_i(2, 1); a.jlt_i(2, 16, "bgp_hi_loop")
    # Classify BGP as XOR-type palette (0xE4/0xB1/0x4E/0x1B) or arbitrary LUT ptr
    a.ldxdw(0, 10, P_BGP_LUT)
    a.jeq_i(1, 0x1B, "ppu_bgp_xchk")
    a.jeq_i(1, 0xB1, "ppu_bgp_xchk")
    a.jeq_i(1, 0x4E, "ppu_bgp_xchk")
    a.ja("ppu_bgp_xset")
    a.label("ppu_bgp_xchk")
    a.and64_i(1, 3); a.lsh64_i(1, 1)
    a.ldxh(0, 1, ro_xor_mask)
    a.label("ppu_bgp_xset")
    a.stxdw(10, P_BGP_XOR, 0)

    # =========================================================================
    # BG LAYER (LCDC bit 0)
    # =========================================================================
    a.label("ppu_bg_chk")
    a.ldxdw(7, 10, P_STATE)
    a.ldxdw(0, 10, P_LCDC)
    a.jset_i(0, 0x01, "ppu_bg_on")
    # BG disabled -> zero FB & HEAP_BG_RAW
    a.ldxdw(1, 10, P_FB); a.mov64_i(2, 0); a.mov64_i(3, FB_SIZE); a.syscall("sol_memset_")
    a.lddw(1, HEAP_BG_RAW); a.mov64_i(2, 0); a.mov64_i(3, FB_SIZE); a.syscall("sol_memset_")
    a.ja("ppu_oam_chk")

    a.label("ppu_bg_on")
    a.ldxdw(1, 10, P_VRAM)
    a.jset_i(0, 0x08, "ppu_bg_9c00")
    a.add64_i(1, 0x1800); a.ja("ppu_bg_map_ok")
    a.label("ppu_bg_9c00")
    a.add64_i(1, 0x1C00)
    a.label("ppu_bg_map_ok")
    a.stxdw(10, P_BG_MAP, 1)

    a.ldxb(0, 7, OFF_SCY); a.stxdw(10, P_SCY, 0)
    a.ldxb(1, 7, OFF_SCX); a.stxdw(10, P_SCX, 1)
    a.mov64_r(2, 1); a.rsh64_i(2, 3); a.stxdw(10, P_TILE_COL, 2)
    a.and64_i(1, 7); a.stxdw(10, P_FINE_X, 1)

    # If full-width Window (LCDC bit 5, WX == 7, WY < 144), BG only needs rows 0..WY!
    a.mov64_i(3, FB_HEIGHT)
    a.ldxdw(0, 10, P_LCDC)
    a.jset_i(0, 0x20, "ppu_bg_chk_win_clip")
    a.ja("ppu_bg_yend_ok")
    a.label("ppu_bg_chk_win_clip")
    a.ldxb(4, 7, OFF_WX); a.jne_i(4, 7, "ppu_bg_yend_ok")
    a.ldxb(5, 7, OFF_WY); a.jge_i(5, FB_HEIGHT, "ppu_bg_yend_ok")
    a.mov64_r(3, 5)
    a.label("ppu_bg_yend_ok")
    a.stxdw(10, P_BG_Y_END, 3)
    a.jeq_i(3, 0, "ppu_win_chk")

    a.jne_i(1, 0, "ppu_bg_scx_unaligned")

    # -------------------------------------------------------------------------
    # FAST PATH 1: SCX & 7 == 0 (tile-aligned X!)
    #   Split BGP==0xE4 (ultra-fast ~46k CU!) vs arbitrary BGP (~63k CU!)
    # -------------------------------------------------------------------------
    a.ldxdw(0, 10, P_BGP_ID)
    a.jeq_i(0, 0, "ppu_bg_aligned_bgp")

    # --- Fast path 1a: SCX&7==0 AND BGP==0xE4 ---
    a.stdw(10, P_Y, 0)
    a.ldxdw(8, 10, P_FB)                           # r8 = fb_ptr (advances +2 per tile)
    a.lddw(9, HEAP_BG_RAW)                         # r9 = bg_raw_ptr (advances +2 per tile)
    a.label("bg1a_y_loop")
    a.ldxdw(0, 10, P_Y)
    a.ldxdw(1, 10, P_SCY); a.add64_r(0, 1); a.and64_i(0, 0xFF)  # sy
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)           # (sy >> 3) * 32
    a.ldxdw(6, 10, P_BG_MAP); a.add64_r(6, 1)                   # r6 = tile_map_row_ptr
    a.and64_i(0, 7); a.lsh64_i(0, 1)                            # fine_y * 2
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)                 # r7 = tile_base + fine_y*2
    a.ldxdw(4, 10, P_TILE_COL)                                  # r4 = col (0..31)
    a.ldxdw(5, 10, P_TILE_XOR)                                  # r5 = tile_xor (0 or 0x80)
    a.mov64_i(3, 20)                                            # r3 = 20 tiles
    a.label("bg1a_x_loop")
    a.mov64_r(0, 4); a.and64_i(0, 31); a.add64_r(0, 6)
    a.ldxb(0, 0, 0)                                             # tile_id
    a.xor64_r(0, 5); a.lsh64_i(0, 4); a.add64_r(0, 7)           # tile_row_ptr
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)                            # lo, hi
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_le_lo)                     # lut_lo[lo]
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_le_hi)                     # lut_hi[hi]
    a.or64_r(1, 2)                                              # raw16!
    a.stxh(9, 0, 1); a.add64_i(9, 2)
    a.stxh(8, 0, 1); a.add64_i(8, 2)
    a.add64_i(4, 1)
    a.sub64_i(3, 1); a.jne_i(3, 0, "bg1a_x_loop")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.ldxdw(1, 10, P_BG_Y_END); a.jlt_r(0, 1, "bg1a_y_loop")
    a.ja("ppu_win_chk")

    # --- Fast path 1b: SCX&7==0 AND BGP!=0xE4 ---
    a.label("ppu_bg_aligned_bgp")
    a.stdw(10, P_Y, 0)
    a.ldxdw(8, 10, P_FB)
    a.lddw(9, HEAP_BG_RAW)
    a.label("bg1b_y_loop")
    a.ldxdw(0, 10, P_Y)
    a.ldxdw(1, 10, P_SCY); a.add64_r(0, 1); a.and64_i(0, 0xFF)
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)
    a.ldxdw(6, 10, P_BG_MAP); a.add64_r(6, 1)
    a.and64_i(0, 7); a.lsh64_i(0, 1)
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)
    a.ldxdw(4, 10, P_TILE_COL)
    a.ldxdw(5, 10, P_BGP_XOR)
    a.mov64_i(3, 20)
    a.label("bg1b_x_loop")
    a.mov64_r(0, 4); a.and64_i(0, 31); a.add64_r(0, 6)
    a.ldxb(0, 0, 0)
    a.ldxdw(1, 10, P_TILE_XOR); a.xor64_r(0, 1); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_le_lo)
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_le_hi)
    a.or64_r(1, 2)
    a.stxh(9, 0, 1); a.add64_i(9, 2)
    a.jgt_i(5, 0xFFFF, "bg1b_map_bgp")             # XOR-palette fast path (r5 = mask)
    a.xor64_r(1, 5); a.stxh(8, 0, 1)
    a.label("bg1b_x_next")
    a.add64_i(8, 2)
    a.add64_i(4, 1)
    a.sub64_i(3, 1); a.jne_i(3, 0, "bg1b_x_loop")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.ldxdw(1, 10, P_BG_Y_END); a.jlt_r(0, 1, "bg1b_y_loop")
    a.ja("ppu_win_chk")
    a.label("bg1b_map_bgp")
    a.mov64_r(0, 1); a.and64_i(0, 0xFF); a.add64_r(0, 5); a.ldxb(0, 0, 0); a.stxb(8, 0, 0)
    a.rsh64_i(1, 8); a.add64_r(1, 5); a.ldxb(1, 1, 0); a.stxb(8, 1, 1)
    a.ja("bg1b_x_next")

    # -------------------------------------------------------------------------
    # GENERAL PATH 2: SCX & 7 != 0 (pixel-smooth horizontal scrolling via BE LUT!)
    # -------------------------------------------------------------------------
    a.label("ppu_bg_scx_unaligned")
    # sh_amt = 16 - 2 * fine_x
    a.lsh64_i(1, 1)
    a.mov64_i(2, 16); a.sub64_r(2, 1); a.stxdw(10, P_SH_AMT, 2)
    a.stdw(10, P_Y, 0)
    a.ldxdw(8, 10, P_FB)
    a.lddw(9, HEAP_BG_RAW)

    a.label("bg2_y_loop")
    a.ldxdw(0, 10, P_Y)
    a.ldxdw(1, 10, P_SCY); a.add64_r(0, 1); a.and64_i(0, 0xFF)
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)
    a.ldxdw(6, 10, P_BG_MAP); a.add64_r(6, 1)
    a.and64_i(0, 7); a.lsh64_i(0, 1)
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)
    a.ldxdw(4, 10, P_TILE_COL)

    # Pre-fetch first tile into r5 = prev16 (BE)
    a.mov64_r(0, 4); a.and64_i(0, 31); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.ldxdw(1, 10, P_TILE_XOR); a.xor64_r(0, 1); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_be_lo)
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_be_hi)
    a.or64_r(1, 2); a.mov64_r(5, 1)                # r5 = prev16
    a.add64_i(4, 1)
    a.mov64_i(3, 20)

    a.label("bg2_x_loop")
    a.mov64_r(0, 4); a.and64_i(0, 31); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.ldxdw(1, 10, P_TILE_XOR); a.xor64_r(0, 1); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_be_lo)
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_be_hi)
    a.or64_r(1, 2)                                 # r1 = cur16 (BE)
    a.lsh64_i(5, 16); a.or64_r(5, 1)               # (prev16 << 16) | cur16
    a.ldxdw(2, 10, P_SH_AMT); a.rsh64_r(5, 2)
    a.be16(5)                                      # r5 = LE raw16!
    a.stxh(9, 0, 5); a.add64_i(9, 2)
    a.ldxdw(0, 10, P_BGP_ID); a.jeq_i(0, 0, "bg2_map_bgp")
    a.stxh(8, 0, 5); a.ja("bg2_x_next")
    a.label("bg2_map_bgp")
    a.ldxdw(2, 10, P_BGP_LUT)
    a.mov64_r(0, 5); a.and64_i(0, 0xFF); a.add64_r(0, 2); a.ldxb(0, 0, 0); a.stxb(8, 0, 0)
    a.rsh64_i(5, 8); a.add64_r(5, 2); a.ldxb(5, 5, 0); a.stxb(8, 1, 5)
    a.label("bg2_x_next")
    a.add64_i(8, 2)
    a.mov64_r(5, 1)                                # prev16 = cur16
    a.add64_i(4, 1)
    a.sub64_i(3, 1); a.jne_i(3, 0, "bg2_x_loop")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.ldxdw(1, 10, P_BG_Y_END); a.jlt_r(0, 1, "bg2_y_loop")

    # =========================================================================
    # WINDOW LAYER (LCDC bit 5, WY < 144, WX <= 166)
    # =========================================================================
    a.label("ppu_win_chk")
    a.ldxdw(7, 10, P_STATE)
    a.ldxdw(0, 10, P_LCDC)
    a.jset_i(0, 0x20, "ppu_win_on")
    a.ja("ppu_oam_chk")

    a.label("ppu_win_on")
    a.ldxb(1, 7, OFF_WY); a.jge_i(1, FB_HEIGHT, "ppu_oam_chk")
    a.ldxb(2, 7, OFF_WX); a.jgt_i(2, 166, "ppu_oam_chk")
    a.stxdw(10, P_WY, 1)
    a.mov64_r(3, 2); a.sub64_i(3, 7); a.stxdw(10, P_WX0, 3)

    a.ldxdw(4, 10, P_VRAM)
    a.jset_i(0, 0x40, "ppu_win_9c00")
    a.add64_i(4, 0x1800); a.ja("ppu_win_map_ok")
    a.label("ppu_win_9c00")
    a.add64_i(4, 0x1C00)
    a.label("ppu_win_map_ok")
    a.stxdw(10, P_WIN_MAP, 4)

    # Fast tile-aligned path when WX == 7 (wx0 == 0, used by almost all DMG games!)
    a.jne_i(2, 7, "ppu_win_general")

    # y = WY..143, fb_ptr = FB + WY*40, raw_ptr = HEAP_BG_RAW + WY*40
    a.stxdw(10, P_Y, 1)
    a.mov64_r(0, 1); a.lsh64_i(0, 5)               # WY * 32
    a.mov64_r(3, 1); a.lsh64_i(3, 3); a.add64_r(0, 3)  # WY * 40
    a.ldxdw(8, 10, P_FB); a.add64_r(8, 0)
    a.lddw(9, HEAP_BG_RAW); a.add64_r(9, 0)

    a.label("win_fast_y")
    a.ldxdw(0, 10, P_Y); a.ldxdw(1, 10, P_WY); a.sub64_r(0, 1)  # win_y
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)
    a.ldxdw(6, 10, P_WIN_MAP); a.add64_r(6, 1)
    a.and64_i(0, 7); a.lsh64_i(0, 1)
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)
    a.mov64_i(4, 0)                                # tx = 0..19
    a.label("win_fast_x")
    a.mov64_r(0, 6); a.add64_r(0, 4); a.ldxb(0, 0, 0)
    a.ldxdw(5, 10, P_TILE_XOR); a.xor64_r(0, 5); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_le_lo)
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_le_hi)
    a.or64_r(1, 2)
    a.stxh(9, 0, 1); a.add64_i(9, 2)
    a.ldxdw(0, 10, P_BGP_ID); a.jeq_i(0, 0, "win_fast_bgp")
    a.stxh(8, 0, 1); a.ja("win_fast_xn")
    a.label("win_fast_bgp")
    a.ldxdw(5, 10, P_BGP_LUT)
    a.mov64_r(0, 1); a.and64_i(0, 0xFF); a.add64_r(0, 5); a.ldxb(0, 0, 0); a.stxb(8, 0, 0)
    a.rsh64_i(1, 8); a.add64_r(1, 5); a.ldxb(1, 1, 0); a.stxb(8, 1, 1)
    a.label("win_fast_xn")
    a.add64_i(8, 2)
    a.add64_i(4, 1); a.jlt_i(4, 20, "win_fast_x")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.jlt_i(0, FB_HEIGHT, "win_fast_y")
    a.ja("ppu_oam_chk")

    # General pixel-by-pixel Window fallback (WX != 7)
    a.label("ppu_win_general")
    a.stxdw(10, P_Y, 1)
    a.label("win_gen_y")
    a.ldxdw(0, 10, P_Y)
    a.mov64_r(8, 0); a.lsh64_i(8, 5); a.mov64_r(1, 0); a.lsh64_i(1, 3); a.add64_r(8, 1)  # y * 40
    a.ldxdw(1, 10, P_FB); a.add64_r(1, 8); a.stxdw(10, P_FB_ROW, 1)
    a.lddw(1, HEAP_BG_RAW); a.add64_r(1, 8); a.stxdw(10, P_RAW_ROW, 1)
    a.ldxdw(1, 10, P_WY); a.sub64_r(0, 1)          # win_y
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)
    a.ldxdw(6, 10, P_WIN_MAP); a.add64_r(6, 1)
    a.and64_i(0, 7); a.lsh64_i(0, 1)
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)
    a.ldxdw(8, 10, P_WX0)                          # r8 = x = max(0, wx0)
    a.jsge_i(8, 0, "win_gen_x")
    a.mov64_i(8, 0)
    a.label("win_gen_x")
    a.ldxdw(0, 10, P_WX0); a.mov64_r(9, 8); a.sub64_r(9, 0)  # r9 = win_x
    a.mov64_r(0, 9); a.rsh64_i(0, 3); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.ldxdw(1, 10, P_TILE_XOR); a.xor64_r(0, 1); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.and64_i(9, 7); a.mov64_i(3, 7); a.sub64_r(3, 9)  # bit = 7 - (win_x & 7)
    a.rsh64_r(1, 3); a.and64_i(1, 1)
    a.rsh64_r(2, 3); a.and64_i(2, 1); a.lsh64_i(2, 1); a.or64_r(1, 2)  # r1 = cid (0..3)
    # Write raw cid to HEAP_BG_RAW and BGP-mapped shade to FB
    a.mov64_r(4, 8); a.rsh64_i(4, 2)               # byte_x
    a.mov64_r(5, 8); a.and64_i(5, 3); a.lsh64_i(5, 1)
    a.mov64_i(3, 6); a.sub64_r(3, 5)               # r3 = shift (6,4,2,0)
    a.mov64_i(5, 3); a.lsh64_r(5, 3); a.xor64_i(5, 0xFF)  # clear mask
    a.ldxdw(0, 10, P_RAW_ROW); a.add64_r(0, 4); a.ldxb(2, 0, 0)
    a.and64_r(2, 5); a.mov64_r(9, 1); a.lsh64_r(9, 3); a.or64_r(2, 9); a.stxb(0, 0, 2)
    a.ldxdw(0, 10, P_STATE); a.ldxb(2, 0, OFF_BGP)
    a.lsh64_i(1, 1); a.rsh64_r(2, 1); a.and64_i(2, 3); a.lsh64_r(2, 3)  # shade << shift
    a.ldxdw(0, 10, P_FB_ROW); a.add64_r(0, 4); a.ldxb(9, 0, 0)
    a.and64_r(9, 5); a.or64_r(9, 2); a.stxb(0, 0, 9)
    a.add64_i(8, 1); a.jlt_i(8, FB_WIDTH, "win_gen_x")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.jlt_i(0, FB_HEIGHT, "win_gen_y")

    # =========================================================================
    # OAM SPRITE LAYER (LCDC bit 1, 40 sprites in reverse priority 39..0)
    # =========================================================================
    a.label("ppu_oam_chk")
    a.ldxdw(7, 10, P_STATE)
    a.ldxdw(0, 10, P_LCDC)
    a.jset_i(0, 0x02, "ppu_oam_on")
    a.exit()

    a.label("ppu_oam_on")
    a.mov64_i(1, 8)
    a.jset_i(0, 0x04, "ppu_oam_8x16")
    a.ja("ppu_oam_h_ok")
    a.label("ppu_oam_8x16")
    a.mov64_i(1, 16)
    a.label("ppu_oam_h_ok")
    a.stxdw(10, P_SPR_H, 1)
    a.stdw(10, P_OAM_IDX, 39)

    a.label("oam_spr_loop")
    a.ldxdw(0, 10, P_OAM_IDX)
    a.lsh64_i(0, 2); a.add64_i(0, OFF_OAM); a.add64_r(0, 7)  # &OAM[4*i]
    a.ldxb(1, 0, 0)                                # sy
    a.jeq_i(1, 0, "oam_spr_next")
    a.jge_i(1, 160, "oam_spr_next")
    a.ldxb(2, 0, 1)                                # sx
    a.jeq_i(2, 0, "oam_spr_next")
    a.jge_i(2, 168, "oam_spr_next")

    a.sub64_i(1, 16); a.stxdw(10, P_SPR_Y0, 1)     # y0 (signed!)
    a.sub64_i(2, 8);  a.stxdw(10, P_SPR_X0, 2)     # x0 (signed!)
    a.ldxb(3, 0, 2);  a.stxdw(10, P_SPR_TILE, 3)
    a.ldxb(4, 0, 3);  a.stxdw(10, P_SPR_ATTR, 4)
    a.jset_i(4, 0x10, "oam_use_obp1")
    a.ldxb(5, 7, OFF_OBP0); a.ja("oam_pal_ok")
    a.label("oam_use_obp1")
    a.ldxb(5, 7, OFF_OBP1)
    a.label("oam_pal_ok")
    a.stxdw(10, P_SPR_PAL, 5)
    a.stdw(10, P_SPR_ROW, 0)

    a.label("oam_row_loop")
    a.ldxdw(0, 10, P_SPR_ROW)                      # row
    a.ldxdw(1, 10, P_SPR_Y0); a.add64_r(1, 0)      # py = y0 + row (signed!)
    a.jslt_i(1, 0, "oam_row_next")
    a.jsge_i(1, FB_HEIGHT, "oam_row_next")

    # Compute trow = (sprite_h - 1 - row) if yflip else row
    a.ldxdw(2, 10, P_SPR_ATTR)
    a.jset_i(2, 0x40, "oam_yflip")
    a.mov64_r(3, 0); a.ja("oam_trow_ok")
    a.label("oam_yflip")
    a.ldxdw(3, 10, P_SPR_H); a.sub64_i(3, 1); a.sub64_r(3, 0)
    a.label("oam_trow_ok")

    a.ldxdw(4, 10, P_SPR_TILE)
    a.ldxdw(5, 10, P_SPR_H)
    a.jeq_i(5, 8, "oam_tidx_ok")
    a.and64_i(4, 0xFE)
    a.jlt_i(3, 8, "oam_tidx_ok")
    a.add64_i(4, 1); a.and64_i(3, 7)
    a.label("oam_tidx_ok")

    # Fetch lo, hi from VRAM[tidx*16 + trow*2]
    a.lsh64_i(4, 4); a.lsh64_i(3, 1); a.add64_r(4, 3)
    a.ldxdw(5, 10, P_VRAM); a.add64_r(4, 5)
    a.ldxb(6, 4, 0)                                # r6 = lo
    a.ldxb(9, 4, 1)                                # r9 = hi
    a.mov64_r(0, 6); a.or64_r(0, 9)
    a.jeq_i(0, 0, "oam_row_next")                  # empty sprite row -> skip!

    # Precompute fb_row = FB + py*40 and raw_row = HEAP_BG_RAW + py*40
    a.mov64_r(0, 1); a.lsh64_i(0, 5); a.lsh64_i(1, 3); a.add64_r(0, 1)  # py * 40
    a.ldxdw(2, 10, P_FB); a.add64_r(2, 0); a.stxdw(10, P_FB_ROW, 2)
    a.lddw(2, HEAP_BG_RAW); a.add64_r(2, 0); a.stxdw(10, P_RAW_ROW, 2)

    # Loop col = 0..7 in r8
    a.mov64_i(8, 0)
    a.label("oam_col_loop")
    a.ldxdw(1, 10, P_SPR_X0); a.add64_r(1, 8)      # r1 = px = x0 + col (signed!)
    a.jslt_i(1, 0, "oam_col_next")
    a.jsge_i(1, FB_WIDTH, "oam_col_next")

    a.ldxdw(2, 10, P_SPR_ATTR)
    a.jset_i(2, 0x20, "oam_xflip")
    a.mov64_i(3, 7); a.sub64_r(3, 8); a.ja("oam_bit_ok")
    a.label("oam_xflip")
    a.mov64_r(3, 8)
    a.label("oam_bit_ok")

    a.mov64_r(4, 6); a.rsh64_r(4, 3); a.and64_i(4, 1)
    a.mov64_r(5, 9); a.rsh64_r(5, 3); a.and64_i(5, 1); a.lsh64_i(5, 1)
    a.or64_r(4, 5)                                 # r4 = cid (0..3)
    a.jeq_i(4, 0, "oam_col_next")                  # color 0 is transparent!

    # Compute byte_x = px >> 2 (r5) and bit_shift = 6 - 2*(px & 3) (r3)
    a.mov64_r(5, 1); a.rsh64_i(5, 2)
    a.and64_i(1, 3); a.lsh64_i(1, 1)
    a.mov64_i(3, 6); a.sub64_r(3, 1)               # r3 = shift

    # Check BG-priority bit 7 (attr & 0x80): skip if raw BG != 0
    a.jset_i(2, 0x80, "oam_chk_bg_prio")
    a.ja("oam_draw_px")
    a.label("oam_chk_bg_prio")
    a.ldxdw(0, 10, P_RAW_ROW); a.add64_r(0, 5); a.ldxb(0, 0, 0)
    a.rsh64_r(0, 3); a.and64_i(0, 3)
    a.jne_i(0, 0, "oam_col_next")

    a.label("oam_draw_px")
    # shade = (pal >> (cid * 2)) & 3
    a.ldxdw(2, 10, P_SPR_PAL)
    a.lsh64_i(4, 1); a.rsh64_r(2, 4); a.and64_i(2, 3)
    a.lsh64_r(2, 3)                                # shade << shift
    a.mov64_i(4, 3); a.lsh64_r(4, 3); a.xor64_i(4, 0xFF)
    a.ldxdw(0, 10, P_FB_ROW); a.add64_r(0, 5); a.ldxb(1, 0, 0)
    a.and64_r(1, 4); a.or64_r(1, 2); a.stxb(0, 0, 1)

    a.label("oam_col_next")
    a.add64_i(8, 1); a.jlt_i(8, 8, "oam_col_loop")

    a.label("oam_row_next")
    a.ldxdw(0, 10, P_SPR_ROW); a.add64_i(0, 1); a.stxdw(10, P_SPR_ROW, 0)
    a.ldxdw(1, 10, P_SPR_H); a.jlt_r(0, 1, "oam_row_loop")

    a.label("oam_spr_next")
    a.ldxdw(0, 10, P_OAM_IDX)
    a.jeq_i(0, 0, "oam_done")
    a.sub64_i(0, 1); a.stxdw(10, P_OAM_IDX, 0)
    a.ja("oam_spr_loop")

    a.label("oam_done")
    a.exit()

    # Out-of-line slow-path fetch stubs (keep the hot fast path fall-through)
    for lbl_slow, lbl_cont, dst, pres in slow8_stubs:
        a.label(lbl_slow)
        if pres is not None:
            a.stxdw(10, STK_S0, pres)
        a.mov64_r(1, 8)
        a.call_rel("fn_fetch8_slow")
        a.mov64_r(8, 1)
        if dst != 0:
            a.mov64_r(dst, 0)
        if pres is not None:
            a.ldxdw(pres, 10, STK_S0)
        a.ja(lbl_cont)
    for lbl_slow, lbl_cont, dst, pres in slow16_stubs:
        a.label(lbl_slow)
        if pres is not None:
            a.stxdw(10, STK_S0, pres)
        a.mov64_r(1, 8)
        a.call_rel("fn_fetch16_slow")
        a.mov64_r(8, 1)
        if dst != 0:
            a.mov64_r(dst, 0)
        if pres is not None:
            a.ldxdw(pres, 10, STK_S0)
        a.ja(lbl_cont)

    return a.build_elf()


def main():
    out_dir = Path(__file__).resolve().parent / "build"
    out_dir.mkdir(parents=True, exist_ok=True)
    elf = build_gameboy_elf()
    out_path = out_dir / "gameboy.so"
    out_path.write_bytes(elf)
    # Count instructions in .text section
    e_phoff = struct.unpack_from("<Q", elf, 32)[0]
    e_phentsize = struct.unpack_from("<H", elf, 54)[0]
    e_phnum = struct.unpack_from("<H", elf, 56)[0]
    ro_sz = tx_sz = 0
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, _, _, p_vaddr, _, p_filesz, _, _ = struct.unpack_from("<IIQQQQQQ", elf, off)
        if p_type == 1:
            if p_vaddr == 0: ro_sz = p_filesz
            elif p_vaddr == 0x100000000: tx_sz = p_filesz
    print(f"Built {out_path}: {len(elf):,} bytes ELF (.rodata={ro_sz:,} B, .text={tx_sz:,} B = {tx_sz//8:,} sBPFv3 insns)")


if __name__ == "__main__":
    main()
