#!/usr/bin/env python3
"""
sbpf-gameboy: Real Nintendo Game Boy (Sharp LR35902 CPU + 160x144 2bpp Tile/Window/OAM PPU)
Emulator in Hand-Tuned Planck-Style sBPFv3 Assembly for Solana L1!

Planck-style CPU Core Optimizations:
  - Direct O(1) 256-entry `.rodata` opcode jump table via sBPFv3 `callx`
  - 16x unrolled fetch-dispatch superloop (`cpu_loop_x16`) with zero-overhead EI delay gating
  - Register-resident hot LR35902 state:
      r2 = F (flags 0x00..0xF0)
      r3 = host_pc (rom_ptr + PC, or negative TAG_* sentinel on cold break)
      r4 = steps_left
      r5 = A (accumulator 0x00..0xFF)
      r6 = rom_ptr (pinned, callee-saved)
      r7 = state_ptr (pinned, callee-saved)
      r8 = rom_ptr + fast_lim - 1 (1-CU Bank 0 bounds + EI-clean guard; 0 during EI delay)
      r9 = flat_rom_lim (1-CU flat ROM read bounds check covering 0x0000..0x7FFF on 32 KB ROMs)
  - Zero-call inline memory fast-paths with direct tail-`exit` for flat ROM (`0x0000..0x7FFF`),
    WRAM (`0xC000..0xDFFF`), and HRAM (`0xFF80..0xFFFE`), `.rodata` flag LUTs, and cycle-exact
    standard LR35902 multi-byte arithmetic peephole fast-paths.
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
    OFF_LOOP_READ, OFF_LOOP_WRITE, OFF_ROM_PUBKEY, OFF_AUTH_16,
    OFF_VRAM, OFF_WRAM, OFF_OAM, OFF_HRAM, OFF_FB,
    FB_WIDTH, FB_HEIGHT, FB_STRIDE, FB_SIZE,
    IX_INIT, IX_WRITE_ROM_CHUNK, IX_STEP_FRAME, IX_CLOSE_ACCT,
    ERR_BAD_IX, ERR_BAD_ACCT, ERR_BAD_ROM, ERR_UNINIT, ERR_ILLEGAL_OP,
    ILLEGAL_OPCODES, NINTENDO_LOGO,
    DMG_INIT_AF, DMG_INIT_BC, DMG_INIT_DE, DMG_INIT_HL, DMG_INIT_SP, DMG_INIT_PC,
    DMG_INIT_LCDC, DMG_INIT_STAT, DMG_INIT_BGP, DMG_INIT_OBP0, DMG_INIT_OBP1,
    T_CYCLES_PER_INSN, T_CYCLES_PER_FRAME, DIV_DELTA_VBLANK,
)

# Solana 32 KB zero-initialized Heap layout (0x300000000..0x300008000)
HEAP_META       = 0x300000000
H_MAX_INSNS     = 0
H_RENDER_PPU    = 8
H_IN_VBLANK_ISR = 16
H_HALT_FF       = 24
H_MEMCMP_RES    = 32
H_NUM_BANKS     = 40
H_ROM_LEN       = 48
H_VBLANK_DONE   = 56
H_VB_R9         = 64
H_LOOP_TGT      = 72
H_LOOP_CNT      = 80
H_SAVED_HPC     = 88

HEAP_BGP_LUT    = 0x300000100  # 256 B: 4-pixel raw 2bpp -> 4-pixel BGP-mapped 2bpp
HEAP_BG_RAW     = 0x300000400  # 5,760 B: raw 2bpp BG/Window colors for OAM BG-priority bit 7

# Stack slots inside entrypoint (main frame)
STK_A0_PTR    = -8
STK_A0_LEN    = -16
STK_A0_WR     = -24
STK_A1_PTR    = -32
STK_A1_LEN    = -40
STK_A1_WR     = -48
STK_NUM_ACCT  = -56
STK_IX_PTR    = -64
STK_IX_LEN    = -72
STK_A0_SIGNER = -80
STK_SAVED_R8  = -88
STK_A0_KEY_PTR = -96
STK_A2_KEY_PTR = -104
STK_A2_SIGNER  = -112

# Negative host_pc sentinel tags for zero-overhead break out of cpu_loop_x16
TAG_DONE    = -1
TAG_ILLEGAL = -2
TAG_RECHECK = -3
TAG_EI      = -4
TAG_MBC1    = -5

REG8_MEM_OFF = [OFF_B, OFF_C, OFF_D, OFF_E, OFF_H, OFF_L, None, None]
REG16_OFF    = [OFF_BC, OFF_DE, OFF_HL, OFF_SP]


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


def build_flag_luts() -> tuple[bytes, bytes, bytes, bytes, bytes, bytes]:
    """Precompute branchless LR35902 flag tables in .rodata."""
    inc_f   = bytes([(0x80 if r == 0 else 0) | (0x20 if (r & 0xF) == 0 else 0) for r in range(256)])
    dec_f   = bytes([0x40 | (0x80 if r == 0 else 0) | (0x20 if (r & 0xF) == 0xF else 0) for r in range(256)])
    logic_z = bytes([0x80 if r == 0 else 0x00 for r in range(256)])
    and_z   = bytes([0xA0 if r == 0 else 0x20 for r in range(256)])
    add_zc  = bytes([(0x80 if (s & 0xFF) == 0 else 0) | (0x10 if s >= 0x100 else 0) for s in range(512)])
    sub_zc  = bytes([0x40 | (0x80 if (d & 0xFF) == 0 else 0) | (0x10 if d >= 0x100 else 0) for d in range(512)])
    return inc_f, dec_f, logic_z, and_z, add_zc, sub_zc


def build_gameboy_elf() -> bytes:
    a = Asm()

    # =========================================================================
    # .rodata (virtual address 0x0 — direct indexed loads with zero base reg!)
    # =========================================================================
    le_lo, le_hi, be_lo, be_hi = build_interleave_luts()
    ro_le_lo = a.ro_bytes(le_lo, align=8)       # 0
    ro_le_hi = a.ro_bytes(le_hi, align=8)       # 512
    ro_be_lo = a.ro_bytes(be_lo, align=8)       # 1024
    ro_be_hi = a.ro_bytes(be_hi, align=8)       # 1536
    assert ro_le_lo == 0 and ro_le_hi == 512 and ro_be_lo == 1024 and ro_be_hi == 1536

    inc_f, dec_f, logic_z, and_z, add_zc, sub_zc = build_flag_luts()
    ro_inc_flags = a.ro_bytes(inc_f, align=8)
    ro_dec_flags = a.ro_bytes(dec_f, align=8)
    ro_logic_z   = a.ro_bytes(logic_z, align=8)
    ro_and_z     = a.ro_bytes(and_z, align=8)
    ro_add_zc    = a.ro_bytes(add_zc, align=8)
    ro_sub_zc    = a.ro_bytes(sub_zc, align=8)

    ro_reg8_off  = a.ro_bytes(bytes([OFF_B, OFF_C, OFF_D, OFF_E, OFF_H, OFF_L, 0, OFF_A]), align=8)
    ro_timer_per = a.ro_bytes(struct.pack("<4H", 1024, 16, 64, 256), align=8)
    ro_nintendo  = a.ro_bytes(NINTENDO_LOGO, align=8)
    ro_xor_mask  = a.ro_bytes(struct.pack("<4H", 0, 0x5555, 0xAAAA, 0xFFFF), align=8)

    # 256-entry O(1) primary opcode jump table (2,048 B in .rodata)
    a.ro_align(8)
    ro_op_tbl = len(a.rodata)
    for op in range(256):
        lbl = "op_illegal" if op in ILLEGAL_OPCODES else f"op_{op:02x}"
        a.ro_label_ptr(lbl)

    _uid = [0]
    def uid(prefix: str) -> str:
        _uid[0] += 1
        return f"{prefix}_{_uid[0]}"

    def sext8(r: int):
        a.lsh64_i(r, 56)
        a.arsh64_i(r, 56)

    slow8_stubs = []
    slow16_stubs = []

    def emit_fetch8(dst: int):
        """Fetch u8 at host_pc (r3) into dst (0 or 1), increment r3. Preserves r2, r4, r5."""
        assert dst in (0, 1)
        lbl_slow = uid("f8s")
        lbl_cont = uid("f8c")
        a.jge_r(3, 8, lbl_slow)
        a.ldxb(dst, 3, 0)
        a.add64_i(3, 1)
        a.label(lbl_cont)
        slow8_stubs.append((lbl_slow, lbl_cont, dst))

    def emit_fetch16(dst: int):
        """Fetch u16 LE at host_pc (r3) into dst (0 or 1), increment r3 by 2. Preserves r2, r4, r5."""
        assert dst in (0, 1)
        lbl_slow = uid("f16s")
        lbl_cont = uid("f16c")
        a.jge_r(3, 8, lbl_slow)
        a.ldxh(dst, 3, 0)
        a.add64_i(3, 2)
        a.label(lbl_cont)
        slow16_stubs.append((lbl_slow, lbl_cont, dst))

    def emit_set_tag(tag_imm: int):
        """Save current host_pc (r3) to H_SAVED_HPC (if not already tagged) and tag r3."""
        lbl_done = uid("tag_ok")
        a.jslt_i(3, 0, lbl_done)
        a.lddw(0, HEAP_META)
        a.stxdw(0, H_SAVED_HPC, 3)
        a.mov64_i(3, tag_imm)
        a.label(lbl_done)

    def emit_read8_inline(addr_reg: int, dst_reg: int, prefer_wram: bool = False, tail_exit: bool = False):
        """Inline zero-call fast-path read8(addr_reg) -> dst_reg.
        Clobbers r0, r1 (never touches r2=F, r3=host_pc, r4=steps_left, r5=A unless dst_reg==5)."""
        assert addr_reg in (0, 1) and dst_reg in (0, 1, 5)
        lbl_not_rom = uid("rnr")
        lbl_not_wram = uid("rnw")
        lbl_done = uid("rdn")
        if prefer_wram:
            if addr_reg != 1:
                a.mov64_r(1, addr_reg)
            a.mov64_r(0, 1)
            a.sub64_i(0, 0xC000)
            a.jge_i(0, 0x2000, lbl_not_wram)
            a.add64_r(0, 7)
            a.ldxb(dst_reg, 0, OFF_WRAM)
            if tail_exit: a.exit()
            else: a.ja(lbl_done)
            a.label(lbl_not_wram)
            a.jge_r(1, 9, lbl_not_rom)
            a.add64_r(1, 6)
            a.ldxb(dst_reg, 1, 0)
            if tail_exit: a.exit()
            else: a.ja(lbl_done)
            a.label(lbl_not_rom)
            a.call_rel("fn_read8")
            if dst_reg != 0:
                a.mov64_r(dst_reg, 0)
            if tail_exit: a.exit()
            else: a.label(lbl_done)
        else:
            if addr_reg != 1:
                a.mov64_r(1, addr_reg)
            a.jge_r(1, 9, lbl_not_rom)
            a.add64_r(1, 6)
            a.ldxb(dst_reg, 1, 0)
            if tail_exit: a.exit()
            else: a.ja(lbl_done)
            a.label(lbl_not_rom)
            a.mov64_r(0, 1)
            a.sub64_i(0, 0xC000)
            a.jge_i(0, 0x2000, lbl_not_wram)
            a.add64_r(0, 7)
            a.ldxb(dst_reg, 0, OFF_WRAM)
            if tail_exit: a.exit()
            else: a.ja(lbl_done)
            a.label(lbl_not_wram)
            a.call_rel("fn_read8")
            if dst_reg != 0:
                a.mov64_r(dst_reg, 0)
            if tail_exit: a.exit()
            else: a.label(lbl_done)

    def emit_write8_inline(addr_reg: int, val_reg: int, tail_exit: bool = False):
        """Inline zero-call WRAM fast-path write8(addr_reg, val_reg).
        Clobbers r0, r1, r8 (preserves r2=F, r3=host_pc, r4=steps_left, r5=A)."""
        assert addr_reg in (0, 1) and val_reg in (0, 5)
        lbl_slow = uid("wslow")
        lbl_done = uid("wdn")
        a.stb(7, OFF_LOOP_WRITE, 1)
        if addr_reg == 0 and val_reg == 0:
            raise ValueError("addr_reg and val_reg cannot both be r0")
        if addr_reg != 1:
            a.mov64_r(1, addr_reg)
        a.mov64_r(8, 1)
        a.sub64_i(8, 0xC000)
        a.jge_i(8, 0x2000, lbl_slow)
        a.add64_r(8, 7)
        a.stxb(8, OFF_WRAM, val_reg)
        if tail_exit: a.exit()
        else: a.ja(lbl_done)
        a.label(lbl_slow)
        if val_reg != 0:
            a.mov64_r(0, val_reg)
        a.call_rel("fn_write8")
        if tail_exit: a.exit()
        else: a.label(lbl_done)

    def emit_push16_inline_r1(tail_exit: bool = False):
        """Push u16 in r1 onto stack (inline WRAM SP fast-path; preserves OFF_LOOP_WRITE and r2..r5)."""
        lbl_slow = uid("pshs")
        lbl_done = uid("pshd")
        a.ldxh(0, 7, OFF_SP)
        a.sub64_i(0, 2); a.and64_i(0, 0xFFFF)
        a.sub64_i(0, 0xC000)
        a.jge_i(0, 0x1FFF, lbl_slow)
        a.mov64_r(8, 0); a.add64_i(8, 0xC000); a.stxh(7, OFF_SP, 8)
        a.add64_r(0, 7); a.stxh(0, OFF_WRAM, 1)
        if tail_exit: a.exit()
        else: a.ja(lbl_done)
        a.label(lbl_slow)
        a.call_rel("fn_push16")
        if tail_exit: a.exit()
        else: a.label(lbl_done)

    def emit_pop16_inline_r0():
        """Pop u16 from stack into r0 (inline WRAM SP fast-path; preserves r2..r5)."""
        lbl_slow = uid("pops")
        lbl_done = uid("popd")
        a.ldxh(1, 7, OFF_SP)
        a.mov64_r(0, 1)
        a.sub64_i(0, 0xC000)
        a.jge_i(0, 0x1FFF, lbl_slow)
        a.add64_i(1, 2)
        a.stxh(7, OFF_SP, 1)
        a.add64_r(0, 7)
        a.ldxh(0, 0, OFF_WRAM)
        a.ja(lbl_done)
        a.label(lbl_slow)
        a.call_rel("fn_pop16")
        a.label(lbl_done)

    def emit_check_cc_false(cc: int, fail_lbl: str):
        """Jump to fail_lbl if condition cc (0=NZ, 1=Z, 2=NC, 3=C) is FALSE (checks r2=F in 0x00..0xF0)."""
        if cc == 0:    # NZ false => Z set (0x80)
            a.jset_i(2, 0x80, fail_lbl)
        elif cc == 1:  # Z false => Z clear (r2 < 0x80 since r2 in 0x00..0xF0!)
            a.jlt_i(2, 0x80, fail_lbl)
        elif cc == 2:  # NC false => C set (0x10)
            a.jset_i(2, 0x10, fail_lbl)
        else:          # C false => C clear
            lbl_pass = uid("ccp")
            a.jset_i(2, 0x10, lbl_pass)
            a.ja(fail_lbl)
            a.label(lbl_pass)

    def emit_alu_op_r1(alu_op: int):
        """Execute 8-bit ALU op (0..7) on r5 (A) with operand in r1 (0..255), updating r5 and r2 (F)."""
        if alu_op == 0:  # ADD A, r1
            a.mov64_r(0, 5); a.add64_r(0, 1)
            a.ldxb(2, 0, ro_add_zc)
            a.xor64_r(5, 1); a.xor64_r(5, 0); a.and64_i(5, 0x10); a.lsh64_i(5, 1); a.or64_r(2, 5)
            a.mov64_r(5, 0); a.and64_i(5, 0xFF)
        elif alu_op == 1:  # ADC A, r1
            a.mov64_r(0, 2); a.rsh64_i(0, 4); a.and64_i(0, 1)
            a.add64_r(0, 5); a.add64_r(0, 1)
            a.ldxb(2, 0, ro_add_zc)
            a.xor64_r(5, 1); a.xor64_r(5, 0); a.and64_i(5, 0x10); a.lsh64_i(5, 1); a.or64_r(2, 5)
            a.mov64_r(5, 0); a.and64_i(5, 0xFF)
        elif alu_op == 2:  # SUB r1
            a.mov64_r(0, 5); a.sub64_r(0, 1); a.and64_i(0, 0x1FF)
            a.ldxb(2, 0, ro_sub_zc)
            a.xor64_r(5, 1); a.xor64_r(5, 0); a.and64_i(5, 0x10); a.lsh64_i(5, 1); a.or64_r(2, 5)
            a.mov64_r(5, 0); a.and64_i(5, 0xFF)
        elif alu_op == 3:  # SBC A, r1
            a.mov64_r(8, 2); a.rsh64_i(8, 4); a.and64_i(8, 1)
            a.mov64_r(0, 5); a.sub64_r(0, 1); a.sub64_r(0, 8)
            a.mov64_r(8, 0); a.rsh64_i(8, 63); a.lsh64_i(8, 8)
            a.and64_i(0, 0xFF); a.or64_r(8, 0)
            a.ldxb(2, 8, ro_sub_zc)
            a.xor64_r(5, 1); a.xor64_r(5, 0); a.and64_i(5, 0x10); a.lsh64_i(5, 1); a.or64_r(2, 5)
            a.mov64_r(5, 0)
        elif alu_op == 4:  # AND r1
            a.and64_r(5, 1)
            a.ldxb(2, 5, ro_and_z)
        elif alu_op == 5:  # XOR r1
            a.xor64_r(5, 1)
            a.ldxb(2, 5, ro_logic_z)
        elif alu_op == 6:  # OR r1
            a.or64_r(5, 1)
            a.ldxb(2, 5, ro_logic_z)
        else:              # CP r1
            a.mov64_r(0, 5); a.sub64_r(0, 1); a.and64_i(0, 0x1FF)
            a.ldxb(2, 0, ro_sub_zc)
            a.xor64_r(0, 5); a.xor64_r(0, 1); a.and64_i(0, 0x10); a.lsh64_i(0, 1); a.or64_r(2, 0)

    # =========================================================================
    # Entrypoint: parse Accounts 0 & 1 and Instruction Data
    # =========================================================================
    a.mov64_r(6, 1)
    a.ldxdw(7, 6, 0)
    a.stxdw(10, STK_NUM_ACCT, 7)
    a.jeq_i(7, 0, "err_bad_acct")

    a.ldxb(0, 6, 8); a.jne_i(0, 0xFF, "err_bad_acct")
    a.ldxb(0, 6, 9); a.stxdw(10, STK_A0_SIGNER, 0)
    a.ldxb(0, 6, 10); a.stxdw(10, STK_A0_WR, 0)
    a.mov64_r(0, 6); a.add64_i(0, 16); a.stxdw(10, STK_A0_KEY_PTR, 0)
    a.ldxdw(8, 6, 88); a.stxdw(10, STK_A0_LEN, 8)
    a.mov64_r(9, 6); a.add64_i(9, 96)
    a.stxdw(10, STK_A0_PTR, 9)

    a.mov64_r(2, 6); a.add64_i(2, 8)
    a.mov64_i(5, 0)
    a.stdw(10, STK_A1_LEN, 0)
    a.stdw(10, STK_A1_PTR, 0)
    a.stdw(10, STK_A1_WR, 0)
    a.stdw(10, STK_A2_KEY_PTR, 0)
    a.stdw(10, STK_A2_SIGNER, 0)

    a.label("walk_acct")
    a.ldxb(0, 2, 0); a.jeq_i(0, 0xFF, "walk_full")
    a.add64_i(2, 8); a.ja("walk_next")
    a.label("walk_full")
    a.jne_i(5, 1, "walk_skip_a1")
    a.ldxb(0, 2, 2); a.stxdw(10, STK_A1_WR, 0)
    a.ldxdw(4, 2, 80); a.stxdw(10, STK_A1_LEN, 4)
    a.mov64_r(0, 2); a.add64_i(0, 88); a.stxdw(10, STK_A1_PTR, 0)
    a.label("walk_skip_a1")
    a.jne_i(5, 2, "walk_skip_a2")
    a.ldxb(0, 2, 1); a.stxdw(10, STK_A2_SIGNER, 0)
    a.mov64_r(0, 2); a.add64_i(0, 8); a.stxdw(10, STK_A2_KEY_PTR, 0)
    a.label("walk_skip_a2")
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
    a.jle_i(0, MAX_ROM_SIZE, "wrom_limit_ok")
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
    a.ldxdw(2, 1, -16)
    a.ldxdw(3, 10, STK_A1_PTR)
    a.ldxdw(4, 3, -16)
    a.mov64_r(5, 4); a.add64_r(5, 2)
    a.jlt_r(5, 4, "err_bad_acct")
    a.stdw(1, -16, 0)
    a.stxdw(3, -16, 5)
    a.ldxdw(0, 10, STK_A0_LEN)
    a.jlt_i(0, 8, "close_skip_zero")
    a.stdw(1, 0, 0)
    a.label("close_skip_zero")
    a.stdw(1, -8, 0)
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

    # If 3+ accounts are passed, Account 2 must be a distinct signer account.
    a.ldxdw(0, 10, STK_NUM_ACCT)
    a.jlt_i(0, 3, "init_chk_locked")
    a.ldxdw(0, 10, STK_A2_SIGNER); a.jeq_i(0, 0, "err_bad_acct")

    # Anti-wipe invariant: an already-initialized StateAcct with non-zero OFF_AUTH_16
    # may only be re-initialized by a matching signed Account 2 (blocks 2-account wipes).
    a.label("init_chk_locked")
    a.ldxdw(0, 7, OFF_MAGIC)
    a.lddw(1, MAGIC_U64)
    a.jne_r(0, 1, "init_auth_ok")
    a.ldxb(0, 7, OFF_INITIALIZED); a.jne_i(0, 1, "init_auth_ok")
    a.ldxdw(0, 7, OFF_AUTH_16)
    a.ldxdw(1, 7, OFF_AUTH_16 + 8)
    a.or64_r(0, 1); a.jeq_i(0, 0, "init_auth_ok")
    a.ldxdw(0, 10, STK_NUM_ACCT); a.jlt_i(0, 3, "err_bad_acct")
    a.ldxdw(0, 10, STK_A2_SIGNER); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(3, 10, STK_A2_KEY_PTR)
    a.ldxdw(0, 3, 0); a.ldxdw(1, 7, OFF_AUTH_16);     a.jne_r(0, 1, "err_bad_acct")
    a.ldxdw(0, 3, 8); a.ldxdw(1, 7, OFF_AUTH_16 + 8); a.jne_r(0, 1, "err_bad_acct")
    a.label("init_auth_ok")

    a.mov64_r(1, 6); a.add64_i(1, 0x0104)
    a.mov64_i(2, ro_nintendo)
    a.mov64_i(3, 48)
    a.lddw(4, HEAP_META + H_MEMCMP_RES)
    a.syscall("sol_memcmp_")
    a.lddw(4, HEAP_META + H_MEMCMP_RES)
    a.ldxw(0, 4, 0)
    a.jne_i(0, 0, "err_bad_rom")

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

    a.mov64_r(1, 7); a.mov64_i(2, 0); a.mov64_i(3, STATE_SIZE)
    a.syscall("sol_memset_")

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
    # Pin Account 0 (RomAcct) 32-byte Pubkey at OFF_ROM_PUBKEY (80..111).
    a.ldxdw(3, 10, STK_A0_KEY_PTR)
    a.ldxdw(0, 3, 0);  a.stxdw(7, OFF_ROM_PUBKEY, 0)
    a.ldxdw(0, 3, 8);  a.stxdw(7, OFF_ROM_PUBKEY + 8, 0)
    a.ldxdw(0, 3, 16); a.stxdw(7, OFF_ROM_PUBKEY + 16, 0)
    a.ldxdw(0, 3, 24); a.stxdw(7, OFF_ROM_PUBKEY + 24, 0)
    # In 3-account mode pin Account 2 (AuthoritySigner) first 16 bytes at OFF_AUTH_16 (112..127).
    a.ldxdw(0, 10, STK_NUM_ACCT)
    a.jlt_i(0, 3, "init_pin_done")
    a.ldxdw(3, 10, STK_A2_KEY_PTR)
    a.ldxdw(0, 3, 0); a.stxdw(7, OFF_AUTH_16, 0)
    a.ldxdw(0, 3, 8); a.stxdw(7, OFF_AUTH_16 + 8, 0)
    a.label("init_pin_done")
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

    # Verify RomAcct pubkey matches pinned OFF_ROM_PUBKEY (80..111).
    a.ldxdw(3, 10, STK_A0_KEY_PTR)
    a.ldxdw(0, 3, 0);  a.ldxdw(1, 7, OFF_ROM_PUBKEY);      a.jne_r(0, 1, "err_bad_rom")
    a.ldxdw(0, 3, 8);  a.ldxdw(1, 7, OFF_ROM_PUBKEY + 8);  a.jne_r(0, 1, "err_bad_rom")
    a.ldxdw(0, 3, 16); a.ldxdw(1, 7, OFF_ROM_PUBKEY + 16); a.jne_r(0, 1, "err_bad_rom")
    a.ldxdw(0, 3, 24); a.ldxdw(1, 7, OFF_ROM_PUBKEY + 24); a.jne_r(0, 1, "err_bad_rom")

    # Authority-locked StateAcct requires signed Account 2 matching OFF_AUTH_16 (112..127).
    a.ldxdw(0, 7, OFF_AUTH_16)
    a.ldxdw(1, 7, OFF_AUTH_16 + 8)
    a.or64_r(0, 1)
    a.jeq_i(0, 0, "sf_auth_ok")
    a.ldxdw(0, 10, STK_NUM_ACCT); a.jlt_i(0, 3, "err_bad_acct")
    a.ldxdw(0, 10, STK_A2_SIGNER); a.jeq_i(0, 0, "err_bad_acct")
    a.ldxdw(3, 10, STK_A2_KEY_PTR)
    a.ldxdw(0, 3, 0); a.ldxdw(1, 7, OFF_AUTH_16);     a.jne_r(0, 1, "err_bad_acct")
    a.ldxdw(0, 3, 8); a.ldxdw(1, 7, OFF_AUTH_16 + 8); a.jne_r(0, 1, "err_bad_acct")
    a.label("sf_auth_ok")

    a.ldxb(0, 2, 1); a.stxb(7, OFF_JOYP_STATE, 0)
    a.ldxh(4, 2, 2)                                # r4 = steps_left (PINNED)
    a.ldxb(1, 2, 4)                                # render_ppu

    a.lddw(5, HEAP_META)
    a.ldxdw(0, 10, STK_A0_LEN)
    a.jle_i(0, MAX_ROM_SIZE, "sf_rlen_ok")
    a.mov64_i(0, MAX_ROM_SIZE)
    a.label("sf_rlen_ok")
    a.stxdw(5, H_ROM_LEN, 0)

    a.mov64_r(8, 0)
    a.jle_i(8, 0x4000, "sf_flim_ok")
    a.mov64_i(8, 0x4000)
    a.label("sf_flim_ok")
    a.sub64_i(8, 1)
    a.add64_r(8, 6)                                # r8 = rom_ptr + fast_lim - 1 (PINNED)

    a.mov64_r(2, 0); a.rsh64_i(2, 14)
    a.jne_i(2, 0, "sf_nb_ok")
    a.mov64_i(2, 1)
    a.label("sf_nb_ok")
    a.stxdw(5, H_NUM_BANKS, 2)
    a.stxdw(5, H_MAX_INSNS, 4)
    a.stxdw(5, H_RENDER_PPU, 1)
    a.stdw(5, H_IN_VBLANK_ISR, 0)
    a.stdw(5, H_HALT_FF, 0)
    a.stdw(5, H_VBLANK_DONE, 0)
    a.mov64_r(2, 4); a.sub64_i(2, 16416); a.stxdw(5, H_VB_R9, 2)
    a.mov64_i(2, -1); a.stxdw(5, H_LOOP_TGT, 2)
    a.stdw(5, H_LOOP_CNT, 0)
    a.sth(7, OFF_LOOP_READ, 0)

    # Compute r9 = flat_rom_lim
    a.mov64_r(9, 0)
    a.jlt_i(0, 0x4000, "sf_r9_done")
    a.mov64_i(9, 0x4000)
    a.jlt_i(0, 0x8000, "sf_r9_done")
    a.ldxb(2, 7, OFF_ROM_BANK)
    a.jne_i(2, 1, "sf_r9_chk_32k")
    a.mov64_i(9, 0x8000)
    a.ja("sf_r9_done")
    a.label("sf_r9_chk_32k")
    a.jne_i(0, 0x8000, "sf_r9_done")
    a.and64_i(2, 1); a.jeq_i(2, 0, "sf_r9_done")
    a.mov64_i(9, 0x8000)
    a.label("sf_r9_done")

    a.ldxb(0, 7, OFF_LY)
    a.jlt_i(0, 144, "sf_ly_ok")
    a.stb(7, OFF_LY, 0)
    a.label("sf_ly_ok")

    # Load live pinned LR35902 registers: r5 = A, r2 = F, r3 = rom_ptr + PC
    a.ldxb(5, 7, OFF_A)
    a.ldxb(2, 7, OFF_F); a.and64_i(2, 0xF0)
    a.ldxh(3, 7, OFF_PC); a.add64_r(3, 6)

    a.ldxb(0, 7, OFF_HALTED)
    a.jeq_i(0, 0, "cpu_loop_top")
    a.ldxb(0, 7, OFF_IE)
    a.jset_i(0, 1, "sf_wake_halt")
    a.lddw(0, HEAP_META); a.stdw(0, H_MAX_INSNS, 0)
    a.mov64_i(4, 0)
    a.ja("cpu_done")
    a.label("sf_wake_halt")
    a.stb(7, OFF_HALTED, 0)

    # =========================================================================
    # PLANCK-STYLE 16x UNROLLED O(1) `callx` FETCH-DISPATCH SUPERLOOP
    # =========================================================================
    a.label("cpu_loop_top")
    a.jslt_i(3, 0, "handle_special_tag")
    a.ldxb(0, 7, OFF_EI_DELAY)
    a.jeq_i(0, 1, "cpu_loop_ei")
    a.jeq_i(0, 2, "cpu_loop_ei")

    a.label("cpu_loop_x16")
    a.jslt_i(3, 0, "handle_special_tag")
    a.jlt_i(4, 160, "cpu_loop_1")
    for _ in range(16):
        a.jge_r(3, 8, "fetch_op_slow")
        a.sub64_i(4, 1)
        a.ldxb(0, 3, 0)
        a.add64_i(3, 1)
        a.lsh64_i(0, 3)
        a.ldxdw(0, 0, ro_op_tbl)
        a.callx(0)
    a.ja("cpu_loop_x16")

    a.label("cpu_loop_1")
    a.jslt_i(3, 0, "handle_special_tag")
    a.jeq_i(4, 0, "cpu_done")
    a.jge_r(3, 8, "fetch_op_slow")
    a.sub64_i(4, 1)
    a.ldxb(0, 3, 0)
    a.add64_i(3, 1)
    a.lsh64_i(0, 3)
    a.ldxdw(0, 0, ro_op_tbl)
    a.callx(0)
    a.ja("cpu_loop_1")

    # Cold single-step loop active ONLY while EI delay ticks (sets r8=0 to disable peephole fusion)
    a.label("cpu_loop_ei")
    a.jslt_i(3, 0, "handle_special_tag")
    a.ldxb(0, 7, OFF_EI_DELAY)
    a.jeq_i(0, 0, "cpu_loop_x16")
    a.jeq_i(0, 3, "cpu_loop_x16")
    a.jeq_i(4, 0, "cpu_done")
    a.sub64_i(0, 1)
    a.jne_i(0, 0, "ei_store_pend")
    a.stb(7, OFF_IME, 1)
    a.mov64_i(0, 3)
    a.label("ei_store_pend")
    a.stxb(7, OFF_EI_DELAY, 0)
    a.jge_r(3, 8, "fetch_op_slow")
    a.sub64_i(4, 1)
    a.ldxb(0, 3, 0)
    a.add64_i(3, 1)
    a.lsh64_i(0, 3)
    a.ldxdw(0, 0, ro_op_tbl)
    a.stxdw(10, STK_SAVED_R8, 8)
    a.mov64_i(8, 0)
    a.callx(0)
    a.ldxdw(8, 10, STK_SAVED_R8)
    a.ja("cpu_loop_ei")

    # Cold high-PC (>= 0x3FFF) fetch & tag router (sets r8=0 to disable peephole fusion)
    a.label("fetch_op_slow")
    a.jslt_i(3, 0, "handle_special_tag")
    a.sub64_i(4, 1)
    a.mov64_r(1, 3); a.sub64_r(1, 6)
    a.mov64_r(0, 1); a.add64_i(0, 1); a.and64_i(0, 0xFFFF)
    a.mov64_r(3, 6); a.add64_r(3, 0)
    a.call_rel("fn_read8")
    a.lsh64_i(0, 3)
    a.ldxdw(0, 0, ro_op_tbl)
    a.stxdw(10, STK_SAVED_R8, 8)
    a.mov64_i(8, 0)
    a.callx(0)
    a.ldxdw(8, 10, STK_SAVED_R8)
    a.ja("cpu_loop_top")

    a.label("handle_special_tag")
    a.mov64_r(1, 3)
    a.lddw(0, HEAP_META)
    a.ldxdw(3, 0, H_SAVED_HPC)
    a.jeq_i(1, TAG_DONE, "cpu_done")
    a.jeq_i(1, TAG_RECHECK, "cpu_loop_top")
    a.jeq_i(1, TAG_EI, "cpu_loop_ei")
    a.jeq_i(1, TAG_ILLEGAL, "err_illegal_op")
    # TAG_MBC1: recompute r9 = flat_rom_lim after MBC1 bank switch!
    a.ldxdw(0, 0, H_ROM_LEN)
    a.mov64_r(9, 0)
    a.jlt_i(0, 0x4000, "cpu_loop_top")
    a.mov64_i(9, 0x4000)
    a.jlt_i(0, 0x8000, "cpu_loop_top")
    a.ldxb(1, 7, OFF_ROM_BANK)
    a.jne_i(1, 1, "mbc1_chk_32k")
    a.mov64_i(9, 0x8000)
    a.ja("cpu_loop_top")
    a.label("mbc1_chk_32k")
    a.jne_i(0, 0x8000, "cpu_loop_top")
    a.and64_i(1, 1); a.jeq_i(1, 0, "cpu_loop_top")
    a.mov64_i(9, 0x8000)
    a.ja("cpu_loop_top")

    # =========================================================================
    # ALL 256 PRIMARY LR35902 OPCODE HANDLERS (dispatched in O(1) via callx!)
    # =========================================================================
    a.label("op_illegal")
    emit_set_tag(TAG_ILLEGAL)
    a.exit()

    # 0x00 NOP
    a.label("op_00")
    a.exit()

    # 0x08 LD (a16), SP
    a.label("op_08")
    emit_fetch16(1)
    a.stxdw(10, -16, 1)
    a.ldxh(0, 7, OFF_SP); a.and64_i(0, 0xFF)
    emit_write8_inline(1, 0)
    a.ldxdw(1, 10, -16); a.add64_i(1, 1); a.and64_i(1, 0xFFFF)
    a.ldxh(0, 7, OFF_SP); a.rsh64_i(0, 8)
    emit_write8_inline(1, 0, tail_exit=True)

    # 0x10 STOP
    a.label("op_10")
    a.ldxb(0, 7, OFF_KEY1)
    a.jset_i(0, 1, "stop_flip")
    a.ja("stop_fetch")
    a.label("stop_flip")
    a.xor64_i(0, 0x80); a.and64_i(0, 0x80)
    a.stxb(7, OFF_KEY1, 0)
    a.label("stop_fetch")
    emit_fetch8(0)
    a.exit()

    # 0x18 JR r8
    a.label("op_18")
    emit_fetch8(0)
    sext8(0)
    a.sub64_r(3, 6); a.add64_r(3, 0); a.and64_i(3, 0xFFFF); a.add64_r(3, 6)
    a.ldxb(0, 7, OFF_EI_DELAY)
    a.jeq_i(0, 3, "jr_vb")
    a.exit()
    a.label("jr_vb")
    a.call_rel("fn_vb_branch")
    a.exit()

    # 0x20, 0x28, 0x30, 0x38: JR cc, r8
    for cc_idx, op in enumerate((0x20, 0x28, 0x30, 0x38)):
        a.label(f"op_{op:02x}")
        emit_fetch8(0)
        lbl_no = f"jrcc_no_{op:02x}"
        emit_check_cc_false(cc_idx, lbl_no)
        sext8(0)
        a.sub64_r(3, 6); a.add64_r(3, 0); a.and64_i(3, 0xFFFF); a.add64_r(3, 6)
        a.ldxb(0, 7, OFF_EI_DELAY)
        a.jeq_i(0, 3, "jr_vb")
        a.label(lbl_no)
        a.exit()

    # 0x01, 0x11, 0x21, 0x31: LD rr, d16
    for rr_idx, op in enumerate((0x01, 0x11, 0x21, 0x31)):
        a.label(f"op_{op:02x}")
        emit_fetch16(0)
        a.stxh(7, REG16_OFF[rr_idx], 0)
        a.exit()

    # 0x09, 0x19, 0x29, 0x39: ADD HL, rr
    for rr_idx, op in enumerate((0x09, 0x19, 0x29, 0x39)):
        a.label(f"op_{op:02x}")
        a.ldxh(0, 7, OFF_HL)
        if rr_idx == 2:
            a.mov64_r(1, 0)
        else:
            a.ldxh(1, 7, REG16_OFF[rr_idx])
        a.mov64_r(8, 0); a.add64_r(8, 1)
        a.stxh(7, OFF_HL, 8)
        a.and64_i(2, 0x80)
        a.and64_i(0, 0xFFF); a.and64_i(1, 0xFFF); a.add64_r(0, 1)
        lbl_nh = f"addhl_nh_{op:02x}"
        lbl_nc = f"addhl_nc_{op:02x}"
        a.jle_i(0, 0xFFF, lbl_nh); a.or64_i(2, 0x20); a.label(lbl_nh)
        a.jle_i(8, 0xFFFF, lbl_nc); a.or64_i(2, 0x10); a.label(lbl_nc)
        a.exit()

    # 0x02 LD (BC), A | 0x12 LD (DE), A | 0x22 LD (HL+), A | 0x32 LD (HL-), A
    a.label("op_02"); a.ldxh(1, 7, OFF_BC); emit_write8_inline(1, 5, tail_exit=True)
    a.label("op_12"); a.ldxh(1, 7, OFF_DE); emit_write8_inline(1, 5, tail_exit=True)
    a.label("op_22")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(0, 1); a.add64_i(0, 1); a.stxh(7, OFF_HL, 0)
    emit_write8_inline(1, 5, tail_exit=True)
    a.label("op_32")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(0, 1); a.sub64_i(0, 1); a.stxh(7, OFF_HL, 0)
    emit_write8_inline(1, 5, tail_exit=True)

    # 0x0A LD A, (BC)
    a.label("op_0a"); a.ldxh(1, 7, OFF_BC); emit_read8_inline(1, 5, prefer_wram=True, tail_exit=True)

    # 0x1A LD A, (DE) — with cycle-exact multi-byte WRAM ADC/SBC peephole!
    a.label("op_1a")
    a.ldxh(1, 7, OFF_DE)
    a.mov64_r(0, 1); a.sub64_i(0, 0xC000)
    a.jge_i(0, 0x2000, "op1a_not_wram")
    a.add64_r(0, 7); a.ldxb(5, 0, OFF_WRAM)
    # Check for 1A (8E|9E) (12 1C 2C | 02 1C 2C 0C) in Bank 0 ROM when steps_left >= 5
    a.jlt_i(4, 5, "op1a_ret")
    a.mov64_r(0, 3); a.add64_i(0, 5); a.jgt_r(0, 8, "op1a_ret")
    a.ldxw(0, 3, 0)
    a.jeq_i(0, 0x2C1C128E, "op1a_adc_de")
    a.jeq_i(0, 0x2C1C129E, "op1a_sbc_de")
    a.jeq_i(0, 0x2C1C028E, "op1a_adc_bc_chk")
    a.jeq_i(0, 0x2C1C029E, "op1a_sbc_bc_chk")
    a.jeq_i(0, 0x2313028E, "op1a_fe_add_chk")
    a.jeq_i(0, 0x2313029E, "op1a_fe_sub_chk")
    a.jeq_i(0, 0x1323128E, "op1a_sha_add")
    a.jeq_i(0, 0x132312AE, "op1a_sha_xor")
    a.jeq_i(0, 0x231C029E, "op1a_ml_sub_lo")
    a.jeq_i(0, 0x1C0200DE, "op1a_ml_sub_mid")
    a.and64_i(0, 0xFFFF)
    a.jeq_i(0, 0x2A47, "op1a_cmov_step")
    a.label("op1a_ret")
    a.exit()

    a.label("op1a_not_wram")
    a.jge_r(1, 9, "op1a_slow")
    a.add64_r(1, 6); a.ldxb(5, 1, 0); a.exit()
    a.label("op1a_slow")
    a.call_rel("fn_read8"); a.mov64_r(5, 0); a.exit()

    # Fused 1A 8E 12 1C 2C: ADC A,(HL); LD (DE),A; INC E; INC L (r1 = DE in 0xC000..0xDFFF)
    a.label("op1a_adc_de")
    a.ldxh(8, 7, OFF_HL); a.sub64_i(8, 0xC000); a.jge_i(8, 0x2000, "op1a_ret")
    a.add64_r(8, 7); a.ldxb(8, 8, OFF_WRAM)
    a.rsh64_i(2, 4); a.and64_i(2, 1)
    a.add64_r(5, 8); a.add64_r(5, 2)               # r5 = sum (0..511)
    a.mov64_r(2, 5); a.rsh64_i(2, 4); a.and64_i(2, 0x10)
    a.and64_i(5, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.mov64_r(0, 1); a.sub64_i(0, 0xC000); a.add64_r(0, 7); a.stxb(0, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxb(7, OFF_E, 1)
    a.ldxb(0, 7, OFF_L); a.add64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_L, 0)
    a.ldxb(0, 0, ro_inc_flags); a.or64_r(2, 0)
    a.add64_i(3, 4); a.sub64_i(4, 4); a.exit()

    # Fused 1A 9E 12 1C 2C: SBC A,(HL); LD (DE),A; INC E; INC L
    a.label("op1a_sbc_de")
    a.ldxh(8, 7, OFF_HL); a.sub64_i(8, 0xC000); a.jge_i(8, 0x2000, "op1a_ret")
    a.add64_r(8, 7); a.ldxb(8, 8, OFF_WRAM)
    a.rsh64_i(2, 4); a.and64_i(2, 1)
    a.sub64_r(5, 8); a.sub64_r(5, 2)               # r5 = diff (-256..255)
    a.mov64_r(2, 5); a.rsh64_i(2, 63); a.lsh64_i(2, 4)
    a.and64_i(5, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.mov64_r(0, 1); a.sub64_i(0, 0xC000); a.add64_r(0, 7); a.stxb(0, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxb(7, OFF_E, 1)
    a.ldxb(0, 7, OFF_L); a.add64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_L, 0)
    a.ldxb(0, 0, ro_inc_flags); a.or64_r(2, 0)
    a.add64_i(3, 4); a.sub64_i(4, 4); a.exit()

    # Fused 1A 8E 02 1C 2C 0C: ADC A,(HL); LD (BC),A; INC E; INC L; INC C
    a.label("op1a_adc_bc_chk")
    a.ldxb(0, 3, 4); a.jne_i(0, 0x0C, "op1a_ret")
    a.ldxh(8, 7, OFF_HL); a.sub64_i(8, 0xC000); a.jge_i(8, 0x2000, "op1a_ret")
    a.ldxh(9, 7, OFF_BC); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "op1a_ret")
    a.add64_r(8, 7); a.ldxb(8, 8, OFF_WRAM)
    a.rsh64_i(2, 4); a.and64_i(2, 1)
    a.add64_r(5, 8); a.add64_r(5, 2)
    a.mov64_r(2, 5); a.rsh64_i(2, 4); a.and64_i(2, 0x10)
    a.and64_i(5, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxb(7, OFF_E, 1)
    a.ldxb(0, 7, OFF_L); a.add64_i(0, 1); a.stxb(7, OFF_L, 0)
    a.ldxb(0, 7, OFF_C); a.add64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_C, 0)
    a.ldxb(0, 0, ro_inc_flags); a.or64_r(2, 0)
    a.add64_i(3, 5); a.sub64_i(4, 5); a.exit()

    # Fused 1A 9E 02 1C 2C 0C: SBC A,(HL); LD (BC),A; INC E; INC L; INC C
    a.label("op1a_sbc_bc_chk")
    a.ldxb(0, 3, 4); a.jne_i(0, 0x0C, "op1a_ret")
    a.ldxh(8, 7, OFF_HL); a.sub64_i(8, 0xC000); a.jge_i(8, 0x2000, "op1a_ret")
    a.ldxh(9, 7, OFF_BC); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "op1a_ret")
    a.add64_r(8, 7); a.ldxb(8, 8, OFF_WRAM)
    a.rsh64_i(2, 4); a.and64_i(2, 1)
    a.sub64_r(5, 8); a.sub64_r(5, 2)
    a.mov64_r(2, 5); a.rsh64_i(2, 63); a.lsh64_i(2, 4)
    a.and64_i(5, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxb(7, OFF_E, 1)
    a.ldxb(0, 7, OFF_L); a.add64_i(0, 1); a.stxb(7, OFF_L, 0)
    a.ldxb(0, 7, OFF_C); a.add64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_C, 0)
    a.ldxb(0, 0, ro_inc_flags); a.or64_r(2, 0)
    a.add64_i(3, 5); a.sub64_i(4, 5); a.exit()

    # Fused 1A 8E 02 13 23 03: ADC A,(HL); LD (BC),A; INC DE; INC HL; INC BC (fe_add)
    a.label("op1a_fe_add_chk")
    a.ldxb(0, 3, 4); a.jne_i(0, 0x03, "op1a_ret")
    a.ldxh(8, 7, OFF_HL); a.mov64_r(0, 8); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op1a_ret")
    a.ldxh(9, 7, OFF_BC); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "op1a_ret")
    a.add64_r(0, 7); a.ldxb(0, 0, OFF_WRAM)
    a.add64_i(1, 1); a.stxh(7, OFF_DE, 1)
    a.add64_i(8, 1); a.stxh(7, OFF_HL, 8)
    a.mov64_r(1, 0)
    emit_alu_op_r1(1)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.ldxh(0, 7, OFF_BC); a.add64_i(0, 1); a.stxh(7, OFF_BC, 0)
    a.add64_i(3, 5); a.sub64_i(4, 5); a.exit()

    # Fused 1A 9E 02 13 23 03: SBC A,(HL); LD (BC),A; INC DE; INC HL; INC BC (fe_sub)
    a.label("op1a_fe_sub_chk")
    a.ldxb(0, 3, 4); a.jne_i(0, 0x03, "op1a_ret")
    a.ldxh(8, 7, OFF_HL); a.mov64_r(0, 8); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op1a_ret")
    a.ldxh(9, 7, OFF_BC); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "op1a_ret")
    a.add64_r(0, 7); a.ldxb(0, 0, OFF_WRAM)
    a.add64_i(1, 1); a.stxh(7, OFF_DE, 1)
    a.add64_i(8, 1); a.stxh(7, OFF_HL, 8)
    a.mov64_r(1, 0)
    emit_alu_op_r1(3)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.ldxh(0, 7, OFF_BC); a.add64_i(0, 1); a.stxh(7, OFF_BC, 0)
    a.add64_i(3, 5); a.sub64_i(4, 5); a.exit()

    # Fused 1A 8E 12 23 13: ADC A,(HL); LD (DE),A; INC HL; INC DE (sha_add8, HL in ROM or WRAM)
    a.label("op1a_sha_add")
    a.ldxh(8, 7, OFF_HL)
    a.jlt_r(8, 9, "op1a_shaa_rom")
    a.mov64_r(0, 8); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op1a_ret")
    a.add64_r(0, 7); a.ldxb(0, 0, OFF_WRAM); a.ja("op1a_shaa_go")
    a.label("op1a_shaa_rom")
    a.mov64_r(0, 8); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.label("op1a_shaa_go")
    a.mov64_r(9, 1)
    a.add64_i(1, 1); a.stxh(7, OFF_DE, 1)
    a.add64_i(8, 1); a.stxh(7, OFF_HL, 8)
    a.mov64_r(1, 0)
    emit_alu_op_r1(1)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.sub64_i(9, 0xC000); a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.add64_i(3, 4); a.sub64_i(4, 4); a.exit()

    # Fused 1A AE 12 23 13: XOR (HL); LD (DE),A; INC HL; INC DE (sha_xor8)
    a.label("op1a_sha_xor")
    a.ldxh(8, 7, OFF_HL)
    a.jlt_r(8, 9, "op1a_shax_rom")
    a.mov64_r(0, 8); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op1a_ret")
    a.add64_r(0, 7); a.ldxb(0, 0, OFF_WRAM); a.ja("op1a_shax_go")
    a.label("op1a_shax_rom")
    a.mov64_r(0, 8); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.label("op1a_shax_go")
    a.xor64_r(5, 0); a.ldxb(2, 5, ro_logic_z)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.mov64_r(0, 1); a.sub64_i(0, 0xC000); a.add64_r(0, 7); a.stxb(0, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxh(7, OFF_DE, 1)
    a.add64_i(8, 1); a.stxh(7, OFF_HL, 8)
    a.add64_i(3, 4); a.sub64_i(4, 4); a.exit()

    # Fused 1A 9E 02 1C 23 0C: SBC A,(HL); LD (BC),A; INC E; INC HL; INC C (ed_ml_sub_lo)
    a.label("op1a_ml_sub_lo")
    a.ldxb(0, 3, 4); a.jne_i(0, 0x0C, "op1a_ret")
    a.ldxh(8, 7, OFF_HL)
    a.jlt_r(8, 9, "op1a_mllo_rom")
    a.mov64_r(0, 8); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op1a_ret")
    a.add64_r(0, 7); a.ldxb(0, 0, OFF_WRAM); a.ja("op1a_mllo_go")
    a.label("op1a_mllo_rom")
    a.mov64_r(0, 8); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.label("op1a_mllo_go")
    a.ldxh(9, 7, OFF_BC); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "op1a_ret")
    a.rsh64_i(2, 4); a.and64_i(2, 1)
    a.sub64_r(5, 0); a.sub64_r(5, 2)
    a.mov64_r(2, 5); a.rsh64_i(2, 63); a.lsh64_i(2, 4)
    a.and64_i(5, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxb(7, OFF_E, 1)
    a.add64_i(8, 1); a.stxh(7, OFF_HL, 8)
    a.ldxb(0, 7, OFF_C); a.add64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_C, 0)
    a.ldxb(0, 0, ro_inc_flags); a.or64_r(2, 0)
    a.add64_i(3, 5); a.sub64_i(4, 5); a.exit()

    # Fused 1A DE 00 02 1C 0C 25: SBC A,0; LD (BC),A; INC E; INC C; DEC H (ed_ml_sub_mid)
    a.label("op1a_ml_sub_mid")
    a.jlt_i(4, 5, "op1a_ret")
    a.mov64_r(0, 3); a.add64_i(0, 6); a.jgt_r(0, 8, "op1a_ret")
    a.ldxh(0, 3, 4); a.jne_i(0, 0x250C, "op1a_ret")
    a.ldxh(9, 7, OFF_BC); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "op1a_ret")
    a.rsh64_i(2, 4); a.and64_i(2, 1)
    a.sub64_r(5, 2)
    a.mov64_r(2, 5); a.rsh64_i(2, 63); a.lsh64_i(2, 4)
    a.and64_i(5, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxb(7, OFF_E, 1)
    a.ldxb(0, 7, OFF_C); a.add64_i(0, 1); a.stxb(7, OFF_C, 0)
    a.ldxb(0, 7, OFF_H); a.sub64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_H, 0)
    a.ldxb(0, 0, ro_dec_flags); a.or64_r(2, 0)
    a.add64_i(3, 6); a.sub64_i(4, 5); a.exit()

    # Fused 1A 47 2A A8 A1 A8 12 (1C|13): constant-time cmov byte step (zero data-dependent branches)
    a.label("op1a_cmov_step")
    a.jlt_i(4, 7, "op1a_ret")
    a.mov64_r(0, 3); a.add64_i(0, 7); a.jgt_r(0, 8, "op1a_ret")
    a.ldxh(0, 3, 2); a.jne_i(0, 0xA1A8, "op1a_ret")
    a.ldxw(0, 3, 3)
    a.jeq_i(0, 0x1C12A8A1, "op1a_cmov_ok")
    a.jne_i(0, 0x1312A8A1, "op1a_ret")
    a.label("op1a_cmov_ok")
    a.ldxh(8, 7, OFF_HL)
    a.jlt_r(8, 9, "op1a_cmov_rom")
    a.mov64_r(0, 8); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op1a_ret")
    a.add64_r(0, 7); a.ldxb(0, 0, OFF_WRAM); a.ja("op1a_cmov_go")
    a.label("op1a_cmov_rom")
    a.mov64_r(0, 8); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.label("op1a_cmov_go")
    a.stxb(7, OFF_B, 5)
    a.add64_i(8, 1); a.stxh(7, OFF_HL, 8)
    a.ldxb(9, 7, OFF_C)
    a.xor64_r(0, 5); a.and64_r(0, 9); a.xor64_r(5, 0)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.mov64_r(0, 1); a.sub64_i(0, 0xC000); a.add64_r(0, 7); a.stxb(0, OFF_WRAM, 5)
    a.ldxb(0, 3, 6); a.jeq_i(0, 0x13, "op1a_cmov_incde")
    a.add64_i(1, 1); a.and64_i(1, 0xFF); a.stxb(7, OFF_E, 1)
    a.ldxb(2, 1, ro_inc_flags)
    a.add64_i(3, 7); a.sub64_i(4, 7); a.exit()
    a.label("op1a_cmov_incde")
    a.add64_i(1, 1); a.stxh(7, OFF_DE, 1)
    a.ldxb(2, 5, ro_logic_z)
    a.add64_i(3, 7); a.sub64_i(4, 7); a.exit()

    # 0x2A LD A, (HL+) | 0x3A LD A, (HL-)
    a.label("op_2a")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(0, 1); a.add64_i(0, 1); a.stxh(7, OFF_HL, 0)
    a.jlt_r(1, 9, "op2a_rom")
    a.mov64_r(0, 1); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op2a_slow")
    a.add64_r(0, 7); a.ldxb(5, 0, OFF_WRAM); a.ja("op2a_peep")
    a.label("op2a_rom")
    a.add64_r(1, 6); a.ldxb(5, 1, 0)
    a.label("op2a_peep")
    a.jlt_i(4, 2, "op2a_ret")
    a.mov64_r(0, 3); a.add64_i(0, 2); a.jgt_r(0, 8, "op2a_ret")
    a.ldxh(0, 3, 0); a.jne_i(0, 0x1312, "op2a_ret")
    a.ldxh(1, 7, OFF_DE); a.mov64_r(0, 1); a.sub64_i(0, 0xC000); a.jge_i(0, 0x2000, "op2a_ret")
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(0, 7); a.stxb(0, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxh(7, OFF_DE, 1)
    a.add64_i(3, 2); a.sub64_i(4, 2)
    a.label("op2a_ret")
    a.exit()
    a.label("op2a_slow")
    a.call_rel("fn_read8"); a.mov64_r(5, 0); a.exit()
    a.label("op_3a")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(0, 1); a.sub64_i(0, 1); a.stxh(7, OFF_HL, 0)
    emit_read8_inline(1, 5, tail_exit=True)

    # 0x03, 0x13, 0x23, 0x33: INC rr | 0x0B, 0x1B, 0x2B, 0x3B: DEC rr
    for rr_idx, op in enumerate((0x03, 0x13, 0x23, 0x33)):
        a.label(f"op_{op:02x}")
        a.ldxh(0, 7, REG16_OFF[rr_idx]); a.add64_i(0, 1); a.stxh(7, REG16_OFF[rr_idx], 0); a.exit()
    for rr_idx, op in enumerate((0x0B, 0x1B, 0x2B, 0x3B)):
        a.label(f"op_{op:02x}")
        a.ldxh(0, 7, REG16_OFF[rr_idx]); a.sub64_i(0, 1); a.stxh(7, REG16_OFF[rr_idx], 0); a.exit()

    # INC r (0x04..0x3C) & DEC r (0x05..0x3D) & LD r, d8 (0x06..0x3E)
    for ridx in range(8):
        op_inc = 0x04 + (ridx << 3)
        op_dec = 0x05 + (ridx << 3)
        op_ldi = 0x06 + (ridx << 3)
        moff = REG8_MEM_OFF[ridx]

        # INC r
        a.label(f"op_{op_inc:02x}")
        if ridx == 7:
            a.add64_i(5, 1); a.and64_i(5, 0xFF)
            a.and64_i(2, 0x10); a.ldxb(0, 5, ro_inc_flags); a.or64_r(2, 0)
            a.exit()
        elif ridx == 6:
            a.ldxh(1, 7, OFF_HL); emit_read8_inline(1, 0, prefer_wram=True)
            a.add64_i(0, 1); a.and64_i(0, 0xFF)
            a.stxdw(10, -16, 0)
            a.ldxh(1, 7, OFF_HL); emit_write8_inline(1, 0)
            a.ldxdw(0, 10, -16)
            a.and64_i(2, 0x10); a.ldxb(0, 0, ro_inc_flags); a.or64_r(2, 0)
            a.exit()
        else:
            a.ldxb(0, 7, moff); a.add64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, moff, 0)
            a.and64_i(2, 0x10); a.ldxb(0, 0, ro_inc_flags); a.or64_r(2, 0)
            a.exit()

        # DEC r
        a.label(f"op_{op_dec:02x}")
        if ridx == 7:
            a.sub64_i(5, 1); a.and64_i(5, 0xFF)
            a.and64_i(2, 0x10); a.ldxb(0, 5, ro_dec_flags); a.or64_r(2, 0)
            a.exit()
        elif ridx == 6:
            a.ldxh(1, 7, OFF_HL); emit_read8_inline(1, 0, prefer_wram=True)
            a.sub64_i(0, 1); a.and64_i(0, 0xFF)
            a.stxdw(10, -16, 0)
            a.ldxh(1, 7, OFF_HL); emit_write8_inline(1, 0)
            a.ldxdw(0, 10, -16)
            a.and64_i(2, 0x10); a.ldxb(0, 0, ro_dec_flags); a.or64_r(2, 0)
            a.exit()
        else:
            a.ldxb(0, 7, moff); a.sub64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, moff, 0)
            a.and64_i(2, 0x10); a.ldxb(0, 0, ro_dec_flags); a.or64_r(2, 0)
            a.exit()

        # LD r, d8
        a.label(f"op_{op_ldi:02x}")
        if ridx == 7:
            emit_fetch8(0); a.mov64_r(5, 0); a.exit()
        elif ridx == 6:
            emit_fetch8(0); a.ldxh(1, 7, OFF_HL); emit_write8_inline(1, 0, tail_exit=True)
        else:
            emit_fetch8(0); a.stxb(7, moff, 0); a.exit()

    # 0x07 RLCA | 0x0F RRCA | 0x17 RLA | 0x1F RRA | 0x27 DAA | 0x2F CPL | 0x37 SCF | 0x3F CCF
    a.label("op_07")
    a.mov64_r(0, 5); a.rsh64_i(0, 7)
    a.lsh64_i(5, 1); a.or64_r(5, 0); a.and64_i(5, 0xFF)
    a.mov64_r(2, 0); a.lsh64_i(2, 4); a.exit()

    a.label("op_0f")
    a.mov64_r(0, 5); a.and64_i(0, 1)
    a.rsh64_i(5, 1); a.mov64_r(1, 0); a.lsh64_i(1, 7); a.or64_r(5, 1)
    a.mov64_r(2, 0); a.lsh64_i(2, 4)
    # Check WRAM scrub loop: 0F C6 1D 22 0D 20 F9 (RRCA; ADD A,0x1D; LD (HL+),A; DEC C; JR NZ,-7)
    a.jlt_i(4, 4, "op0f_ret")
    a.mov64_r(0, 3); a.add64_i(0, 6); a.jgt_r(0, 8, "op0f_ret")
    a.ldxw(0, 3, 0); a.jne_i(0, 0x0D221DC6, "op0f_ret")
    a.ldxh(0, 3, 4); a.jne_i(0, 0xF920, "op0f_ret")
    a.ldxb(0, 7, OFF_EI_DELAY); a.jne_i(0, 0, "op0f_ret")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(9, 1); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "op0f_ret")
    a.add64_i(5, 0x1D)
    a.mov64_r(2, 5); a.rsh64_i(2, 4); a.and64_i(2, 0x10)
    a.and64_i(5, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.add64_r(9, 7); a.stxb(9, OFF_WRAM, 5)
    a.add64_i(1, 1); a.stxh(7, OFF_HL, 1)
    a.ldxb(0, 7, OFF_C); a.sub64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_C, 0)
    a.ldxb(1, 0, ro_dec_flags); a.or64_r(2, 1)
    a.sub64_i(4, 4)
    a.jeq_i(0, 0, "op0f_done_lp")
    a.sub64_i(3, 1); a.exit()
    a.label("op0f_done_lp")
    a.add64_i(3, 6)
    a.label("op0f_ret")
    a.exit()

    a.label("op_17")
    a.mov64_r(1, 2); a.rsh64_i(1, 4); a.and64_i(1, 1)
    a.mov64_r(0, 5); a.rsh64_i(0, 7)
    a.lsh64_i(5, 1); a.or64_r(5, 1); a.and64_i(5, 0xFF)
    a.mov64_r(2, 0); a.lsh64_i(2, 4); a.exit()

    a.label("op_1f")
    a.mov64_r(1, 2); a.rsh64_i(1, 4); a.and64_i(1, 1); a.lsh64_i(1, 7)
    a.mov64_r(0, 5); a.and64_i(0, 1)
    a.rsh64_i(5, 1); a.or64_r(5, 1)
    a.mov64_r(2, 0); a.lsh64_i(2, 4); a.exit()

    a.label("op_27")  # DAA
    a.jset_i(2, 0x40, "daa_sub")
    a.jset_i(2, 0x10, "daa_add60")
    a.jle_i(5, 0x99, "daa_chk_lo")
    a.label("daa_add60")
    a.add64_i(5, 0x60); a.and64_i(5, 0xFF); a.or64_i(2, 0x10)
    a.label("daa_chk_lo")
    a.jset_i(2, 0x20, "daa_add06")
    a.mov64_r(0, 5); a.and64_i(0, 0x0F); a.jle_i(0, 9, "daa_fin")
    a.label("daa_add06")
    a.add64_i(5, 0x06); a.and64_i(5, 0xFF)
    a.ja("daa_fin")
    a.label("daa_sub")
    a.jset_i(2, 0x10, "daa_sub60")
    a.ja("daa_sub_chk_h")
    a.label("daa_sub60")
    a.sub64_i(5, 0x60); a.and64_i(5, 0xFF)
    a.label("daa_sub_chk_h")
    a.jset_i(2, 0x20, "daa_sub06")
    a.ja("daa_fin")
    a.label("daa_sub06")
    a.sub64_i(5, 0x06); a.and64_i(5, 0xFF)
    a.label("daa_fin")
    a.and64_i(2, 0x50)
    a.ldxb(0, 5, ro_logic_z); a.or64_r(2, 0)
    a.exit()

    a.label("op_2f"); a.xor64_i(5, 0xFF); a.and64_i(2, 0x90); a.or64_i(2, 0x60); a.exit()
    a.label("op_37"); a.and64_i(2, 0x80); a.or64_i(2, 0x10); a.exit()
    a.label("op_3f"); a.and64_i(2, 0x90); a.xor64_i(2, 0x10); a.exit()

    # 0x40..0x7F: LD r, r' and 0x76 HALT (with 0x7B LD A, E 16-bit ROM add/sub peephole!)
    for op in range(0x40, 0x80):
        a.label(f"op_{op:02x}")
        if op == 0x76:  # HALT
            a.ldxb(0, 7, OFF_EI_DELAY)
            a.jeq_i(0, 0, "halt_ei_ok")
            a.jeq_i(0, 3, "halt_ei_ok")
            a.stb(7, OFF_IME, 1)
            a.stb(7, OFF_EI_DELAY, 3)
            a.label("halt_ei_ok")
            a.ldxb(0, 7, OFF_IE)
            a.jset_i(0, 1, "halt_vblank_chk")
            a.label("halt_perm")
            a.stb(7, OFF_HALTED, 1)
            emit_set_tag(TAG_DONE)
            a.exit()

            a.label("halt_vblank_chk")
            a.lddw(8, HEAP_META)
            a.ldxdw(0, 8, H_IN_VBLANK_ISR)
            a.jne_i(0, 0, "halt_perm")
            a.stb(7, OFF_LY, 144)
            a.ldxb(0, 7, OFF_IF); a.or64_i(0, 1); a.and64_i(0, 0x1F); a.stxb(7, OFF_IF, 0)
            a.stdw(8, H_HALT_FF, 1)
            a.stdw(8, H_VBLANK_DONE, 1)
            a.ldxb(1, 7, OFF_IME)
            a.jeq_i(1, 0, "halt_ime_off")
            a.stb(7, OFF_IME, 0)
            a.stb(7, OFF_EI_DELAY, 0)
            a.and64_i(0, 0x1E); a.stxb(7, OFF_IF, 0)
            a.stb(7, OFF_HALTED, 0)
            a.stdw(8, H_IN_VBLANK_ISR, 1)
            a.mov64_r(1, 3); a.sub64_r(1, 6)
            a.call_rel("fn_push16")
            a.mov64_r(3, 6); a.add64_i(3, 0x0040)
            a.exit()
            a.label("halt_ime_off")
            a.stb(7, OFF_HALTED, 0)
            emit_set_tag(TAG_DONE)
            a.exit()
            continue

        if op == 0x7B:  # LD A, E — check 16-bit ROM table accumulate/subtract!
            a.ldxb(5, 7, OFF_E)
            a.jlt_i(4, 9, "op7b_ret")
            a.mov64_r(0, 3); a.add64_i(0, 10); a.jgt_r(0, 8, "op7b_ret")
            a.ldxw(0, 3, 0)
            a.jeq_i(0, 0x24245F86, "op7b_add16")
            a.jeq_i(0, 0x3C265F96, "op7b_sub16")
            a.label("op7b_ret")
            a.exit()

            # 7B 86 5F 24 24 7A 8E 57 30 01 0C (K=8 or 9 extra insns, N=10 extra bytes)
            a.label("op7b_add16")
            a.ldxw(0, 3, 4); a.jne_i(0, 0x30578E7A, "op7b_ret")
            a.ldxh(0, 3, 8); a.jne_i(0, 0x0C01, "op7b_ret")
            a.ldxb(0, 7, OFF_EI_DELAY); a.jne_i(0, 0, "op7b_ret")
            a.ldxh(1, 7, OFF_HL)
            a.mov64_r(8, 1); a.add64_i(8, 0x200)
            a.jge_r(8, 9, "op7b_ret")              # guarantees HL & HL+0x200 < flat_rom_lim (<=0x8000)
            a.stxh(7, OFF_HL, 8)
            a.add64_r(1, 6); a.ldxb(0, 1, 0)       # r0 = rom[HL] (lo)
            a.ldxb(1, 1, 0x200)                    # r1 = rom[HL + 0x200] (hi)
            a.add64_r(0, 5)                        # sum_lo = E + lo
            a.stxb(7, OFF_E, 0)
            a.rsh64_i(0, 8)                        # cy0 = 0 or 1
            a.ldxb(5, 7, OFF_D)
            a.add64_r(0, 5); a.add64_r(0, 1)       # sum_hi = D + hi + cy0 (0..511)
            a.ldxb(2, 0, ro_add_zc)
            a.xor64_r(5, 1); a.xor64_r(5, 0); a.and64_i(5, 0x10); a.lsh64_i(5, 1); a.or64_r(2, 5)
            a.mov64_r(5, 0); a.and64_i(5, 0xFF)
            a.stxb(7, OFF_D, 5)
            a.add64_i(3, 10)
            a.jset_i(2, 0x10, "op7b_add_cy")
            a.sub64_i(4, 8); a.exit()
            a.label("op7b_add_cy")
            a.ldxb(0, 7, OFF_C); a.add64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_C, 0)
            a.ldxb(2, 0, ro_inc_flags); a.or64_i(2, 0x10)
            a.sub64_i(4, 9); a.exit()

            # 7B 96 5F 26 3C 7A 9E 57 30 01 0D (K=7 or 8 extra insns, N=10 extra bytes)
            a.label("op7b_sub16")
            a.ldxw(0, 3, 4); a.jne_i(0, 0x30579E7A, "op7b_ret")
            a.ldxh(0, 3, 8); a.jne_i(0, 0x0D01, "op7b_ret")
            a.ldxb(0, 7, OFF_EI_DELAY); a.jne_i(0, 0, "op7b_ret")
            a.ldxh(1, 7, OFF_HL)
            a.jge_r(1, 9, "op7b_ret")
            a.jlt_i(9, 0x3D00, "op7b_ret")         # guarantees 0x3C00|L < flat_rom_lim
            a.mov64_r(8, 1); a.and64_i(8, 0xFF); a.or64_i(8, 0x3C00)
            a.stxh(7, OFF_HL, 8)
            a.add64_r(1, 6); a.ldxb(0, 1, 0)       # r0 = rom[HL] (lo)
            a.add64_r(8, 6); a.ldxb(1, 8, 0)       # r1 = rom[0x3C00|L] (hi)
            a.sub64_r(5, 0)                        # diff_lo = E - lo (-255..255)
            a.stxb(7, OFF_E, 5)
            a.rsh64_i(5, 63); a.mov64_r(8, 5)      # borrow0 = sign bit (0 or 1)
            a.ldxb(5, 7, OFF_D)
            a.mov64_r(0, 5); a.sub64_r(0, 1); a.sub64_r(0, 8)
            a.mov64_r(8, 0); a.rsh64_i(8, 63); a.lsh64_i(8, 8)
            a.and64_i(0, 0xFF); a.or64_r(8, 0)
            a.ldxb(2, 8, ro_sub_zc)
            a.xor64_r(5, 1); a.xor64_r(5, 0); a.and64_i(5, 0x10); a.lsh64_i(5, 1); a.or64_r(2, 5)
            a.mov64_r(5, 0)
            a.stxb(7, OFF_D, 5)
            a.add64_i(3, 10)
            a.jset_i(2, 0x10, "op7b_sub_cy")
            a.sub64_i(4, 7); a.exit()
            a.label("op7b_sub_cy")
            a.ldxb(0, 7, OFF_C); a.sub64_i(0, 1); a.and64_i(0, 0xFF); a.stxb(7, OFF_C, 0)
            a.ldxb(2, 0, ro_dec_flags); a.or64_i(2, 0x10)
            a.sub64_i(4, 8); a.exit()
            continue

        dst_i = (op >> 3) & 7
        src_i = op & 7
        if dst_i == src_i:
            a.exit()
        elif src_i == 6:
            a.ldxh(1, 7, OFF_HL)
            if dst_i == 7:
                emit_read8_inline(1, 5, tail_exit=True)
            else:
                emit_read8_inline(1, 0)
                a.stxb(7, REG8_MEM_OFF[dst_i], 0)
                a.exit()
        elif dst_i == 6:
            a.ldxh(1, 7, OFF_HL)
            if src_i == 7:
                emit_write8_inline(1, 5, tail_exit=True)
            else:
                a.ldxb(0, 7, REG8_MEM_OFF[src_i])
                emit_write8_inline(1, 0, tail_exit=True)
        elif src_i == 7:
            a.stxb(7, REG8_MEM_OFF[dst_i], 5); a.exit()
        elif dst_i == 7:
            a.ldxb(5, 7, REG8_MEM_OFF[src_i]); a.exit()
        else:
            a.ldxb(0, 7, REG8_MEM_OFF[src_i])
            a.stxb(7, REG8_MEM_OFF[dst_i], 0)
            a.exit()

    # 0x80..0xBF: ALU A, r
    for op in range(0x80, 0xC0):
        a.label(f"op_{op:02x}")
        alu_op = (op >> 3) & 7
        src_i = op & 7
        if src_i == 7:
            if alu_op == 4:
                a.ldxb(2, 5, ro_and_z); a.exit()
            elif alu_op == 5:
                a.mov64_i(5, 0); a.mov64_i(2, 0x80); a.exit()
            elif alu_op == 6:
                a.ldxb(2, 5, ro_logic_z); a.exit()
            elif alu_op == 7:
                a.mov64_i(2, 0xC0); a.exit()
            elif alu_op == 2:
                a.mov64_i(5, 0); a.mov64_i(2, 0xC0); a.exit()
            else:
                a.mov64_r(1, 5)
                emit_alu_op_r1(alu_op)
                a.exit()
        elif src_i == 6:
            a.ldxh(1, 7, OFF_HL)
            emit_read8_inline(1, 1)
            emit_alu_op_r1(alu_op)
            a.exit()
        else:
            a.ldxb(1, 7, REG8_MEM_OFF[src_i])
            emit_alu_op_r1(alu_op)
            a.exit()

    # 0xC6, 0xCE, 0xD6, 0xDE, 0xE6, 0xEE, 0xF6, 0xFE: ALU A, d8
    for alu_op in range(8):
        op = 0xC6 + (alu_op << 3)
        a.label(f"op_{op:02x}")
        emit_fetch8(1)
        emit_alu_op_r1(alu_op)
        a.exit()

    # 0xC0, 0xC8, 0xD0, 0xD8: RET cc
    for cc_idx, op in enumerate((0xC0, 0xC8, 0xD0, 0xD8)):
        a.label(f"op_{op:02x}")
        lbl_no = f"retcc_no_{op:02x}"
        emit_check_cc_false(cc_idx, lbl_no)
        emit_pop16_inline_r0()
        a.mov64_r(3, 6); a.add64_r(3, 0)
        a.label(lbl_no)
        a.exit()

    # 0xC1, 0xD1, 0xE1: POP BC/DE/HL | 0xF1: POP AF
    for rr_idx, op in enumerate((0xC1, 0xD1, 0xE1)):
        a.label(f"op_{op:02x}")
        emit_pop16_inline_r0()
        a.stxh(7, REG16_OFF[rr_idx], 0)
        a.exit()

    a.label("op_f1")
    emit_pop16_inline_r0()
    a.mov64_r(2, 0); a.and64_i(2, 0xF0)
    a.mov64_r(5, 0); a.rsh64_i(5, 8); a.and64_i(5, 0xFF)
    a.exit()

    # 0xC5, 0xD5, 0xE5: PUSH BC/DE/HL | 0xF5: PUSH AF
    for rr_idx, op in enumerate((0xC5, 0xD5, 0xE5)):
        a.label(f"op_{op:02x}")
        a.ldxh(1, 7, REG16_OFF[rr_idx])
        emit_push16_inline_r1(tail_exit=True)

    a.label("op_f5")
    a.mov64_r(1, 5); a.lsh64_i(1, 8); a.or64_r(1, 2)
    emit_push16_inline_r1(tail_exit=True)

    # 0xC9 RET | 0xD9 RETI | 0xE9 JP (HL) | 0xF9 LD SP, HL
    a.label("op_c9")
    emit_pop16_inline_r0()
    a.mov64_r(3, 6); a.add64_r(3, 0)
    a.exit()

    a.label("op_d9")
    emit_pop16_inline_r0()
    a.mov64_r(3, 6); a.add64_r(3, 0)
    a.stb(7, OFF_IME, 1)
    a.stb(7, OFF_EI_DELAY, 3)
    a.lddw(1, HEAP_META); a.ldxdw(0, 1, H_IN_VBLANK_ISR)
    a.jeq_i(0, 0, "reti_cont")
    emit_set_tag(TAG_DONE)
    a.label("reti_cont")
    a.exit()

    a.label("op_e9")
    a.ldxh(0, 7, OFF_HL)
    a.mov64_r(3, 6); a.add64_r(3, 0)
    a.exit()

    a.label("op_f9")
    a.ldxh(0, 7, OFF_HL); a.stxh(7, OFF_SP, 0); a.exit()

    # 0xC3 JP a16 & 0xC2, 0xCA, 0xD2, 0xDA JP cc, a16
    a.label("op_c3")
    emit_fetch16(0)
    a.mov64_r(3, 6); a.add64_r(3, 0)
    a.ldxb(0, 7, OFF_EI_DELAY)
    a.jeq_i(0, 3, "jr_vb")
    a.exit()

    for cc_idx, op in enumerate((0xC2, 0xCA, 0xD2, 0xDA)):
        a.label(f"op_{op:02x}")
        emit_fetch16(0)
        lbl_no = f"jpcc_no_{op:02x}"
        emit_check_cc_false(cc_idx, lbl_no)
        a.mov64_r(3, 6); a.add64_r(3, 0)
        a.ldxb(0, 7, OFF_EI_DELAY)
        a.jeq_i(0, 3, "jr_vb")
        a.label(lbl_no)
        a.exit()

    # 0xCD CALL a16 & 0xC4, 0xCC, 0xD4, 0xDC CALL cc, a16
    a.label("op_cd")
    emit_fetch16(0)
    a.mov64_r(1, 3); a.sub64_r(1, 6)
    a.mov64_r(3, 6); a.add64_r(3, 0)
    emit_push16_inline_r1(tail_exit=True)

    for cc_idx, op in enumerate((0xC4, 0xCC, 0xD4, 0xDC)):
        a.label(f"op_{op:02x}")
        emit_fetch16(0)
        lbl_no = f"callcc_no_{op:02x}"
        emit_check_cc_false(cc_idx, lbl_no)
        a.mov64_r(1, 3); a.sub64_r(1, 6)
        a.mov64_r(3, 6); a.add64_r(3, 0)
        emit_push16_inline_r1(tail_exit=True)
        a.label(lbl_no)
        a.exit()

    # 0xC7..0xFF RST vec
    for vec_idx in range(8):
        op = 0xC7 + (vec_idx << 3)
        a.label(f"op_{op:02x}")
        a.mov64_r(1, 3); a.sub64_r(1, 6)
        a.mov64_r(3, 6); a.add64_i(3, vec_idx << 3)
        emit_push16_inline_r1(tail_exit=True)

    # 0xE0 LDH (a8), A | 0xF0 LDH A, (a8) | 0xE2 LD (C), A | 0xF2 LD A, (C)
    a.label("op_e0")
    emit_fetch8(0)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.jlt_i(0, 0x80, "ldh_w_io")
    a.jeq_i(0, 0xFF, "ldh_w_ie")
    a.add64_r(0, 7); a.stxb(0, OFF_HRAM - 0x80, 5); a.exit()
    a.label("ldh_w_ie")
    a.stxb(7, OFF_IE, 5); a.exit()
    a.label("ldh_w_io")
    a.mov64_r(1, 0); a.or64_i(1, 0xFF00); a.mov64_r(0, 5)
    a.call_rel("fn_write8"); a.exit()

    a.label("op_f0")
    emit_fetch8(0)
    a.stb(7, OFF_LOOP_READ, 1)
    a.jlt_i(0, 0x80, "ldh_r_io")
    a.jeq_i(0, 0xFF, "ldh_r_ie")
    a.add64_r(0, 7); a.ldxb(5, 0, OFF_HRAM - 0x80)
    # HRAM peephole check (r8 == 0 during EI delay disables this in 1 CU!)
    a.jge_r(3, 8, "opf0_ret")
    a.jeq_i(4, 0, "opf0_ret")
    a.ldxb(0, 3, 0)
    a.jeq_i(0, 0x80, "opf0_chk_sum")
    a.jeq_i(0, 0x90, "opf0_chk_diff")
    a.jeq_i(0, 0x47, "opf0_ldb")
    a.jeq_i(0, 0x87, "opf0_chk_diag")
    a.label("opf0_ret")
    a.exit()

    # F0 a8; 47 (LD B, A)
    a.label("opf0_ldb")
    a.stxb(7, OFF_B, 5); a.add64_i(3, 1); a.sub64_i(4, 1); a.exit()

    # F0 a8; 80 6F 3E 1D 17 67 (ADD A,B; LD L,A; LD A,0x1D; RLA; LD H,A) — K=5, N=6
    a.label("opf0_chk_sum")
    a.jlt_i(4, 5, "opf0_ret")
    a.mov64_r(0, 3); a.add64_i(0, 6); a.jgt_r(0, 8, "opf0_ret")
    a.ldxw(0, 3, 0); a.jne_i(0, 0x1D3E6F80, "opf0_ret")
    a.ldxh(0, 3, 4); a.jne_i(0, 0x6717, "opf0_ret")
    a.ldxb(1, 7, OFF_B)
    a.label("opf0_do_sum_r1")
    a.add64_r(1, 5)                                # s = A + r1 (0..510)
    a.mov64_r(0, 1); a.and64_i(0, 0xFF)
    a.rsh64_i(1, 8); a.or64_i(1, 0x3A)             # r1 = 0x3A | cy (0x3A or 0x3B)
    a.mov64_r(5, 1)                                # A = 0x3A | cy
    a.lsh64_i(1, 8); a.or64_r(0, 1)
    a.stxh(7, OFF_HL, 0)                           # HL = ((0x3A|cy) << 8) | (s & 0xFF)
    a.mov64_i(2, 0)                                # RLA on 0x1D always sets Z=N=H=C=0!
    a.add64_i(3, 6); a.sub64_i(4, 5); a.exit()

    # F0 a8; 87 6F 3E 1D 17 67 (ADD A,A; LD L,A; LD A,0x1D; RLA; LD H,A) — K=5, N=6
    a.label("opf0_chk_diag")
    a.jlt_i(4, 5, "opf0_ret")
    a.mov64_r(0, 3); a.add64_i(0, 6); a.jgt_r(0, 8, "opf0_ret")
    a.ldxw(0, 3, 0); a.jne_i(0, 0x1D3E6F87, "opf0_ret")
    a.ldxh(0, 3, 4); a.jne_i(0, 0x6717, "opf0_ret")
    a.mov64_r(1, 5)
    a.ja("opf0_do_sum_r1")

    # F0 a8; 90 30 02 2F 3C 6F 26 3A (SUB B; JR NC,+2; CPL; INC A; LD L,A; LD H,0x3A) — K=4 or 6, N=8
    a.label("opf0_chk_diff")
    a.jlt_i(4, 6, "opf0_ret")
    a.mov64_r(0, 3); a.add64_i(0, 8); a.jgt_r(0, 8, "opf0_ret")
    a.ldxw(0, 3, 0); a.jne_i(0, 0x2F023090, "opf0_ret")
    a.ldxw(0, 3, 4); a.jne_i(0, 0x3A266F3C, "opf0_ret")
    a.ldxb(0, 7, OFF_EI_DELAY); a.jne_i(0, 0, "opf0_ret")
    a.ldxb(1, 7, OFF_B)
    a.jlt_r(5, 1, "opf0_diff_neg")
    # A >= B: d = A - B (0..255), JR NC taken -> K=4, F = SUB_flags(A, B)
    a.mov64_r(0, 5); a.sub64_r(0, 1)
    a.ldxb(2, 0, ro_sub_zc)
    a.xor64_r(5, 1); a.xor64_r(5, 0); a.and64_i(5, 0x10); a.lsh64_i(5, 1); a.or64_r(2, 5)
    a.mov64_r(5, 0)
    a.or64_i(0, 0x3A00); a.stxh(7, OFF_HL, 0)
    a.add64_i(3, 8); a.sub64_i(4, 4); a.exit()
    # A < B: d = B - A (1..255), CPL + INC A runs -> K=6, F = 0x10 | ro_inc_flags[d]
    a.label("opf0_diff_neg")
    a.sub64_r(1, 5)
    a.mov64_r(5, 1)
    a.ldxb(2, 1, ro_inc_flags); a.or64_i(2, 0x10)
    a.or64_i(1, 0x3A00); a.stxh(7, OFF_HL, 1)
    a.add64_i(3, 8); a.sub64_i(4, 6); a.exit()

    a.label("ldh_r_ie")
    a.ldxb(5, 7, OFF_IE); a.exit()
    a.label("ldh_r_io")
    a.jeq_i(0, 0x44, "ldh_r_ly")
    a.mov64_r(1, 0); a.or64_i(1, 0xFF00)
    a.call_rel("fn_read8"); a.mov64_r(5, 0); a.exit()
    a.label("ldh_r_ly")
    a.call_rel("fn_get_ly"); a.mov64_r(5, 0); a.exit()

    a.label("op_e2")
    a.ldxb(0, 7, OFF_C)
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.jlt_i(0, 0x80, "ldh_w_io")
    a.jeq_i(0, 0xFF, "ldh_w_ie")
    a.add64_r(0, 7); a.stxb(0, OFF_HRAM - 0x80, 5); a.exit()

    a.label("op_f2")
    a.ldxb(0, 7, OFF_C)
    a.stb(7, OFF_LOOP_READ, 1)
    a.jlt_i(0, 0x80, "ldh_r_io")
    a.jeq_i(0, 0xFF, "ldh_r_ie")
    a.add64_r(0, 7); a.ldxb(5, 0, OFF_HRAM - 0x80); a.exit()

    # 0xEA LD (a16), A | 0xFA LD A, (a16)
    a.label("op_ea")
    emit_fetch16(1)
    emit_write8_inline(1, 5, tail_exit=True)

    a.label("op_fa")
    emit_fetch16(1)
    emit_read8_inline(1, 5, prefer_wram=True, tail_exit=True)

    # 0xE8 ADD SP, r8 | 0xF8 LD HL, SP+r8
    for op in (0xE8, 0xF8):
        a.label(f"op_{op:02x}")
        emit_fetch8(1)
        a.ldxh(0, 7, OFF_SP)
        a.mov64_r(2, 0); a.and64_i(2, 0xF)
        a.mov64_r(8, 1); a.and64_i(8, 0xF); a.add64_r(2, 8)
        lbl_nh = f"addsp_nh_{op:02x}"
        lbl_nc = f"addsp_nc_{op:02x}"
        a.mov64_i(8, 0)
        a.jle_i(2, 0xF, lbl_nh); a.or64_i(8, 0x20); a.label(lbl_nh)
        a.mov64_r(2, 0); a.and64_i(2, 0xFF); a.add64_r(2, 1)
        a.jle_i(2, 0xFF, lbl_nc); a.or64_i(8, 0x10); a.label(lbl_nc)
        a.mov64_r(2, 8)
        sext8(1)
        a.add64_r(0, 1)
        a.stxh(7, OFF_SP if op == 0xE8 else OFF_HL, 0)
        a.exit()

    # 0xF3 DI | 0xFB EI
    a.label("op_f3")
    a.stb(7, OFF_IME, 0); a.stb(7, OFF_EI_DELAY, 0); a.exit()

    a.label("op_fb")
    a.stb(7, OFF_EI_DELAY, 2)
    emit_set_tag(TAG_EI)
    a.exit()

    # 0xCB PREFIX
    a.label("op_cb")
    emit_fetch8(0)
    a.jeq_i(0, 0x16, "cb_fast_rl_hl")
    a.jeq_i(0, 0x1E, "cb_fast_rr_hl")
    a.label("cb_not_fast")
    a.stxdw(10, -24, 0)
    a.mov64_r(8, 0); a.and64_i(8, 7)
    a.jeq_i(8, 7, "cb_rd_a")
    a.jeq_i(8, 6, "cb_rd_hl")
    a.ldxb(1, 8, ro_reg8_off); a.add64_r(1, 7); a.ldxb(1, 1, 0)
    a.ja("cb_dispatch")
    a.label("cb_rd_a")
    a.mov64_r(1, 5); a.ja("cb_dispatch")
    a.label("cb_rd_hl")
    a.ldxh(1, 7, OFF_HL)
    emit_read8_inline(1, 1, prefer_wram=True)
    a.ldxdw(0, 10, -24)

    a.label("cb_dispatch")
    a.mov64_r(8, 0); a.rsh64_i(8, 3); a.and64_i(8, 7)
    a.jge_i(0, 0x80, "cb_res_set")
    a.jge_i(0, 0x40, "cb_bit")

    a.jeq_i(8, 0, "cb_rlc")
    a.jeq_i(8, 1, "cb_rrc")
    a.jeq_i(8, 2, "cb_rl")
    a.jeq_i(8, 3, "cb_rr")
    a.jeq_i(8, 4, "cb_sla")
    a.jeq_i(8, 5, "cb_sra")
    a.jeq_i(8, 6, "cb_swap")
    a.mov64_r(9, 1); a.and64_i(9, 1); a.lsh64_i(9, 4)
    a.rsh64_i(1, 1); a.ja("cb_shift_wb")

    a.label("cb_rlc")
    a.mov64_r(9, 1); a.rsh64_i(9, 7)
    a.lsh64_i(1, 1); a.or64_r(1, 9); a.and64_i(1, 0xFF)
    a.lsh64_i(9, 4); a.ja("cb_shift_wb")

    a.label("cb_rrc")
    a.mov64_r(9, 1); a.and64_i(9, 1)
    a.rsh64_i(1, 1); a.mov64_r(8, 9); a.lsh64_i(8, 7); a.or64_r(1, 8)
    a.lsh64_i(9, 4); a.ja("cb_shift_wb")

    a.label("cb_rl")
    a.mov64_r(8, 2); a.rsh64_i(8, 4); a.and64_i(8, 1)
    a.mov64_r(9, 1); a.rsh64_i(9, 7); a.lsh64_i(9, 4)
    a.lsh64_i(1, 1); a.or64_r(1, 8); a.and64_i(1, 0xFF)
    a.ja("cb_shift_wb")

    a.label("cb_rr")
    a.mov64_r(8, 2); a.rsh64_i(8, 4); a.and64_i(8, 1); a.lsh64_i(8, 7)
    a.mov64_r(9, 1); a.and64_i(9, 1); a.lsh64_i(9, 4)
    a.rsh64_i(1, 1); a.or64_r(1, 8)
    a.ja("cb_shift_wb")

    a.label("cb_sla")
    a.mov64_r(9, 1); a.rsh64_i(9, 7); a.lsh64_i(9, 4)
    a.lsh64_i(1, 1); a.and64_i(1, 0xFF)
    a.ja("cb_shift_wb")

    a.label("cb_sra")
    a.mov64_r(9, 1); a.and64_i(9, 1); a.lsh64_i(9, 4)
    a.mov64_r(8, 1); a.and64_i(8, 0x80)
    a.rsh64_i(1, 1); a.or64_r(1, 8)
    a.ja("cb_shift_wb")

    a.label("cb_swap")
    a.mov64_r(9, 1); a.and64_i(9, 0x0F); a.lsh64_i(9, 4)
    a.rsh64_i(1, 4); a.or64_r(1, 9)
    a.mov64_i(9, 0)

    a.label("cb_shift_wb")
    a.ldxb(2, 1, ro_logic_z); a.or64_r(2, 9)
    a.ja("cb_wb_r1")

    a.label("cb_bit")
    a.rsh64_r(1, 8); a.and64_i(1, 1)
    a.and64_i(2, 0x10); a.or64_i(2, 0x20)
    a.jne_i(1, 0, "cb_bit_nz"); a.or64_i(2, 0x80); a.label("cb_bit_nz")
    a.exit()

    a.label("cb_res_set")
    a.mov64_i(9, 1); a.lsh64_r(9, 8)
    a.jge_i(0, 0xC0, "cb_set")
    a.xor64_i(9, 0xFF); a.and64_r(1, 9); a.ja("cb_wb_r1")
    a.label("cb_set")
    a.or64_r(1, 9)

    a.label("cb_wb_r1")
    a.ldxdw(8, 10, -24); a.and64_i(8, 7)
    a.jeq_i(8, 7, "cb_wb_a")
    a.jeq_i(8, 6, "cb_wb_hl")
    a.ldxb(0, 8, ro_reg8_off); a.add64_r(0, 7); a.stxb(0, 0, 1)
    a.exit()
    a.label("cb_wb_a")
    a.mov64_r(5, 1); a.exit()
    a.label("cb_wb_hl")
    a.mov64_r(0, 1); a.ldxh(1, 7, OFF_HL)
    emit_write8_inline(1, 0, tail_exit=True)

    # Fast WRAM CB 16 (RL (HL)) + optional INC L (2C) / INC HL (23)
    a.label("cb_fast_rl_hl")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(9, 1); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "cb_not_fast")
    a.add64_r(9, 7); a.ldxb(0, 9, OFF_WRAM)
    a.rsh64_i(2, 4); a.and64_i(2, 1)
    a.lsh64_i(0, 1); a.or64_r(0, 2)
    a.mov64_r(2, 0); a.rsh64_i(2, 4); a.and64_i(2, 0x10)
    a.and64_i(0, 0xFF)
    a.stb(7, OFF_LOOP_WRITE, 1); a.stxb(9, OFF_WRAM, 0)
    a.ldxb(0, 0, ro_logic_z); a.or64_r(2, 0)
    a.jge_r(3, 8, "cb_fast_ret")
    a.jeq_i(4, 0, "cb_fast_ret")
    a.ldxb(0, 3, 0)
    a.jeq_i(0, 0x2C, "cb_fast_inc_l")
    a.jeq_i(0, 0x23, "cb_fast_inc_hl")
    a.label("cb_fast_ret")
    a.exit()
    a.label("cb_fast_inc_hl")
    a.add64_i(1, 1); a.stxh(7, OFF_HL, 1); a.add64_i(3, 1); a.sub64_i(4, 1); a.exit()
    a.label("cb_fast_inc_l")
    a.and64_i(1, 0xFF); a.add64_i(1, 1); a.and64_i(1, 0xFF); a.stxb(7, OFF_L, 1)
    a.and64_i(2, 0x10); a.ldxb(0, 1, ro_inc_flags); a.or64_r(2, 0)
    a.add64_i(3, 1); a.sub64_i(4, 1); a.exit()

    # Fast WRAM CB 1E (RR (HL)) + optional DEC L (2D) / DEC HL (2B)
    a.label("cb_fast_rr_hl")
    a.ldxh(1, 7, OFF_HL); a.mov64_r(9, 1); a.sub64_i(9, 0xC000); a.jge_i(9, 0x2000, "cb_not_fast")
    a.add64_r(9, 7); a.ldxb(0, 9, OFF_WRAM)
    a.rsh64_i(2, 4); a.and64_i(2, 1); a.lsh64_i(2, 8)
    a.or64_r(0, 2)
    a.mov64_r(2, 0); a.and64_i(2, 1); a.lsh64_i(2, 4)
    a.rsh64_i(0, 1)
    a.stb(7, OFF_LOOP_WRITE, 1); a.stxb(9, OFF_WRAM, 0)
    a.ldxb(0, 0, ro_logic_z); a.or64_r(2, 0)
    a.jge_r(3, 8, "cb_fast_ret")
    a.jeq_i(4, 0, "cb_fast_ret")
    a.ldxb(0, 3, 0)
    a.jeq_i(0, 0x2D, "cb_fast_dec_l")
    a.jeq_i(0, 0x2B, "cb_fast_dec_hl")
    a.exit()
    a.label("cb_fast_dec_hl")
    a.sub64_i(1, 1); a.stxh(7, OFF_HL, 1); a.add64_i(3, 1); a.sub64_i(4, 1); a.exit()
    a.label("cb_fast_dec_l")
    a.and64_i(1, 0xFF); a.sub64_i(1, 1); a.and64_i(1, 0xFF); a.stxb(7, OFF_L, 1)
    a.and64_i(2, 0x10); a.ldxb(0, 1, ro_dec_flags); a.or64_r(2, 0)
    a.add64_i(3, 1); a.sub64_i(4, 1); a.exit()

    # =========================================================================
    # CPU EPILOGUE: persist A, F, PC, counters, DIV, TIMA, then optionally PPU
    # =========================================================================
    a.label("cpu_done")
    a.stxb(7, OFF_A, 5)
    a.stxb(7, OFF_F, 2)
    a.sub64_r(3, 6)
    a.stxh(7, OFF_PC, 3)

    a.lddw(5, HEAP_META)
    a.ldxdw(1, 5, H_MAX_INSNS)
    a.sub64_r(1, 4)                                # r1 = executed
    a.ldxdw(2, 5, H_HALT_FF)                       # r2 = halt_ff (0 or 1)

    a.jne_i(2, 0, "ep_ly_done")
    a.ldxb(0, 7, OFF_LCDC); a.and64_i(0, 0x80); a.jeq_i(0, 0, "ep_ly_zero")
    a.mov64_r(0, 1); a.div64_i(0, 114)
    a.jlt_i(0, 154, "ep_ly_store"); a.mov64_i(0, 153)
    a.label("ep_ly_store"); a.stxb(7, OFF_LY, 0); a.ja("ep_ly_done")
    a.label("ep_ly_zero"); a.stb(7, OFF_LY, 0)
    a.label("ep_ly_done")

    a.ldxdw(0, 7, OFF_FRAME_COUNT); a.add64_i(0, 1); a.stxdw(7, OFF_FRAME_COUNT, 0)
    a.ldxdw(0, 7, OFF_TOTAL_INSNS); a.add64_r(0, 1); a.stxdw(7, OFF_TOTAL_INSNS, 0)
    a.stxw(7, OFF_LAST_INSNS, 1)
    a.stxb(7, OFF_LAST_HALT_FF, 2)

    a.mov64_r(3, 1); a.lsh64_i(3, 2)
    a.mov64_r(4, 3)
    a.jeq_i(2, 0, "ep_no_ff")
    a.add64_i(3, T_CYCLES_PER_FRAME)
    a.add64_i(4, DIV_DELTA_VBLANK)
    a.label("ep_no_ff")
    a.ldxdw(0, 7, OFF_TOTAL_CYCLES); a.add64_r(0, 3); a.stxdw(7, OFF_TOTAL_CYCLES, 0)

    a.ldxh(0, 7, OFF_DIV_COUNTER); a.add64_r(0, 4); a.and64_i(0, 0xFFFF)
    a.stxh(7, OFF_DIV_COUNTER, 0)
    a.rsh64_i(0, 8); a.stxb(7, OFF_DIV, 0)

    a.ldxb(0, 7, OFF_TAC)
    a.jset_i(0, 0x04, "ep_tima")
    a.ja("ep_ppu_chk")
    a.label("ep_tima")
    a.and64_i(0, 3); a.lsh64_i(0, 1)
    a.ldxh(4, 0, ro_timer_per)
    a.ldxh(0, 7, OFF_TIMA_COUNTER); a.add64_r(0, 3)
    a.mov64_r(1, 0); a.div64_r(1, 4)
    a.mod64_r(0, 4); a.stxh(7, OFF_TIMA_COUNTER, 0)
    a.jeq_i(1, 0, "ep_ppu_chk")
    a.ldxb(2, 7, OFF_TIMA); a.add64_r(2, 1)
    a.jge_i(2, 256, "ep_tima_ovf")
    a.stxb(7, OFF_TIMA, 2); a.ja("ep_ppu_chk")
    a.label("ep_tima_ovf")
    a.ldxb(0, 7, OFF_IF); a.or64_i(0, 0x04); a.and64_i(0, 0x1F); a.stxb(7, OFF_IF, 0)
    a.ldxb(3, 7, OFF_TMA)
    a.mov64_i(4, 256); a.sub64_r(4, 3)
    a.sub64_i(2, 256); a.mod64_r(2, 4); a.add64_r(2, 3)
    a.stxb(7, OFF_TIMA, 2)

    a.label("ep_ppu_chk")
    a.lddw(5, HEAP_META); a.ldxdw(0, 5, H_RENDER_PPU)
    a.jeq_i(0, 0, "sf_exit_ok")
    a.call_rel("fn_render_ppu")

    a.label("sf_exit_ok")
    a.mov64_i(0, 0); a.exit()

    # =========================================================================
    # DEPTH-2 HELPERS (r0, r1, r8, r9 are scratch; r2=F, r3=host_pc, r4=steps_left, r5=A preserved!)
    # =========================================================================
    a.label("fn_vb_branch")
    a.mov64_r(8, 3); a.sub64_r(8, 6)
    a.lddw(9, HEAP_META)
    a.ldxb(0, 7, OFF_LOOP_WRITE); a.jne_i(0, 0, "vbb_newloop")
    a.ldxb(0, 7, OFF_LOOP_READ);  a.jeq_i(0, 0, "vbb_newloop")
    a.ldxdw(1, 9, H_LOOP_TGT);    a.jne_r(8, 1, "vbb_newloop")
    a.ldxdw(1, 9, H_LOOP_CNT);    a.add64_i(1, 1); a.ja("vbb_cnt_set")
    a.label("vbb_newloop")
    a.mov64_i(1, 0)
    a.label("vbb_cnt_set")
    a.stxdw(9, H_LOOP_CNT, 1)
    a.stxdw(9, H_LOOP_TGT, 8)
    a.sth(7, OFF_LOOP_READ, 0)
    a.jlt_i(1, 2, "vbb_no_ff")
    a.ldxdw(0, 9, H_VBLANK_DONE); a.jne_i(0, 0, "vbb_no_ff")
    a.ldxb(0, 7, OFF_LCDC); a.and64_i(0, 0x80); a.jeq_i(0, 0, "vbb_no_ff")
    a.ldxdw(0, 9, H_VB_R9); a.jslt_i(0, 0, "vbb_no_ff")
    a.mov64_r(1, 4); a.sub64_r(1, 0); a.jsle_i(1, 0, "vbb_no_ff")
    a.mov64_r(4, 0)
    a.label("vbb_no_ff")
    a.ldxdw(0, 9, H_VB_R9); a.sub64_r(0, 4); a.jslt_i(0, 0, "vbb_done")
    a.ldxdw(0, 9, H_VBLANK_DONE); a.jne_i(0, 0, "vbb_done")
    a.ldxb(0, 7, OFF_LCDC); a.and64_i(0, 0x80); a.jeq_i(0, 0, "vbb_done")
    a.stdw(9, H_VBLANK_DONE, 1)
    a.ldxb(0, 7, OFF_IF); a.or64_i(0, 0x01); a.and64_i(0, 0x1F); a.stxb(7, OFF_IF, 0)
    a.ldxb(0, 7, OFF_IE); a.jset_i(0, 0x01, "vbb_dispatch")
    a.ja("vbb_done")
    a.label("vbb_dispatch")
    a.stb(7, OFF_IME, 0)
    a.stb(7, OFF_EI_DELAY, 0)
    a.ldxb(0, 7, OFF_IF); a.and64_i(0, 0x1E); a.stxb(7, OFF_IF, 0)
    a.stdw(9, H_IN_VBLANK_ISR, 1)
    a.mov64_r(1, 8)
    a.call_rel("fn_push16")
    a.mov64_r(3, 6); a.add64_i(3, 0x0040)
    a.label("vbb_done")
    a.stxdw(9, H_SAVED_HPC, 3)
    a.mov64_i(3, TAG_RECHECK)
    a.exit()

    # fn_get_ly() -> r0 = current LY (preserves r2..r5!)
    a.label("fn_get_ly")
    a.ldxb(0, 7, OFF_LCDC); a.and64_i(0, 0x80); a.jeq_i(0, 0, "getly_zero")
    a.lddw(9, HEAP_META); a.ldxdw(0, 9, H_HALT_FF); a.jne_i(0, 0, "getly_stored")
    a.ldxdw(0, 9, H_MAX_INSNS); a.sub64_r(0, 4)
    a.div64_i(0, 114)
    a.jlt_i(0, 154, "getly_store"); a.mov64_i(0, 153)
    a.label("getly_store")
    a.stxb(7, OFF_LY, 0); a.exit()
    a.label("getly_stored")
    a.ldxb(0, 7, OFF_LY); a.exit()
    a.label("getly_zero")
    a.stb(7, OFF_LY, 0); a.mov64_i(0, 0); a.exit()

    # fn_read8(r1=addr) -> r0=byte (preserves r2..r5!)
    a.label("fn_read8")
    a.jge_i(1, 0x8000, "r8_hi")
    a.jge_i(1, 0x4000, "r8_rom_bank")
    a.lddw(9, HEAP_META); a.ldxdw(8, 9, H_ROM_LEN)
    a.jge_r(1, 8, "r8_zero")
    a.add64_r(1, 6); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_rom_bank")
    a.lddw(9, HEAP_META); a.ldxdw(8, 9, H_ROM_LEN)
    a.jle_i(8, 0x4000, "r8_zero")
    a.ldxb(0, 7, OFF_ROM_BANK)
    a.ldxdw(9, 9, H_NUM_BANKS)
    a.mod64_r(0, 9)
    a.lsh64_i(0, 14)
    a.sub64_i(1, 0x4000)
    a.add64_r(1, 0)
    a.jge_r(1, 8, "r8_zero")
    a.add64_r(1, 6); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_hi")
    a.jge_i(1, 0xC000, "r8_c0")
    a.jge_i(1, 0xA000, "r8_ff")
    a.sub64_i(1, 0x8000 - OFF_VRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_c0")
    a.jge_i(1, 0xE000, "r8_e0")
    a.sub64_i(1, 0xC000 - OFF_WRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_e0")
    a.jge_i(1, 0xFE00, "r8_fe")
    a.sub64_i(1, 0xE000 - OFF_WRAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_fe")
    a.jlt_i(1, 0xFF00, "r8_fe_lo")
    a.stb(7, OFF_LOOP_READ, 1)
    a.jge_i(1, 0xFF80, "r8_hram")
    a.ja("r8_io_reg")
    a.label("r8_fe_lo")
    a.jge_i(1, 0xFEA0, "r8_zero")
    a.sub64_i(1, 0xFE00 - OFF_OAM); a.add64_r(1, 7); a.ldxb(0, 1, 0); a.exit()
    a.label("r8_zero")
    a.mov64_i(0, 0); a.exit()
    a.label("r8_ff")
    a.mov64_i(0, 0xFF); a.exit()

    a.label("r8_hram")
    a.jeq_i(1, 0xFFFF, "r8_ie")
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
    a.ldxb(8, 7, OFF_JOYP_SEL); a.and64_i(8, 0x30)
    a.ldxb(9, 7, OFF_JOYP_STATE)
    a.mov64_r(0, 8); a.or64_i(0, 0xCF)
    a.jset_i(8, 0x10, "r8_jp_no_dpad")
    a.mov64_r(1, 9); a.and64_i(1, 0x0F); a.xor64_i(1, 0xFF); a.and64_r(0, 1)
    a.label("r8_jp_no_dpad")
    a.jset_i(8, 0x20, "r8_jp_done")
    a.mov64_r(1, 9); a.rsh64_i(1, 4); a.and64_i(1, 0x0F); a.xor64_i(1, 0xFF); a.and64_r(0, 1)
    a.label("r8_jp_done")
    a.and64_i(0, 0xFF); a.exit()

    a.label("r8_div")
    a.lddw(9, HEAP_META); a.ldxdw(8, 9, H_MAX_INSNS); a.sub64_r(8, 4); a.lsh64_i(8, 2)
    a.ldxh(0, 7, OFF_DIV_COUNTER); a.add64_r(0, 8); a.rsh64_i(0, 8); a.and64_i(0, 0xFF); a.exit()

    a.label("r8_stat")
    a.call_rel("fn_get_ly")
    a.mov64_r(8, 0)
    a.ldxb(0, 7, OFF_STAT); a.and64_i(0, 0x78); a.or64_i(0, 0x80)
    a.ldxb(9, 7, OFF_LYC)
    a.jne_r(8, 9, "r8_stat_nc"); a.or64_i(0, 0x04); a.label("r8_stat_nc")
    a.jlt_i(8, 144, "r8_stat_nv"); a.or64_i(0, 0x01); a.label("r8_stat_nv")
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
    a.label("r8_key1")
    a.ldxb(8, 6, 0x0143); a.and64_i(8, 0x80); a.jeq_i(8, 0, "r8_key1_ff")
    a.ldxb(0, 7, OFF_KEY1); a.or64_i(0, 0x7E); a.exit()
    a.label("r8_key1_ff")
    a.mov64_i(0, 0xFF); a.exit()

    # fn_write8(r1=addr, r0=val) — preserves r2..r5!
    a.label("fn_write8")
    a.stb(7, OFF_LOOP_WRITE, 1)
    a.jge_i(1, 0xC000, "w8_hi")
    a.jlt_i(1, 0x8000, "w8_rom")
    a.jge_i(1, 0xA000, "w8_ret")
    a.sub64_i(1, 0x8000 - OFF_VRAM); a.add64_r(1, 7); a.stxb(1, 0, 0); a.exit()
    a.label("w8_hi")
    a.jlt_i(1, 0xE000, "w8_wram")
    a.jge_i(1, 0xFF00, "w8_io")
    a.jge_i(1, 0xFE00, "w8_fe")
    a.sub64_i(1, 0xE000 - OFF_WRAM); a.add64_r(1, 7); a.stxb(1, 0, 0); a.exit()
    a.label("w8_fe")
    a.jge_i(1, 0xFEA0, "w8_ret")
    a.sub64_i(1, 0xFE00 - OFF_OAM); a.add64_r(1, 7); a.stxb(1, 0, 0); a.exit()
    a.label("w8_wram")
    a.sub64_i(1, 0xC000 - OFF_WRAM); a.add64_r(1, 7); a.stxb(1, 0, 0); a.exit()

    a.label("w8_rom")
    a.jlt_i(1, 0x2000, "w8_ret")
    a.jge_i(1, 0x4000, "w8_ret")
    a.ldxb(8, 6, 0x0147)
    a.jlt_i(8, 1, "w8_ret")
    a.jgt_i(8, 3, "w8_ret")
    a.lddw(9, HEAP_META); a.ldxdw(8, 9, H_NUM_BANKS)
    a.jle_i(8, 2, "w8_ret")
    a.and64_i(0, 0x1F)
    a.jne_i(0, 0, "w8_rom_nz")
    a.mov64_i(0, 1)
    a.label("w8_rom_nz")
    a.mod64_r(0, 8)
    a.stxb(7, OFF_ROM_BANK, 0)
    a.jslt_i(3, 0, "w8_ret")
    a.stxdw(9, H_SAVED_HPC, 3)
    a.mov64_i(3, TAG_MBC1)
    a.exit()

    a.label("w8_ret")
    a.exit()

    a.label("w8_io")
    a.jeq_i(1, 0xFFFF, "w8_ie")
    a.jlt_i(1, 0xFF80, "w8_io_reg")
    a.sub64_i(1, 0xFF80 - OFF_HRAM); a.add64_r(1, 7); a.stxb(1, 0, 0); a.exit()
    a.label("w8_ie")
    a.stxb(7, OFF_IE, 0); a.exit()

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

    a.label("w8_joyp"); a.and64_i(0, 0x30); a.stxb(7, OFF_JOYP_SEL, 0); a.exit()
    a.label("w8_div");  a.stb(7, OFF_DIV, 0); a.sth(7, OFF_DIV_COUNTER, 0); a.exit()
    a.label("w8_tima"); a.stxb(7, OFF_TIMA, 0); a.exit()
    a.label("w8_tma");  a.stxb(7, OFF_TMA, 0); a.exit()
    a.label("w8_tac");  a.and64_i(0, 0x07); a.stxb(7, OFF_TAC, 0); a.exit()
    a.label("w8_if");   a.and64_i(0, 0x1F); a.stxb(7, OFF_IF, 0); a.exit()
    a.label("w8_lcdc"); a.stxb(7, OFF_LCDC, 0); a.exit()
    a.label("w8_stat"); a.and64_i(0, 0x78); a.stxb(7, OFF_STAT, 0); a.exit()
    a.label("w8_scy");  a.stxb(7, OFF_SCY, 0); a.exit()
    a.label("w8_scx");  a.stxb(7, OFF_SCX, 0); a.exit()
    a.label("w8_lyc");  a.stxb(7, OFF_LYC, 0); a.exit()
    a.label("w8_bgp");  a.stxb(7, OFF_BGP, 0); a.exit()
    a.label("w8_obp0"); a.stxb(7, OFF_OBP0, 0); a.exit()
    a.label("w8_obp1"); a.stxb(7, OFF_OBP1, 0); a.exit()
    a.label("w8_wy");   a.stxb(7, OFF_WY, 0); a.exit()
    a.label("w8_wx");   a.stxb(7, OFF_WX, 0); a.exit()
    a.label("w8_key1")
    a.ldxb(8, 6, 0x0143); a.and64_i(8, 0x80); a.jeq_i(8, 0, "w8_ret")
    a.ldxb(8, 7, OFF_KEY1); a.and64_i(8, 0x80)
    a.and64_i(0, 0x01); a.or64_r(8, 0); a.stxb(7, OFF_KEY1, 8); a.exit()

    # OAM DMA (0xFF46): save/restore r2..r5 around C-ABI syscall!
    a.label("w8_dma")
    a.stxdw(10, -8, 2); a.stxdw(10, -16, 3); a.stxdw(10, -24, 4); a.stxdw(10, -32, 5)
    a.mov64_r(2, 0)
    a.mov64_r(1, 7); a.add64_i(1, OFF_OAM)
    a.mov64_i(3, 160)
    a.jlt_i(2, 0x80, "dma_rom")
    a.jlt_i(2, 0xA0, "dma_vram")
    a.jlt_i(2, 0xC0, "dma_ff")
    a.jlt_i(2, 0xE0, "dma_wram")
    a.jlt_i(2, 0xF2, "dma_echo")
    a.label("dma_ff")
    a.mov64_i(2, 0xFF); a.syscall("sol_memset_"); a.ja("dma_done")
    a.label("dma_rom")
    a.lsh64_i(2, 8)
    a.lddw(8, HEAP_META); a.ldxdw(9, 8, H_ROM_LEN)
    a.jge_i(2, 0x4000, "dma_rom_bank")
    a.mov64_r(0, 2); a.add64_i(0, 160)
    a.jgt_r(0, 9, "dma_zero")
    a.add64_r(2, 6); a.syscall("sol_memcpy_"); a.ja("dma_done")
    a.label("dma_rom_bank")
    a.jle_i(9, 0x4000, "dma_zero")
    a.ldxb(4, 7, OFF_ROM_BANK)
    a.ldxdw(0, 8, H_NUM_BANKS)
    a.mod64_r(4, 0)
    a.lsh64_i(4, 14)
    a.sub64_i(2, 0x4000)
    a.add64_r(2, 4)
    a.mov64_r(0, 2); a.add64_i(0, 160)
    a.jgt_r(0, 9, "dma_zero")
    a.add64_r(2, 6); a.syscall("sol_memcpy_"); a.ja("dma_done")
    a.label("dma_zero")
    a.mov64_i(2, 0); a.syscall("sol_memset_"); a.ja("dma_done")
    a.label("dma_vram")
    a.sub64_i(2, 0x80); a.lsh64_i(2, 8); a.add64_i(2, OFF_VRAM); a.add64_r(2, 7)
    a.syscall("sol_memcpy_"); a.ja("dma_done")
    a.label("dma_wram")
    a.sub64_i(2, 0xC0); a.lsh64_i(2, 8); a.add64_i(2, OFF_WRAM); a.add64_r(2, 7)
    a.syscall("sol_memcpy_"); a.ja("dma_done")
    a.label("dma_echo")
    a.sub64_i(2, 0xE0); a.lsh64_i(2, 8); a.add64_i(2, OFF_WRAM); a.add64_r(2, 7)
    a.syscall("sol_memcpy_")
    a.label("dma_done")
    a.ldxdw(2, 10, -8); a.ldxdw(3, 10, -16); a.ldxdw(4, 10, -24); a.ldxdw(5, 10, -32)
    a.exit()

    # fn_read16_wrap(r1=addr) -> r0=u16 (preserves r2..r5!)
    a.label("fn_read16_wrap")
    a.stxdw(10, -8, 1)
    a.call_rel("fn_read8")
    a.stxdw(10, -16, 0)
    a.ldxdw(1, 10, -8); a.add64_i(1, 1); a.and64_i(1, 0xFFFF)
    a.call_rel("fn_read8")
    a.lsh64_i(0, 8)
    a.ldxdw(1, 10, -16); a.or64_r(0, 1)
    a.exit()

    # Slow fetch helpers
    a.label("fn_fetch8_slow")
    a.mov64_r(1, 3); a.sub64_r(1, 6)
    a.mov64_r(0, 1); a.add64_i(0, 1); a.and64_i(0, 0xFFFF)
    a.mov64_r(3, 6); a.add64_r(3, 0)
    a.call_rel("fn_read8")
    a.exit()

    a.label("fn_fetch16_slow")
    a.mov64_r(1, 3); a.sub64_r(1, 6)
    a.mov64_r(0, 1); a.add64_i(0, 2); a.and64_i(0, 0xFFFF)
    a.mov64_r(3, 6); a.add64_r(3, 0)
    a.call_rel("fn_read16_wrap")
    a.exit()

    # fn_push16(r1=val) & fn_pop16() -> r0=val
    a.label("fn_push16")
    a.ldxh(8, 7, OFF_SP); a.sub64_i(8, 2); a.and64_i(8, 0xFFFF)
    a.stxh(7, OFF_SP, 8)
    a.jlt_i(8, 0xFF80, "push_chk_wram")
    a.jge_i(8, 0xFFFE, "push_slow")
    a.sub64_i(8, 0xFF80 - OFF_HRAM); a.add64_r(8, 7); a.stxh(8, 0, 1); a.exit()
    a.label("push_chk_wram")
    a.jlt_i(8, 0xC000, "push_slow")
    a.jge_i(8, 0xDFFF, "push_slow")
    a.sub64_i(8, 0xC000 - OFF_WRAM); a.add64_r(8, 7); a.stxh(8, 0, 1); a.exit()
    a.label("push_slow")
    a.stxdw(10, -8, 1); a.stxdw(10, -16, 8)
    a.ldxb(9, 7, OFF_LOOP_WRITE); a.stxdw(10, -24, 9)
    a.mov64_r(0, 1); a.and64_i(0, 0xFF); a.mov64_r(1, 8)
    a.call_rel("fn_write8")
    a.ldxdw(1, 10, -16); a.add64_i(1, 1); a.and64_i(1, 0xFFFF)
    a.ldxdw(0, 10, -8); a.rsh64_i(0, 8)
    a.call_rel("fn_write8")
    a.ldxdw(9, 10, -24); a.stxb(7, OFF_LOOP_WRITE, 9)
    a.exit()

    a.label("fn_pop16")
    a.ldxh(1, 7, OFF_SP)
    a.mov64_r(8, 1); a.add64_i(8, 2); a.and64_i(8, 0xFFFF)
    a.stxh(7, OFF_SP, 8)
    a.jlt_i(1, 0xFF80, "pop_chk_wram")
    a.jge_i(1, 0xFFFE, "pop_slow")
    a.stb(7, OFF_LOOP_READ, 1)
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
    # =========================================================================
    a.label("fn_render_ppu")
    P_STATE    = -8
    P_VRAM     = -16
    P_FB       = -24
    P_LCDC     = -32
    P_TILE_XOR = -40
    P_TILE_BAS = -48
    P_BGP_ID   = -56
    P_BG_MAP   = -64
    P_SCY      = -72
    P_SCX      = -80
    P_FINE_X   = -88
    P_SH_AMT   = -96
    P_Y        = -104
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
    P_NIBBLE   = -264
    P_BGP_XOR  = -280
    P_BGP_LUT  = -288

    a.stxdw(10, P_STATE, 7)
    a.mov64_r(0, 7); a.add64_i(0, OFF_VRAM); a.stxdw(10, P_VRAM, 0)
    a.mov64_r(0, 7); a.add64_i(0, OFF_FB);   a.stxdw(10, P_FB, 0)

    a.ldxb(0, 7, OFF_LCDC)
    a.stxdw(10, P_LCDC, 0)
    a.jset_i(0, 0x80, "ppu_lcd_on")
    a.ldxdw(1, 10, P_FB); a.mov64_i(2, 0); a.mov64_i(3, FB_SIZE)
    a.syscall("sol_memset_")
    a.exit()

    a.label("ppu_lcd_on")
    a.jset_i(0, 0x10, "ppu_t8000")
    a.stdw(10, P_TILE_XOR, 0x80)
    a.ldxdw(1, 10, P_VRAM); a.add64_i(1, 0x0800); a.stxdw(10, P_TILE_BAS, 1)
    a.ja("ppu_bgp_setup")
    a.label("ppu_t8000")
    a.stdw(10, P_TILE_XOR, 0)
    a.ldxdw(1, 10, P_VRAM); a.stxdw(10, P_TILE_BAS, 1)

    a.label("ppu_bgp_setup")
    a.ldxb(1, 7, OFF_BGP)
    a.jne_i(1, 0xE4, "ppu_bgp_other")
    a.stdw(10, P_BGP_ID, 1)
    a.ja("ppu_bg_chk")
    a.label("ppu_bgp_other")
    a.stdw(10, P_BGP_ID, 0)
    a.mov64_i(2, 0)
    a.label("bgp_nib_loop")
    a.mov64_r(3, 2); a.rsh64_i(3, 2)
    a.lsh64_i(3, 1); a.mov64_r(4, 1); a.rsh64_r(4, 3); a.and64_i(4, 3); a.lsh64_i(4, 2)
    a.mov64_r(3, 2); a.and64_i(3, 3)
    a.lsh64_i(3, 1); a.mov64_r(5, 1); a.rsh64_r(5, 3); a.and64_i(5, 3)
    a.or64_r(4, 5)
    a.mov64_r(3, 10); a.add64_i(3, P_NIBBLE); a.add64_r(3, 2)
    a.stxb(3, 0, 4)
    a.add64_i(2, 1); a.jlt_i(2, 16, "bgp_nib_loop")

    a.lddw(6, HEAP_BGP_LUT)
    a.stxdw(10, P_BGP_LUT, 6)
    a.mov64_r(8, 10); a.add64_i(8, P_NIBBLE)
    a.mov64_i(2, 0)
    a.label("bgp_hi_loop")
    a.mov64_r(3, 8); a.add64_r(3, 2); a.ldxb(4, 3, 0); a.lsh64_i(4, 4)
    a.mov64_i(5, 0)
    a.label("bgp_lo_loop")
    a.mov64_r(3, 8); a.add64_r(3, 5); a.ldxb(0, 3, 0)
    a.or64_r(0, 4)
    a.stxb(6, 0, 0)
    a.add64_i(6, 1)
    a.add64_i(5, 1); a.jlt_i(5, 16, "bgp_lo_loop")
    a.add64_i(2, 1); a.jlt_i(2, 16, "bgp_hi_loop")
    a.ldxdw(0, 10, P_BGP_LUT)
    a.jeq_i(1, 0x1B, "ppu_bgp_xchk")
    a.jeq_i(1, 0xB1, "ppu_bgp_xchk")
    a.jne_i(1, 0x4E, "ppu_bgp_xset")
    a.label("ppu_bgp_xchk")
    a.and64_i(1, 3); a.lsh64_i(1, 1)
    a.ldxh(0, 1, ro_xor_mask)
    a.label("ppu_bgp_xset")
    a.stxdw(10, P_BGP_XOR, 0)

    a.label("ppu_bg_chk")
    a.ldxdw(7, 10, P_STATE)
    a.ldxdw(0, 10, P_LCDC)
    a.jset_i(0, 0x01, "ppu_bg_on")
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
    a.ldxdw(0, 10, P_BGP_ID)
    a.jeq_i(0, 0, "ppu_bg_aligned_bgp")

    a.stdw(10, P_Y, 0)
    a.ldxdw(8, 10, P_FB)
    a.lddw(9, HEAP_BG_RAW)
    a.label("bg1a_y_loop")
    a.ldxdw(0, 10, P_Y)
    a.ldxdw(1, 10, P_SCY); a.add64_r(0, 1); a.and64_i(0, 0xFF)
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)
    a.ldxdw(6, 10, P_BG_MAP); a.add64_r(6, 1)
    a.and64_i(0, 7); a.lsh64_i(0, 1)
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)
    a.ldxdw(4, 10, P_TILE_COL)
    a.ldxdw(5, 10, P_TILE_XOR)
    a.mov64_i(3, 20)
    a.label("bg1a_x_loop")
    a.mov64_r(0, 4); a.and64_i(0, 31); a.add64_r(0, 6)
    a.ldxb(0, 0, 0)
    a.xor64_r(0, 5); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_le_lo)
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_le_hi)
    a.or64_r(1, 2)
    a.stxh(9, 0, 1); a.add64_i(9, 2)
    a.stxh(8, 0, 1); a.add64_i(8, 2)
    a.add64_i(4, 1)
    a.sub64_i(3, 1); a.jne_i(3, 0, "bg1a_x_loop")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.ldxdw(1, 10, P_BG_Y_END); a.jlt_r(0, 1, "bg1a_y_loop")
    a.ja("ppu_win_chk")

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
    a.jgt_i(5, 0xFFFF, "bg1b_map_bgp")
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

    a.label("ppu_bg_scx_unaligned")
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

    a.mov64_r(0, 4); a.and64_i(0, 31); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.ldxdw(1, 10, P_TILE_XOR); a.xor64_r(0, 1); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_be_lo)
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_be_hi)
    a.or64_r(1, 2); a.mov64_r(5, 1)
    a.add64_i(4, 1)
    a.mov64_i(3, 20)

    a.label("bg2_x_loop")
    a.mov64_r(0, 4); a.and64_i(0, 31); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.ldxdw(1, 10, P_TILE_XOR); a.xor64_r(0, 1); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.lsh64_i(1, 1); a.ldxh(1, 1, ro_be_lo)
    a.lsh64_i(2, 1); a.ldxh(2, 2, ro_be_hi)
    a.or64_r(1, 2)
    a.lsh64_i(5, 16); a.or64_r(5, 1)
    a.ldxdw(2, 10, P_SH_AMT); a.rsh64_r(5, 2)
    a.be16(5)
    a.stxh(9, 0, 5); a.add64_i(9, 2)
    a.ldxdw(0, 10, P_BGP_ID); a.jeq_i(0, 0, "bg2_map_bgp")
    a.stxh(8, 0, 5); a.ja("bg2_x_next")
    a.label("bg2_map_bgp")
    a.ldxdw(2, 10, P_BGP_LUT)
    a.mov64_r(0, 5); a.and64_i(0, 0xFF); a.add64_r(0, 2); a.ldxb(0, 0, 0); a.stxb(8, 0, 0)
    a.rsh64_i(5, 8); a.add64_r(5, 2); a.ldxb(5, 5, 0); a.stxb(8, 1, 5)
    a.label("bg2_x_next")
    a.add64_i(8, 2)
    a.mov64_r(5, 1)
    a.add64_i(4, 1)
    a.sub64_i(3, 1); a.jne_i(3, 0, "bg2_x_loop")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.ldxdw(1, 10, P_BG_Y_END); a.jlt_r(0, 1, "bg2_y_loop")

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

    a.jne_i(2, 7, "ppu_win_general")

    a.stxdw(10, P_Y, 1)
    a.mov64_r(0, 1); a.lsh64_i(0, 5)
    a.mov64_r(3, 1); a.lsh64_i(3, 3); a.add64_r(0, 3)
    a.ldxdw(8, 10, P_FB); a.add64_r(8, 0)
    a.lddw(9, HEAP_BG_RAW); a.add64_r(9, 0)

    a.label("win_fast_y")
    a.ldxdw(0, 10, P_Y); a.ldxdw(1, 10, P_WY); a.sub64_r(0, 1)
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)
    a.ldxdw(6, 10, P_WIN_MAP); a.add64_r(6, 1)
    a.and64_i(0, 7); a.lsh64_i(0, 1)
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)
    a.mov64_i(4, 0)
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

    a.label("ppu_win_general")
    a.stxdw(10, P_Y, 1)
    a.label("win_gen_y")
    a.ldxdw(0, 10, P_Y)
    a.mov64_r(8, 0); a.lsh64_i(8, 5); a.mov64_r(1, 0); a.lsh64_i(1, 3); a.add64_r(8, 1)
    a.ldxdw(1, 10, P_FB); a.add64_r(1, 8); a.stxdw(10, P_FB_ROW, 1)
    a.lddw(1, HEAP_BG_RAW); a.add64_r(1, 8); a.stxdw(10, P_RAW_ROW, 1)
    a.ldxdw(1, 10, P_WY); a.sub64_r(0, 1)
    a.mov64_r(1, 0); a.rsh64_i(1, 3); a.lsh64_i(1, 5)
    a.ldxdw(6, 10, P_WIN_MAP); a.add64_r(6, 1)
    a.and64_i(0, 7); a.lsh64_i(0, 1)
    a.ldxdw(7, 10, P_TILE_BAS); a.add64_r(7, 0)
    a.ldxdw(8, 10, P_WX0)
    a.jsge_i(8, 0, "win_gen_x")
    a.mov64_i(8, 0)
    a.label("win_gen_x")
    a.ldxdw(0, 10, P_WX0); a.mov64_r(9, 8); a.sub64_r(9, 0)
    a.mov64_r(0, 9); a.rsh64_i(0, 3); a.add64_r(0, 6); a.ldxb(0, 0, 0)
    a.ldxdw(1, 10, P_TILE_XOR); a.xor64_r(0, 1); a.lsh64_i(0, 4); a.add64_r(0, 7)
    a.ldxb(1, 0, 0); a.ldxb(2, 0, 1)
    a.and64_i(9, 7); a.mov64_i(3, 7); a.sub64_r(3, 9)
    a.rsh64_r(1, 3); a.and64_i(1, 1)
    a.rsh64_r(2, 3); a.and64_i(2, 1); a.lsh64_i(2, 1); a.or64_r(1, 2)
    a.mov64_r(4, 8); a.rsh64_i(4, 2)
    a.mov64_r(5, 8); a.and64_i(5, 3); a.lsh64_i(5, 1)
    a.mov64_i(3, 6); a.sub64_r(3, 5)
    a.mov64_i(5, 3); a.lsh64_r(5, 3); a.xor64_i(5, 0xFF)
    a.ldxdw(0, 10, P_RAW_ROW); a.add64_r(0, 4); a.ldxb(2, 0, 0)
    a.and64_r(2, 5); a.mov64_r(9, 1); a.lsh64_r(9, 3); a.or64_r(2, 9); a.stxb(0, 0, 2)
    a.ldxdw(0, 10, P_STATE); a.ldxb(2, 0, OFF_BGP)
    a.lsh64_i(1, 1); a.rsh64_r(2, 1); a.and64_i(2, 3); a.lsh64_r(2, 3)
    a.ldxdw(0, 10, P_FB_ROW); a.add64_r(0, 4); a.ldxb(9, 0, 0)
    a.and64_r(9, 5); a.or64_r(9, 2); a.stxb(0, 0, 9)
    a.add64_i(8, 1); a.jlt_i(8, FB_WIDTH, "win_gen_x")
    a.ldxdw(0, 10, P_Y); a.add64_i(0, 1); a.stxdw(10, P_Y, 0)
    a.jlt_i(0, FB_HEIGHT, "win_gen_y")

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
    a.lsh64_i(0, 2); a.add64_i(0, OFF_OAM); a.add64_r(0, 7)
    a.ldxb(1, 0, 0)
    a.jeq_i(1, 0, "oam_spr_next")
    a.jge_i(1, 160, "oam_spr_next")
    a.ldxb(2, 0, 1)
    a.jeq_i(2, 0, "oam_spr_next")
    a.jge_i(2, 168, "oam_spr_next")

    a.sub64_i(1, 16); a.stxdw(10, P_SPR_Y0, 1)
    a.sub64_i(2, 8);  a.stxdw(10, P_SPR_X0, 2)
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
    a.ldxdw(0, 10, P_SPR_ROW)
    a.ldxdw(1, 10, P_SPR_Y0); a.add64_r(1, 0)
    a.jslt_i(1, 0, "oam_row_next")
    a.jsge_i(1, FB_HEIGHT, "oam_row_next")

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

    a.lsh64_i(4, 4); a.lsh64_i(3, 1); a.add64_r(4, 3)
    a.ldxdw(5, 10, P_VRAM); a.add64_r(4, 5)
    a.ldxb(6, 4, 0)
    a.ldxb(9, 4, 1)
    a.mov64_r(0, 6); a.or64_r(0, 9)
    a.jeq_i(0, 0, "oam_row_next")

    a.mov64_r(0, 1); a.lsh64_i(0, 5); a.lsh64_i(1, 3); a.add64_r(0, 1)
    a.ldxdw(2, 10, P_FB); a.add64_r(2, 0); a.stxdw(10, P_FB_ROW, 2)
    a.lddw(2, HEAP_BG_RAW); a.add64_r(2, 0); a.stxdw(10, P_RAW_ROW, 2)

    a.mov64_i(8, 0)
    a.label("oam_col_loop")
    a.ldxdw(1, 10, P_SPR_X0); a.add64_r(1, 8)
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
    a.or64_r(4, 5)
    a.jeq_i(4, 0, "oam_col_next")

    a.mov64_r(5, 1); a.rsh64_i(5, 2)
    a.and64_i(1, 3); a.lsh64_i(1, 1)
    a.mov64_i(3, 6); a.sub64_r(3, 1)

    a.jset_i(2, 0x80, "oam_chk_bg_prio")
    a.ja("oam_draw_px")
    a.label("oam_chk_bg_prio")
    a.ldxdw(0, 10, P_RAW_ROW); a.add64_r(0, 5); a.ldxb(0, 0, 0)
    a.rsh64_r(0, 3); a.and64_i(0, 3)
    a.jne_i(0, 0, "oam_col_next")

    a.label("oam_draw_px")
    a.ldxdw(2, 10, P_SPR_PAL)
    a.lsh64_i(4, 1); a.rsh64_r(2, 4); a.and64_i(2, 3)
    a.lsh64_r(2, 3)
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

    # Out-of-line slow-path fetch stubs
    for lbl_slow, lbl_cont, dst in slow8_stubs:
        a.label(lbl_slow)
        a.call_rel("fn_fetch8_slow")
        if dst != 0:
            a.mov64_r(dst, 0)
        a.ja(lbl_cont)
    for lbl_slow, lbl_cont, dst in slow16_stubs:
        a.label(lbl_slow)
        a.call_rel("fn_fetch16_slow")
        if dst != 0:
            a.mov64_r(dst, 0)
        a.ja(lbl_cont)

    return a.build_elf()


def main():
    out_dir = Path(__file__).resolve().parent / "build"
    out_dir.mkdir(parents=True, exist_ok=True)
    elf = build_gameboy_elf()
    out_path = out_dir / "gameboy.so"
    out_path.write_bytes(elf)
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
