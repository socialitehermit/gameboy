"""Exact reference Sharp LR35902 CPU + 160x144 2bpp Tile/Window/OAM PPU emulator in Python.

100% bit-exact oracle for `build/gameboy.so` (hand-tuned sBPFv3).
"""
import struct
from pathlib import Path
from PIL import Image

from constants import (
    MAGIC_BYTES, MAGIC_U64, MIN_ROM_SIZE, ROM_SIZE, MAX_ROM_SIZE, STATE_SIZE,
    COMPACT_STATE_SIZE, pack_compact_state, unpack_compact_state,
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
    NINTENDO_LOGO, DMG_PALETTE,
    DMG_INIT_AF, DMG_INIT_BC, DMG_INIT_DE, DMG_INIT_HL, DMG_INIT_SP, DMG_INIT_PC,
    DMG_INIT_LCDC, DMG_INIT_STAT, DMG_INIT_BGP, DMG_INIT_OBP0, DMG_INIT_OBP1,
    T_CYCLES_PER_INSN, T_CYCLES_PER_FRAME, DIV_DELTA_VBLANK,
    ERR_BAD_IX, ERR_BAD_ACCT, ERR_BAD_ROM, ERR_UNINIT, ERR_ILLEGAL_OP,
    ILLEGAL_OPCODES, calc_header_checksum,
)

# Register index 0..7 -> offset in StateAcct header (index 6 is (HL))
REG8_OFF = [OFF_B, OFF_C, OFF_D, OFF_E, OFF_H, OFF_L, 0, OFF_A]
REG16_OFF = [OFF_BC, OFF_DE, OFF_HL, OFF_SP]
PUSH16_OFF = [OFF_BC, OFF_DE, OFF_HL, OFF_AF]

TIMER_PERIODS = (1024, 16, 64, 256)


class RefGameBoy:
    """Bit-exact reference model operating directly on (rom: bytearray, state: bytearray)."""

    def __init__(self, rom: bytes | bytearray, rom_pubkey: bytes = b"\x00" * 32, auth_pubkey: bytes | None = None):
        self.rom = bytearray(rom)
        assert len(self.rom) >= MIN_ROM_SIZE
        assert len(rom_pubkey) == 32, "rom_pubkey must be 32 bytes"
        if auth_pubkey is not None:
            assert len(auth_pubkey) == 32, "auth_pubkey must be 32 bytes"
        self.rom_pubkey = bytes(rom_pubkey)
        self.auth_pubkey = bytes(auth_pubkey) if auth_pubkey is not None else None
        self.state = bytearray(STATE_SIZE)

    def _u8(self, off: int) -> int:
        return self.state[off]

    def _s8(self, off: int, v: int):
        self.state[off] = v & 0xFF

    def _u16(self, off: int) -> int:
        return struct.unpack_from("<H", self.state, off)[0]

    def _s16(self, off: int, v: int):
        struct.pack_into("<H", self.state, off, v & 0xFFFF)

    def _u32(self, off: int) -> int:
        return struct.unpack_from("<I", self.state, off)[0]

    def _s32(self, off: int, v: int):
        struct.pack_into("<I", self.state, off, v & 0xFFFFFFFF)

    def _u64(self, off: int) -> int:
        return struct.unpack_from("<Q", self.state, off)[0]

    def _s64(self, off: int, v: int):
        struct.pack_into("<Q", self.state, off, v & 0xFFFFFFFFFFFFFFFF)

    def pack_compact(self, out_size: int = COMPACT_STATE_SIZE) -> bytes:
        """Encode this model's raw StateAcct into Compact Zero-RLE wire format (no FB)."""
        return pack_compact_state(self.state, out_size)

    def load_compact(self, buf: bytes | bytearray):
        """Load Compact Zero-RLE wire bytes into this model's 22,560 B raw state (FB zeroed)."""
        self.state[:] = unpack_compact_state(buf)

    def init(self) -> int:
        n_rom = len(self.rom)
        if (n_rom < MIN_ROM_SIZE or n_rom > MAX_ROM_SIZE
                or (n_rom >= ROM_SIZE and (n_rom & 0x3FFF) != 0)
                or len(self.state) < STATE_SIZE):
            return ERR_BAD_ACCT
        if bytes(self.rom[0x0104:0x0134]) != NINTENDO_LOGO:
            return ERR_BAD_ROM
        if calc_header_checksum(self.rom) != self.rom[0x014D]:
            return ERR_BAD_ROM

        self.state[:STATE_SIZE] = b"\x00" * STATE_SIZE
        self.state[OFF_MAGIC : OFF_MAGIC + 8] = MAGIC_BYTES
        self.state[OFF_ROM_PUBKEY : OFF_ROM_PUBKEY + 32] = self.rom_pubkey
        if self.auth_pubkey is not None:
            self.state[OFF_AUTH_16 : OFF_AUTH_16 + 16] = self.auth_pubkey[:16]
        self._s16(OFF_AF, DMG_INIT_AF)
        self._s16(OFF_BC, DMG_INIT_BC)
        self._s16(OFF_DE, DMG_INIT_DE)
        self._s16(OFF_HL, DMG_INIT_HL)
        self._s16(OFF_SP, DMG_INIT_SP)
        self._s16(OFF_PC, DMG_INIT_PC)
        self._s8(OFF_JOYP_SEL, 0x30)
        self._s8(OFF_LCDC, DMG_INIT_LCDC)
        self._s8(OFF_STAT, DMG_INIT_STAT)
        self._s8(OFF_BGP, DMG_INIT_BGP)
        self._s8(OFF_OBP0, DMG_INIT_OBP0)
        self._s8(OFF_OBP1, DMG_INIT_OBP1)
        self._s8(OFF_ROM_BANK, 1)
        self._s8(OFF_KEY1, 0)
        self._s8(OFF_INITIALIZED, 1)
        return 0

    def read8(self, addr: int, executed: int = 0) -> int:
        addr &= 0xFFFF
        if addr < 0x8000:
            if addr < 0x4000:
                return self.rom[addr] if addr < len(self.rom) else 0
            if len(self.rom) <= 0x4000:
                return 0
            num_banks = max(1, len(self.rom) >> 14)
            bank = self.state[OFF_ROM_BANK] % num_banks
            off = (bank << 14) + (addr - 0x4000)
            return self.rom[off] if off < len(self.rom) else 0
        if addr < 0xA000:
            return self.state[OFF_VRAM + (addr - 0x8000)]
        if addr < 0xC000:
            return 0xFF
        if addr < 0xE000:
            return self.state[OFF_WRAM + (addr - 0xC000)]
        if addr < 0xFE00:
            return self.state[OFF_WRAM + (addr - 0xE000)]
        if addr < 0xFEA0:
            return self.state[OFF_OAM + (addr - 0xFE00)]
        if addr < 0xFF00:
            return 0x00
        self.state[OFF_LOOP_READ] = 1
        if addr < 0xFF80:
            return self._read_io(addr, executed)
        if addr < 0xFFFF:
            return self.state[OFF_HRAM + (addr - 0xFF80)]
        return self.state[OFF_IE]

    def write8(self, addr: int, val: int):
        addr &= 0xFFFF
        self.state[OFF_LOOP_WRITE] = 1
        val &= 0xFF
        if addr < 0x8000:
            if 0x2000 <= addr < 0x4000 and self.rom[0x0147] in (1, 2, 3):
                num_banks = len(self.rom) >> 14
                if num_banks > 2:
                    b = val & 0x1F
                    if b == 0:
                        b = 1
                    self.state[OFF_ROM_BANK] = b % num_banks
            return
        if addr < 0xA000:
            self.state[OFF_VRAM + (addr - 0x8000)] = val
        elif addr < 0xC000:
            return
        elif addr < 0xE000:
            self.state[OFF_WRAM + (addr - 0xC000)] = val
        elif addr < 0xFE00:
            self.state[OFF_WRAM + (addr - 0xE000)] = val
        elif addr < 0xFEA0:
            self.state[OFF_OAM + (addr - 0xFE00)] = val
        elif addr < 0xFF00:
            return
        elif addr < 0xFF80:
            self._write_io(addr, val)
        elif addr < 0xFFFF:
            self.state[OFF_HRAM + (addr - 0xFF80)] = val
        else:
            self.state[OFF_IE] = val

    def _ly_now(self, executed: int) -> int:
        """Current LY: 0..153 scanning at 456 T-cycles/line (all insns modeled at 4 T).
        Once a HALT fast-forwards to VBlank, LY stays at 144 for the rest of the step."""
        if (self.state[OFF_LCDC] & 0x80) == 0:
            self.state[OFF_LY] = 0
            return 0
        if getattr(self, "_halt_ff", 0):
            return self.state[OFF_LY]
        ly = (executed * 4) // 456
        if ly > 153:
            ly = 153
        self.state[OFF_LY] = ly
        return ly

    def _read_io(self, addr: int, executed: int) -> int:
        if addr == 0xFF00:  # JOYP
            sel = self.state[OFF_JOYP_SEL] & 0x30
            joy = self.state[OFF_JOYP_STATE]
            res = 0xC0 | sel | 0x0F
            if (sel & 0x10) == 0:
                res &= ~(joy & 0x0F)
            if (sel & 0x20) == 0:
                res &= ~((joy >> 4) & 0x0F)
            return res & 0xFF
        if addr == 0xFF04:  # DIV
            div_cnt = (self._u16(OFF_DIV_COUNTER) + executed * T_CYCLES_PER_INSN) & 0xFFFF
            return (div_cnt >> 8) & 0xFF
        if addr == 0xFF05: return self.state[OFF_TIMA]
        if addr == 0xFF06: return self.state[OFF_TMA]
        if addr == 0xFF07: return self.state[OFF_TAC] | 0xF8
        if addr == 0xFF0F: return self.state[OFF_IF] | 0xE0
        if addr == 0xFF40: return self.state[OFF_LCDC]
        if addr == 0xFF41:
            ly = self._ly_now(executed)
            lyc = self.state[OFF_LYC]
            mode = 1 if ly >= 144 else 0
            coinc = 0x04 if ly == lyc else 0
            return (self.state[OFF_STAT] & 0x78) | 0x80 | coinc | mode
        if addr == 0xFF42: return self.state[OFF_SCY]
        if addr == 0xFF43: return self.state[OFF_SCX]
        if addr == 0xFF44: return self._ly_now(executed)
        if addr == 0xFF45: return self.state[OFF_LYC]
        if addr == 0xFF47: return self.state[OFF_BGP]
        if addr == 0xFF48: return self.state[OFF_OBP0]
        if addr == 0xFF49: return self.state[OFF_OBP1]
        if addr == 0xFF4A: return self.state[OFF_WY]
        if addr == 0xFF4B: return self.state[OFF_WX]
        if addr == 0xFF4D:  # GBC KEY1
            if (self.rom[0x0143] & 0x80) != 0:
                return self.state[OFF_KEY1] | 0x7E
            return 0xFF
        return 0xFF

    def _write_io(self, addr: int, val: int):
        if addr == 0xFF00:
            self.state[OFF_JOYP_SEL] = val & 0x30
        elif addr == 0xFF04:
            self.state[OFF_DIV] = 0
            self._s16(OFF_DIV_COUNTER, 0)
        elif addr == 0xFF05: self.state[OFF_TIMA] = val
        elif addr == 0xFF06: self.state[OFF_TMA] = val
        elif addr == 0xFF07: self.state[OFF_TAC] = val & 0x07
        elif addr == 0xFF0F: self.state[OFF_IF] = val & 0x1F
        elif addr == 0xFF40: self.state[OFF_LCDC] = val
        elif addr == 0xFF41: self.state[OFF_STAT] = val & 0x78
        elif addr == 0xFF42: self.state[OFF_SCY] = val
        elif addr == 0xFF43: self.state[OFF_SCX] = val
        elif addr == 0xFF44: pass  # LY read-only
        elif addr == 0xFF45: self.state[OFF_LYC] = val
        elif addr == 0xFF46:  # OAM DMA (160 B from val<<8 -> OAM)
            if val < 0x80:
                src = val << 8
                if src < 0x4000:
                    self.state[OFF_OAM : OFF_OAM + 160] = self.rom[src : src + 160]
                else:
                    num_banks = len(self.rom) >> 14
                    bank = self.state[OFF_ROM_BANK] % num_banks
                    base = (bank << 14) + (src - 0x4000)
                    self.state[OFF_OAM : OFF_OAM + 160] = self.rom[base : base + 160]
            elif val < 0xA0:
                src = OFF_VRAM + ((val - 0x80) << 8)
                self.state[OFF_OAM : OFF_OAM + 160] = self.state[src : src + 160]
            elif val < 0xE0 and val >= 0xC0:
                src = OFF_WRAM + ((val - 0xC0) << 8)
                self.state[OFF_OAM : OFF_OAM + 160] = self.state[src : src + 160]
            elif val >= 0xE0 and val < 0xF2:
                src = OFF_WRAM + ((val - 0xE0) << 8)
                self.state[OFF_OAM : OFF_OAM + 160] = self.state[src : src + 160]
            else:
                self.state[OFF_OAM : OFF_OAM + 160] = b"\xFF" * 160
        elif addr == 0xFF47: self.state[OFF_BGP] = val
        elif addr == 0xFF48: self.state[OFF_OBP0] = val
        elif addr == 0xFF49: self.state[OFF_OBP1] = val
        elif addr == 0xFF4A: self.state[OFF_WY] = val
        elif addr == 0xFF4B: self.state[OFF_WX] = val
        elif addr == 0xFF4D:  # GBC KEY1
            if (self.rom[0x0143] & 0x80) != 0:
                self.state[OFF_KEY1] = (self.state[OFF_KEY1] & 0x80) | (val & 0x01)

    def step_frame(self, joypad_mask: int, max_insns: int, render_ppu: int = 1) -> int:
        if self._u64(OFF_MAGIC) != MAGIC_U64 or self.state[OFF_INITIALIZED] != 1:
            return ERR_UNINIT

        self.state[OFF_JOYP_STATE] = joypad_mask & 0xFF
        self._halt_ff = 0
        if self.state[OFF_LY] >= 144:
            self.state[OFF_LY] = 0

        pc = self._u16(OFF_PC)
        steps_left = max_insns & 0xFFFF
        in_vblank_isr = 0
        vb_fired = 0
        halt_ff = 0
        executed = 0
        loop_tgt = -1
        loop_cnt = 0
        self.state[OFF_LOOP_READ] = 0
        self.state[OFF_LOOP_WRITE] = 0

        # If previously permanently halted with VBlank disabled, skip CPU execution
        if self.state[OFF_HALTED] != 0:
            if (self.state[OFF_IE] & 0x01) == 0:
                steps_left = 0
            else:
                self.state[OFF_HALTED] = 0

        def maybe_vblank(p: int) -> int:
            nonlocal vb_fired, in_vblank_isr, steps_left, executed, loop_tgt, loop_cnt
            if self.state[OFF_EI_DELAY] != 3:
                return p
            # Idle-loop fast-forward: repeated branch to the same target with an IO/HRAM read
            # and no memory write (e.g. LDH A,(n); AND A; JR Z) skips the spin to VBlank.
            lr = self.state[OFF_LOOP_READ]
            lw = self.state[OFF_LOOP_WRITE]
            self.state[OFF_LOOP_READ] = 0
            self.state[OFF_LOOP_WRITE] = 0
            if p == loop_tgt and lr != 0 and lw == 0:
                loop_cnt += 1
            else:
                loop_cnt = 0
            loop_tgt = p
            if (loop_cnt >= 2 and lr != 0 and lw == 0
                    and vb_fired == 0 and executed < 16416 and (self.state[OFF_LCDC] & 0x80) != 0):
                skip = 16416 - executed
                if steps_left >= skip:
                    steps_left -= skip
                    executed = 16416
            if (vb_fired == 0 and executed >= 16416
                    and (self.state[OFF_LCDC] & 0x80) != 0):
                vb_fired = 1
                self.state[OFF_IF] = (self.state[OFF_IF] | 0x01) & 0x1F
                if (self.state[OFF_IE] & 0x01) != 0:
                    self.state[OFF_IME] = 0
                    self.state[OFF_EI_DELAY] = 0
                    self.state[OFF_IF] &= ~0x01
                    in_vblank_isr = 1
                    push16(p)
                    return 0x0040
            return p

        def fetch8() -> int:
            nonlocal pc
            b = self.rom[pc] if pc < 0x4000 else self.read8(pc, executed)
            pc = (pc + 1) & 0xFFFF
            return b

        def fetch16() -> int:
            lo = fetch8()
            hi = fetch8()
            return lo | (hi << 8)

        def push16(v: int):
            lw_save = self.state[OFF_LOOP_WRITE]
            sp = (self._u16(OFF_SP) - 2) & 0xFFFF
            self._s16(OFF_SP, sp)
            self.write8(sp, v & 0xFF)
            self.write8((sp + 1) & 0xFFFF, (v >> 8) & 0xFF)
            self.state[OFF_LOOP_WRITE] = lw_save

        def pop16() -> int:
            sp = self._u16(OFF_SP)
            lo = self.read8(sp, executed)
            hi = self.read8((sp + 1) & 0xFFFF, executed)
            self._s16(OFF_SP, (sp + 2) & 0xFFFF)
            return lo | (hi << 8)

        def get_r8(idx: int) -> int:
            if idx == 6:
                return self.read8(self._u16(OFF_HL), executed)
            return self.state[REG8_OFF[idx]]

        def set_r8(idx: int, v: int):
            v &= 0xFF
            if idx == 6:
                self.write8(self._u16(OFF_HL), v)
            else:
                self.state[REG8_OFF[idx]] = v

        def check_cc(cc: int) -> bool:
            f = self.state[OFF_F]
            if cc == 0: return (f & 0x80) == 0
            if cc == 1: return (f & 0x80) != 0
            if cc == 2: return (f & 0x10) == 0
            return (f & 0x10) != 0

        def do_alu(alu_op: int, x: int):
            a = self.state[OFF_A]
            f = self.state[OFF_F]
            if alu_op == 0:  # ADD
                s = a + x
                res = s & 0xFF
                nf = (0x80 if res == 0 else 0) | (0x20 if ((a & 0xF) + (x & 0xF)) > 0xF else 0) | (0x10 if s > 0xFF else 0)
                self.state[OFF_A] = res
                self.state[OFF_F] = nf
            elif alu_op == 1:  # ADC
                cy = (f >> 4) & 1
                s = a + x + cy
                res = s & 0xFF
                nf = (0x80 if res == 0 else 0) | (0x20 if ((a & 0xF) + (x & 0xF) + cy) > 0xF else 0) | (0x10 if s > 0xFF else 0)
                self.state[OFF_A] = res
                self.state[OFF_F] = nf
            elif alu_op == 2:  # SUB
                d = a - x
                res = d & 0xFF
                nf = 0x40 | (0x80 if res == 0 else 0) | (0x20 if (a & 0xF) < (x & 0xF) else 0) | (0x10 if a < x else 0)
                self.state[OFF_A] = res
                self.state[OFF_F] = nf
            elif alu_op == 3:  # SBC
                cy = (f >> 4) & 1
                d = a - x - cy
                res = d & 0xFF
                nf = 0x40 | (0x80 if res == 0 else 0) | (0x20 if (a & 0xF) < (x & 0xF) + cy else 0) | (0x10 if a < x + cy else 0)
                self.state[OFF_A] = res
                self.state[OFF_F] = nf
            elif alu_op == 4:  # AND
                res = a & x
                self.state[OFF_A] = res
                self.state[OFF_F] = 0xA0 if res == 0 else 0x20
            elif alu_op == 5:  # XOR
                res = a ^ x
                self.state[OFF_A] = res
                self.state[OFF_F] = 0x80 if res == 0 else 0x00
            elif alu_op == 6:  # OR
                res = a | x
                self.state[OFF_A] = res
                self.state[OFF_F] = 0x80 if res == 0 else 0x00
            else:  # CP
                d = a - x
                res = d & 0xFF
                nf = 0x40 | (0x80 if res == 0 else 0) | (0x20 if (a & 0xF) < (x & 0xF) else 0) | (0x10 if a < x else 0)
                self.state[OFF_F] = nf

        while steps_left > 0:
            # EI delay state machine: EI_DELAY 0=IME off, 1/2=EI pending, 3=IME on (IRQ armed)
            ed = self.state[OFF_EI_DELAY]
            if ed != 0 and ed != 3:
                ed -= 1
                if ed == 0:
                    self.state[OFF_IME] = 1
                    self.state[OFF_EI_DELAY] = 3
                else:
                    self.state[OFF_EI_DELAY] = ed

            steps_left -= 1
            executed += 1
            op = fetch8()

            if op in ILLEGAL_OPCODES:
                return ERR_ILLEGAL_OP

            if 0x40 <= op <= 0x7F:
                if op == 0x76:  # HALT
                    edh = self.state[OFF_EI_DELAY]
                    if edh != 0 and edh != 3:
                        self.state[OFF_IME] = 1
                        self.state[OFF_EI_DELAY] = 3
                    if (self.state[OFF_IE] & 0x01) != 0 and in_vblank_isr == 0:
                        self.state[OFF_LY] = 144
                        self.state[OFF_IF] = (self.state[OFF_IF] | 0x01) & 0x1F
                        halt_ff = 1
                        vb_fired = 1
                        self._halt_ff = 1
                        if self.state[OFF_IME] != 0:
                            self.state[OFF_IME] = 0
                            self.state[OFF_EI_DELAY] = 0
                            self.state[OFF_IF] &= ~0x01
                            self.state[OFF_HALTED] = 0
                            push16(pc)
                            pc = 0x0040
                            in_vblank_isr = 1
                        else:
                            self.state[OFF_HALTED] = 0
                            break
                    else:
                        self.state[OFF_HALTED] = 1
                        break
                else:
                    set_r8((op >> 3) & 7, get_r8(op & 7))
            elif 0x80 <= op <= 0xBF:
                do_alu((op >> 3) & 7, get_r8(op & 7))
            elif op < 0x40:
                lo3 = op & 7
                if lo3 == 4:  # INC r
                    idx = (op >> 3) & 7
                    v = get_r8(idx)
                    res = (v + 1) & 0xFF
                    set_r8(idx, res)
                    f = (self.state[OFF_F] & 0x10) | (0x80 if res == 0 else 0) | (0x20 if (v & 0xF) == 0xF else 0)
                    self.state[OFF_F] = f
                elif lo3 == 5:  # DEC r
                    idx = (op >> 3) & 7
                    v = get_r8(idx)
                    res = (v - 1) & 0xFF
                    set_r8(idx, res)
                    f = (self.state[OFF_F] & 0x10) | 0x40 | (0x80 if res == 0 else 0) | (0x20 if (v & 0xF) == 0 else 0)
                    self.state[OFF_F] = f
                elif lo3 == 6:  # LD r, d8
                    set_r8((op >> 3) & 7, fetch8())
                elif lo3 == 1:
                    rr_off = REG16_OFF[(op >> 4) & 3]
                    if (op & 0x08) == 0:  # LD rr, d16
                        self._s16(rr_off, fetch16())
                    else:  # ADD HL, rr
                        hl = self._u16(OFF_HL)
                        rr = self._u16(rr_off)
                        s = hl + rr
                        self._s16(OFF_HL, s & 0xFFFF)
                        f = (self.state[OFF_F] & 0x80) | (0x20 if ((hl & 0xFFF) + (rr & 0xFFF)) > 0xFFF else 0) | (0x10 if s > 0xFFFF else 0)
                        self.state[OFF_F] = f
                elif lo3 == 2:
                    if op == 0x02:
                        self.write8(self._u16(OFF_BC), self.state[OFF_A])
                    elif op == 0x12:
                        self.write8(self._u16(OFF_DE), self.state[OFF_A])
                    elif op == 0x22:
                        hl = self._u16(OFF_HL)
                        self.write8(hl, self.state[OFF_A])
                        self._s16(OFF_HL, (hl + 1) & 0xFFFF)
                    elif op == 0x32:
                        hl = self._u16(OFF_HL)
                        self.write8(hl, self.state[OFF_A])
                        self._s16(OFF_HL, (hl - 1) & 0xFFFF)
                    elif op == 0x0A:
                        self.state[OFF_A] = self.read8(self._u16(OFF_BC), executed)
                    elif op == 0x1A:
                        self.state[OFF_A] = self.read8(self._u16(OFF_DE), executed)
                    elif op == 0x2A:
                        hl = self._u16(OFF_HL)
                        self.state[OFF_A] = self.read8(hl, executed)
                        self._s16(OFF_HL, (hl + 1) & 0xFFFF)
                    elif op == 0x3A:
                        hl = self._u16(OFF_HL)
                        self.state[OFF_A] = self.read8(hl, executed)
                        self._s16(OFF_HL, (hl - 1) & 0xFFFF)
                elif lo3 == 3:
                    rr_off = REG16_OFF[(op >> 4) & 3]
                    if (op & 0x08) == 0:
                        self._s16(rr_off, (self._u16(rr_off) + 1) & 0xFFFF)
                    else:
                        self._s16(rr_off, (self._u16(rr_off) - 1) & 0xFFFF)
                elif lo3 == 0:
                    if op == 0x00:  # NOP
                        pass
                    elif op == 0x08:  # LD (a16), SP
                        a16 = fetch16()
                        sp = self._u16(OFF_SP)
                        self.write8(a16, sp & 0xFF)
                        self.write8((a16 + 1) & 0xFFFF, (sp >> 8) & 0xFF)
                    elif op == 0x10:  # STOP
                        if (self.state[OFF_KEY1] & 1) != 0:
                            self.state[OFF_KEY1] = (self.state[OFF_KEY1] ^ 0x80) & 0x80
                        fetch8()
                    elif op == 0x18:  # JR r8
                        u = fetch8()
                        s8 = u - 256 if u >= 128 else u
                        pc = maybe_vblank((pc + s8) & 0xFFFF)
                    else:  # JR cc, r8 (0x20, 0x28, 0x30, 0x38)
                        u = fetch8()
                        if check_cc((op >> 3) & 3):
                            s8 = u - 256 if u >= 128 else u
                            pc = maybe_vblank((pc + s8) & 0xFFFF)
                else:  # lo3 == 7
                    if op == 0x07:  # RLCA
                        a = self.state[OFF_A]
                        c = a >> 7
                        self.state[OFF_A] = ((a << 1) | c) & 0xFF
                        self.state[OFF_F] = c << 4
                    elif op == 0x0F:  # RRCA
                        a = self.state[OFF_A]
                        c = a & 1
                        self.state[OFF_A] = ((a >> 1) | (c << 7)) & 0xFF
                        self.state[OFF_F] = c << 4
                    elif op == 0x17:  # RLA
                        a = self.state[OFF_A]
                        old_c = (self.state[OFF_F] >> 4) & 1
                        c = a >> 7
                        self.state[OFF_A] = ((a << 1) | old_c) & 0xFF
                        self.state[OFF_F] = c << 4
                    elif op == 0x1F:  # RRA
                        a = self.state[OFF_A]
                        old_c = (self.state[OFF_F] >> 4) & 1
                        c = a & 1
                        self.state[OFF_A] = ((a >> 1) | (old_c << 7)) & 0xFF
                        self.state[OFF_F] = c << 4
                    elif op == 0x27:  # DAA
                        a = self.state[OFF_A]
                        f = self.state[OFF_F]
                        if (f & 0x40) == 0:
                            if (f & 0x10) or a > 0x99:
                                a = (a + 0x60) & 0xFF
                                f |= 0x10
                            if (f & 0x20) or (a & 0x0F) > 0x09:
                                a = (a + 0x06) & 0xFF
                        else:
                            if f & 0x10:
                                a = (a - 0x60) & 0xFF
                            if f & 0x20:
                                a = (a - 0x06) & 0xFF
                        self.state[OFF_A] = a & 0xFF
                        self.state[OFF_F] = (f & 0x50) | (0x80 if (a & 0xFF) == 0 else 0)
                    elif op == 0x2F:  # CPL
                        self.state[OFF_A] ^= 0xFF
                        self.state[OFF_F] = (self.state[OFF_F] & 0x90) | 0x60
                    elif op == 0x37:  # SCF
                        self.state[OFF_F] = (self.state[OFF_F] & 0x80) | 0x10
                    elif op == 0x3F:  # CCF
                        self.state[OFF_F] = (self.state[OFF_F] & 0x90) ^ 0x10
            else:  # 0xC0..0xFF
                lo3 = op & 7
                if lo3 == 6:  # ALU A, d8
                    do_alu((op >> 3) & 7, fetch8())
                elif lo3 == 7:  # RST
                    push16(pc)
                    pc = op & 0x38
                elif lo3 == 5:
                    if op == 0xCD:  # CALL a16
                        a16 = fetch16()
                        push16(pc)
                        pc = a16
                    else:  # PUSH rr
                        push16(self._u16(PUSH16_OFF[(op >> 4) & 3]))
                elif lo3 == 1:
                    if (op & 0x0F) == 1:  # POP rr
                        v = pop16()
                        rr_i = (op >> 4) & 3
                        if rr_i == 3:
                            v &= 0xFFF0  # low 4 bits of F always 0!
                        self._s16(PUSH16_OFF[rr_i], v)
                    elif op == 0xC9:  # RET
                        pc = pop16()
                    elif op == 0xD9:  # RETI
                        pc = pop16()
                        self.state[OFF_IME] = 1
                        self.state[OFF_EI_DELAY] = 3
                        if in_vblank_isr != 0:
                            break
                    elif op == 0xE9:  # JP (HL)
                        pc = self._u16(OFF_HL)
                    elif op == 0xF9:  # LD SP, HL
                        self._s16(OFF_SP, self._u16(OFF_HL))
                elif lo3 == 0:
                    if op < 0xE0:  # RET cc
                        if check_cc((op >> 3) & 3):
                            pc = pop16()
                    elif op == 0xE0:  # LDH (a8), A
                        self.write8(0xFF00 | fetch8(), self.state[OFF_A])
                    elif op == 0xF0:  # LDH A, (a8)
                        self.state[OFF_A] = self.read8(0xFF00 | fetch8(), executed)
                    elif op in (0xE8, 0xF8):  # ADD SP, r8 / LD HL, SP+r8
                        u = fetch8()
                        s8 = u - 256 if u >= 128 else u
                        sp = self._u16(OFF_SP)
                        res = (sp + s8) & 0xFFFF
                        nf = (0x20 if ((sp & 0xF) + (u & 0xF)) > 0xF else 0) | (0x10 if ((sp & 0xFF) + u) > 0xFF else 0)
                        self.state[OFF_F] = nf
                        if op == 0xE8:
                            self._s16(OFF_SP, res)
                        else:
                            self._s16(OFF_HL, res)
                elif lo3 == 2:
                    if op < 0xE0:  # JP cc, a16
                        a16 = fetch16()
                        if check_cc((op >> 3) & 3):
                            pc = maybe_vblank(a16)
                    elif op == 0xE2:
                        self.write8(0xFF00 | self.state[OFF_C], self.state[OFF_A])
                    elif op == 0xF2:
                        self.state[OFF_A] = self.read8(0xFF00 | self.state[OFF_C], executed)
                    elif op == 0xEA:
                        self.write8(fetch16(), self.state[OFF_A])
                    elif op == 0xFA:
                        self.state[OFF_A] = self.read8(fetch16(), executed)
                elif lo3 == 3:
                    if op == 0xC3:
                        pc = maybe_vblank(fetch16())
                    elif op == 0xF3:
                        self.state[OFF_IME] = 0
                        self.state[OFF_EI_DELAY] = 0
                    elif op == 0xFB:
                        self.state[OFF_EI_DELAY] = 2
                    elif op == 0xCB:
                        cb = fetch8()
                        ridx = cb & 7
                        v = get_r8(ridx)
                        grp = cb >> 6
                        sub = (cb >> 3) & 7
                        if grp == 0:
                            if sub == 0:  # RLC
                                c = v >> 7; res = ((v << 1) | c) & 0xFF
                                nf = (0x80 if res == 0 else 0) | (c << 4)
                            elif sub == 1:  # RRC
                                c = v & 1; res = ((v >> 1) | (c << 7)) & 0xFF
                                nf = (0x80 if res == 0 else 0) | (c << 4)
                            elif sub == 2:  # RL
                                oc = (self.state[OFF_F] >> 4) & 1; c = v >> 7; res = ((v << 1) | oc) & 0xFF
                                nf = (0x80 if res == 0 else 0) | (c << 4)
                            elif sub == 3:  # RR
                                oc = (self.state[OFF_F] >> 4) & 1; c = v & 1; res = ((v >> 1) | (oc << 7)) & 0xFF
                                nf = (0x80 if res == 0 else 0) | (c << 4)
                            elif sub == 4:  # SLA
                                c = v >> 7; res = (v << 1) & 0xFF
                                nf = (0x80 if res == 0 else 0) | (c << 4)
                            elif sub == 5:  # SRA
                                c = v & 1; res = (v >> 1) | (v & 0x80)
                                nf = (0x80 if res == 0 else 0) | (c << 4)
                            elif sub == 6:  # SWAP
                                res = ((v & 0x0F) << 4) | (v >> 4)
                                nf = 0x80 if res == 0 else 0
                            else:  # SRL
                                c = v & 1; res = v >> 1
                                nf = (0x80 if res == 0 else 0) | (c << 4)
                            set_r8(ridx, res)
                            self.state[OFF_F] = nf
                        elif grp == 1:  # BIT b, r
                            z = 0x80 if ((v >> sub) & 1) == 0 else 0
                            self.state[OFF_F] = (self.state[OFF_F] & 0x10) | 0x20 | z
                        elif grp == 2:  # RES b, r
                            set_r8(ridx, v & ~(1 << sub))
                        else:  # SET b, r
                            set_r8(ridx, v | (1 << sub))
                elif lo3 == 4:  # CALL cc, a16
                    a16 = fetch16()
                    if check_cc((op >> 3) & 3):
                        push16(pc)
                        pc = a16

        # Persist PC & counters
        self._s16(OFF_PC, pc)
        delta_t = executed * T_CYCLES_PER_INSN + (T_CYCLES_PER_FRAME if halt_ff else 0)
        self._s64(OFF_FRAME_COUNT, self._u64(OFF_FRAME_COUNT) + 1)
        self._s64(OFF_TOTAL_INSNS, self._u64(OFF_TOTAL_INSNS) + executed)
        self._s64(OFF_TOTAL_CYCLES, self._u64(OFF_TOTAL_CYCLES) + delta_t)
        self._s32(OFF_LAST_INSNS, executed)
        self.state[OFF_LAST_HALT_FF] = halt_ff

        # Update DIV
        div_cnt = (self._u16(OFF_DIV_COUNTER) + executed * T_CYCLES_PER_INSN + (DIV_DELTA_VBLANK if halt_ff else 0)) & 0xFFFF
        self._s16(OFF_DIV_COUNTER, div_cnt)
        self.state[OFF_DIV] = (div_cnt >> 8) & 0xFF

        if halt_ff == 0:
            self._ly_now(executed)

        # Update TIMA if timer enabled (TAC bit 2)
        tac = self.state[OFF_TAC]
        if tac & 0x04:
            period = TIMER_PERIODS[tac & 3]
            acc = self._u16(OFF_TIMA_COUNTER) + delta_t
            ticks = acc // period
            self._s16(OFF_TIMA_COUNTER, acc % period)
            if ticks > 0:
                rem = self.state[OFF_TIMA] + ticks
                if rem < 256:
                    self.state[OFF_TIMA] = rem
                else:
                    self.state[OFF_IF] = (self.state[OFF_IF] | 0x04) & 0x1F
                    tma = self.state[OFF_TMA]
                    span = 256 - tma
                    self.state[OFF_TIMA] = (tma + ((rem - 256) % span)) & 0xFF

        if render_ppu != 0:
            self.render_ppu()

        return 0

    def render_ppu(self):
        lcdc = self.state[OFF_LCDC]
        if (lcdc & 0x80) == 0:
            self.state[OFF_FB : OFF_FB + FB_SIZE] = b"\x00" * FB_SIZE
            return

        vram = memoryview(self.state)[OFF_VRAM : OFF_VRAM + 8192]
        bgp = self.state[OFF_BGP]
        bgp_map = [(bgp >> (c * 2)) & 3 for c in range(4)]

        # Raw 2-bit BG/Window color buffer (for accurate OAM BG-priority bit 7)
        bg_raw = bytearray(FB_WIDTH * FB_HEIGHT)
        fb = bytearray(FB_SIZE)

        tile_xor = 0 if (lcdc & 0x10) else 0x80
        tile_base = 0 if (lcdc & 0x10) else 0x0800

        if lcdc & 0x01:
            bg_map = 0x1C00 if (lcdc & 0x08) else 0x1800
            scy = self.state[OFF_SCY]
            scx = self.state[OFF_SCX]
            for y in range(FB_HEIGHT):
                sy = (y + scy) & 0xFF
                tile_row = (sy >> 3) * 32
                fine_y2 = (sy & 7) * 2
                fb_row = y * FB_STRIDE
                raw_row = y * FB_WIDTH
                for x in range(FB_WIDTH):
                    sx = (x + scx) & 0xFF
                    tid = vram[bg_map + tile_row + (sx >> 3)]
                    toff = tile_base + ((tid ^ tile_xor) << 4) + fine_y2
                    bit = 7 - (sx & 7)
                    cid = ((vram[toff] >> bit) & 1) | (((vram[toff + 1] >> bit) & 1) << 1)
                    bg_raw[raw_row + x] = cid
                    shade = bgp_map[cid]
                    fb[fb_row + (x >> 2)] |= shade << (6 - 2 * (x & 3))

            # Window layer (LCDC bit 5)
            if lcdc & 0x20:
                wy = self.state[OFF_WY]
                wx = self.state[OFF_WX]
                if wy < FB_HEIGHT and wx <= 166:
                    win_map = 0x1C00 if (lcdc & 0x40) else 0x1800
                    wx0 = wx - 7
                    x_start = max(0, wx0)
                    for y in range(wy, FB_HEIGHT):
                        win_y = y - wy
                        tile_row = (win_y >> 3) * 32
                        fine_y2 = (win_y & 7) * 2
                        fb_row = y * FB_STRIDE
                        raw_row = y * FB_WIDTH
                        for x in range(x_start, FB_WIDTH):
                            win_x = x - wx0
                            tid = vram[win_map + tile_row + (win_x >> 3)]
                            toff = tile_base + ((tid ^ tile_xor) << 4) + fine_y2
                            bit = 7 - (win_x & 7)
                            cid = ((vram[toff] >> bit) & 1) | (((vram[toff + 1] >> bit) & 1) << 1)
                            bg_raw[raw_row + x] = cid
                            shade = bgp_map[cid]
                            b_idx = fb_row + (x >> 2)
                            shift = 6 - 2 * (x & 3)
                            fb[b_idx] = (fb[b_idx] & ~(3 << shift)) | (shade << shift)

        # OAM Sprites (LCDC bit 1)
        if lcdc & 0x02:
            oam = memoryview(self.state)[OFF_OAM : OFF_OAM + 160]
            obp0 = self.state[OFF_OBP0]
            obp1 = self.state[OFF_OBP1]
            sprite_h = 16 if (lcdc & 0x04) else 8
            for i in range(39, -1, -1):
                sy = oam[i * 4]
                sx = oam[i * 4 + 1]
                if sy == 0 or sy >= 160 or sx == 0 or sx >= 168:
                    continue
                tile = oam[i * 4 + 2]
                attr = oam[i * 4 + 3]
                y0 = sy - 16
                x0 = sx - 8
                pal = obp1 if (attr & 0x10) else obp0
                xflip = (attr & 0x20) != 0
                yflip = (attr & 0x40) != 0
                bg_prio = (attr & 0x80) != 0
                for row in range(sprite_h):
                    py = y0 + row
                    if py < 0 or py >= FB_HEIGHT:
                        continue
                    trow = (sprite_h - 1 - row) if yflip else row
                    if sprite_h == 16:
                        tidx = (tile & 0xFE) + (1 if trow >= 8 else 0)
                        trow &= 7
                    else:
                        tidx = tile
                    toff = (tidx << 4) + (trow << 1)
                    lo = vram[toff]
                    hi = vram[toff + 1]
                    if (lo | hi) == 0:
                        continue
                    fb_row = py * FB_STRIDE
                    raw_row = py * FB_WIDTH
                    for col in range(8):
                        px = x0 + col
                        if px < 0 or px >= FB_WIDTH:
                            continue
                        bit = col if xflip else (7 - col)
                        cid = ((lo >> bit) & 1) | (((hi >> bit) & 1) << 1)
                        if cid == 0:
                            continue
                        if bg_prio and bg_raw[raw_row + px] != 0:
                            continue
                        shade = (pal >> (cid * 2)) & 3
                        b_idx = fb_row + (px >> 2)
                        shift = 6 - 2 * (px & 3)
                        fb[b_idx] = (fb[b_idx] & ~(3 << shift)) | (shade << shift)

        self.state[OFF_FB : OFF_FB + FB_SIZE] = fb


def unpack_fb_pixels(fb_bytes: bytes | bytearray) -> list[int]:
    """Unpack 5,760 B packed 2bpp FB -> 23,040 shade indices (0..3)."""
    assert len(fb_bytes) == FB_SIZE
    out = []
    for b in fb_bytes:
        out.append((b >> 6) & 3)
        out.append((b >> 4) & 3)
        out.append((b >> 2) & 3)
        out.append(b & 3)
    return out


def fb_to_dmg_image(fb_bytes: bytes | bytearray, scale: int = 3) -> Image.Image:
    """Render 5,760 B packed 2bpp FB into an authentic DMG olive-green RGB PIL Image."""
    img = Image.new("RGB", (FB_WIDTH, FB_HEIGHT))
    px = img.load()
    for y in range(FB_HEIGHT):
        row_off = y * FB_STRIDE
        for bx in range(FB_STRIDE):
            b = fb_bytes[row_off + bx]
            x0 = bx * 4
            px[x0,     y] = DMG_PALETTE[(b >> 6) & 3]
            px[x0 + 1, y] = DMG_PALETTE[(b >> 4) & 3]
            px[x0 + 2, y] = DMG_PALETTE[(b >> 2) & 3]
            px[x0 + 3, y] = DMG_PALETTE[b & 3]
    if scale != 1:
        img = img.resize((FB_WIDTH * scale, FB_HEIGHT * scale), Image.NEAREST)
    return img


def save_dmg_png(fb_bytes: bytes | bytearray, path: str | Path, scale: int = 3):
    fb_to_dmg_image(fb_bytes, scale=scale).save(path)


def save_dmg_gif(frames_fb: list[bytes | bytearray], path: str | Path, scale: int = 3, duration_ms: int = 100):
    imgs = [fb_to_dmg_image(f, scale=scale) for f in frames_fb]
    imgs[0].save(path, save_all=True, append_images=imgs[1:], duration=duration_ms, loop=0)
