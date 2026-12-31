"""Clean Sharp LR35902 (Game Boy DMG) mini-assembler emitting genuine 32 KB .gb ROMs."""
from constants import ROM_SIZE, NINTENDO_LOGO, calc_header_checksum, calc_global_checksum

R8 = {"B": 0, "C": 1, "D": 2, "E": 3, "H": 4, "L": 5, "(HL)": 6, "A": 7}
R16 = {"BC": 0, "DE": 1, "HL": 2, "SP": 3}
R16_AF = {"BC": 0, "DE": 1, "HL": 2, "AF": 3}
CC = {"NZ": 0, "Z": 1, "NC": 2, "C": 3}


class GbAsm:
    """Straight-to-bytes LR35902 assembler targeting a 32 KB MBC0 .gb cartridge."""

    def __init__(self, title: str = "SBPF GAMEBOY"):
        self.rom = bytearray(ROM_SIZE)
        self.pc = 0x0150
        self.labels: dict[str, int] = {}
        self.fixups: list[tuple[int, str, str]] = []  # (addr, kind, label)
        self.title = title

    def org(self, addr: int):
        assert 0 <= addr < ROM_SIZE
        self.pc = addr

    def label(self, name: str):
        assert name not in self.labels, f"Duplicate label {name}"
        self.labels[name] = self.pc

    def emit(self, *bs: int):
        for b in bs:
            self.rom[self.pc] = b & 0xFF
            self.pc += 1

    def emit_bytes(self, data: bytes | bytearray):
        n = len(data)
        self.rom[self.pc : self.pc + n] = data
        self.pc += n

    def emit16(self, val: int | str):
        if isinstance(val, str):
            self.fixups.append((self.pc, "u16", val))
            self.emit(0, 0)
        else:
            self.emit(val & 0xFF, (val >> 8) & 0xFF)

    def emit_rel8(self, target: int | str):
        if isinstance(target, str):
            self.fixups.append((self.pc, "rel8", target))
            self.emit(0)
        else:
            self.emit(target & 0xFF)

    # --- Misc ---
    def nop(self):  self.emit(0x00)
    def halt(self): self.emit(0x76)
    def stop(self): self.emit(0x10, 0x00)
    def di(self):   self.emit(0xF3)
    def ei(self):   self.emit(0xFB)
    def daa(self):  self.emit(0x27)
    def cpl(self):  self.emit(0x2F)
    def scf(self):  self.emit(0x37)
    def ccf(self):  self.emit(0x3F)
    def rlca(self): self.emit(0x07)
    def rrca(self): self.emit(0x0F)
    def rla(self):  self.emit(0x17)
    def rra(self):  self.emit(0x1F)

    # --- 8-bit loads ---
    def ld_r_r(self, dst: str, src: str):
        assert not (dst == "(HL)" and src == "(HL)"), "LD (HL),(HL) is HALT"
        self.emit(0x40 | (R8[dst] << 3) | R8[src])

    def ld_r_d8(self, dst: str, val: int):
        self.emit(0x06 | (R8[dst] << 3), val & 0xFF)

    def ld_a_bc(self):  self.emit(0x0A)
    def ld_a_de(self):  self.emit(0x1A)
    def ld_bc_a(self):  self.emit(0x02)
    def ld_de_a(self):  self.emit(0x12)
    def ldi_hl_a(self): self.emit(0x22)
    def ldi_a_hl(self): self.emit(0x2A)
    def ldd_hl_a(self): self.emit(0x32)
    def ldd_a_hl(self): self.emit(0x3A)

    def ldh_a8_a(self, a8: int): self.emit(0xE0, a8 & 0xFF)
    def ldh_a_a8(self, a8: int): self.emit(0xF0, a8 & 0xFF)
    def ld_c_ind_a(self):        self.emit(0xE2)
    def ld_a_c_ind(self):        self.emit(0xF2)
    def ld_a16_a(self, a16: int | str): self.emit(0xEA); self.emit16(a16)
    def ld_a_a16(self, a16: int | str): self.emit(0xFA); self.emit16(a16)

    # --- 16-bit loads ---
    def ld_rr_d16(self, rr: str, val: int | str):
        self.emit(0x01 | (R16[rr] << 4))
        self.emit16(val)

    def ld_a16_sp(self, a16: int | str):
        self.emit(0x08)
        self.emit16(a16)

    def ld_sp_hl(self):
        self.emit(0xF9)

    def ld_hl_sp_r8(self, r8: int):
        self.emit(0xF8, r8 & 0xFF)

    def push(self, rr: str): self.emit(0xC5 | (R16_AF[rr] << 4))
    def pop(self, rr: str):  self.emit(0xC1 | (R16_AF[rr] << 4))

    # --- 8-bit ALU ---
    def add_a_r(self, r: str): self.emit(0x80 | R8[r])
    def adc_a_r(self, r: str): self.emit(0x88 | R8[r])
    def sub_a_r(self, r: str): self.emit(0x90 | R8[r])
    def sbc_a_r(self, r: str): self.emit(0x98 | R8[r])
    def and_a_r(self, r: str): self.emit(0xA0 | R8[r])
    def xor_a_r(self, r: str): self.emit(0xA8 | R8[r])
    def or_a_r(self, r: str):  self.emit(0xB0 | R8[r])
    def cp_a_r(self, r: str):  self.emit(0xB8 | R8[r])

    def add_a_d8(self, v: int): self.emit(0xC6, v & 0xFF)
    def adc_a_d8(self, v: int): self.emit(0xCE, v & 0xFF)
    def sub_a_d8(self, v: int): self.emit(0xD6, v & 0xFF)
    def sbc_a_d8(self, v: int): self.emit(0xDE, v & 0xFF)
    def and_a_d8(self, v: int): self.emit(0xE6, v & 0xFF)
    def xor_a_d8(self, v: int): self.emit(0xEE, v & 0xFF)
    def or_a_d8(self, v: int):  self.emit(0xF6, v & 0xFF)
    def cp_a_d8(self, v: int):  self.emit(0xFE, v & 0xFF)

    def inc_r(self, r: str): self.emit(0x04 | (R8[r] << 3))
    def dec_r(self, r: str): self.emit(0x05 | (R8[r] << 3))

    # --- 16-bit ALU ---
    def inc_rr(self, rr: str):    self.emit(0x03 | (R16[rr] << 4))
    def dec_rr(self, rr: str):    self.emit(0x0B | (R16[rr] << 4))
    def add_hl_rr(self, rr: str): self.emit(0x09 | (R16[rr] << 4))
    def add_sp_r8(self, r8: int): self.emit(0xE8, r8 & 0xFF)

    # --- CB prefix ---
    def rlc(self, r: str):  self.emit(0xCB, 0x00 | R8[r])
    def rrc(self, r: str):  self.emit(0xCB, 0x08 | R8[r])
    def rl(self, r: str):   self.emit(0xCB, 0x10 | R8[r])
    def rr(self, r: str):   self.emit(0xCB, 0x18 | R8[r])
    def sla(self, r: str):  self.emit(0xCB, 0x20 | R8[r])
    def sra(self, r: str):  self.emit(0xCB, 0x28 | R8[r])
    def swap(self, r: str): self.emit(0xCB, 0x30 | R8[r])
    def srl(self, r: str):  self.emit(0xCB, 0x38 | R8[r])
    def bit(self, b: int, r: str): self.emit(0xCB, 0x40 | ((b & 7) << 3) | R8[r])
    def res(self, b: int, r: str): self.emit(0xCB, 0x80 | ((b & 7) << 3) | R8[r])
    def set(self, b: int, r: str): self.emit(0xCB, 0xC0 | ((b & 7) << 3) | R8[r])

    # --- Jumps, calls, returns ---
    def jp(self, target: int | str): self.emit(0xC3); self.emit16(target)
    def jp_cc(self, cc: str, target: int | str): self.emit(0xC2 | (CC[cc] << 3)); self.emit16(target)
    def jp_hl(self): self.emit(0xE9)

    def jr(self, target: int | str): self.emit(0x18); self.emit_rel8(target)
    def jr_cc(self, cc: str, target: int | str): self.emit(0x20 | (CC[cc] << 3)); self.emit_rel8(target)

    def call(self, target: int | str): self.emit(0xCD); self.emit16(target)
    def call_cc(self, cc: str, target: int | str): self.emit(0xC4 | (CC[cc] << 3)); self.emit16(target)

    def ret(self): self.emit(0xC9)
    def ret_cc(self, cc: str): self.emit(0xC0 | (CC[cc] << 3))
    def reti(self): self.emit(0xD9)
    def rst(self, vec: int):
        assert vec in (0x00, 0x08, 0x10, 0x18, 0x20, 0x28, 0x30, 0x38)
        self.emit(0xC7 | vec)

    def build_rom(self, entry_label: str = "start") -> bytes:
        # Standard entry point at 0x0100: NOP; JP start
        self.rom[0x0100] = 0x00
        self.rom[0x0101] = 0xC3
        entry_addr = self.labels[entry_label]
        self.rom[0x0102] = entry_addr & 0xFF
        self.rom[0x0103] = (entry_addr >> 8) & 0xFF

        # Official 48-byte Nintendo logo at 0x0104..0x0133
        self.rom[0x0104:0x0134] = NINTENDO_LOGO

        # Cartridge title at 0x0134..0x0143 (16 bytes ASCII padded with 0)
        title_bytes = self.title.encode("ascii")[:15]
        self.rom[0x0134 : 0x0134 + len(title_bytes)] = title_bytes

        # MBC0 (ROM ONLY), 32KB ROM, 0KB RAM
        self.rom[0x0147] = 0x00
        self.rom[0x0148] = 0x00
        self.rom[0x0149] = 0x00

        # Resolve label fixups
        for addr, kind, lbl in self.fixups:
            assert lbl in self.labels, f"Undefined label: {lbl}"
            tgt = self.labels[lbl]
            if kind == "u16":
                self.rom[addr] = tgt & 0xFF
                self.rom[addr + 1] = (tgt >> 8) & 0xFF
            elif kind == "rel8":
                delta = tgt - (addr + 1)
                assert -128 <= delta <= 127, f"JR {lbl} out of range: {delta} at {addr:#x}"
                self.rom[addr] = delta & 0xFF

        # Header checksum (0x014D) and global checksum (0x014E..0x014F big-endian)
        self.rom[0x014D] = calc_header_checksum(self.rom)
        gchk = calc_global_checksum(self.rom)
        self.rom[0x014E] = (gchk >> 8) & 0xFF
        self.rom[0x014F] = gchk & 0xFF

        return bytes(self.rom)


def encode_tile_2bpp(rows: list[str]) -> bytes:
    """Convert an 8x8 ASCII tile ('0'/' ', '1'/'.', '2'/'+', '3'/'#') into 16 bytes of GB 2bpp."""
    assert len(rows) == 8
    cmap = {" ": 0, ".": 0, "0": 0, "1": 1, "-": 1, "2": 2, "+": 2, "3": 3, "#": 3}
    out = bytearray(16)
    for y, row in enumerate(rows):
        assert len(row) == 8, f"Row {y} len {len(row)} != 8: {row!r}"
        lo = 0
        hi = 0
        for x, ch in enumerate(row):
            c = cmap[ch]
            bit = 7 - x
            if c & 1:
                lo |= 1 << bit
            if c & 2:
                hi |= 1 << bit
        out[y * 2] = lo
        out[y * 2 + 1] = hi
    return bytes(out)
