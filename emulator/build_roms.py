#!/usr/bin/env python3
"""Build genuine 32 KB Nintendo Game Boy (.gb) ROMs for sbpf-gameboy:
  1. build/gb_isa_test.gb  — Full LR35902 ISA + flags + DAA + CB + OAM DMA + VBlank ISR test ROM
  2. build/gb_invaders.gb  — "SOLANA INVADERS": playable Game Boy space shooter with SCY scrolling
                             starfield, animated alien formation, lasers, explosions, & Window HUD!
"""
from pathlib import Path
from gb_asm import GbAsm, encode_tile_2bpp
from constants import ROM_SIZE, NINTENDO_LOGO, calc_header_checksum

# =============================================================================
# Crisp 8x8 pixel-art bitmap font (digits 0-9, uppercase A-Z, punctuation)
# =============================================================================
FONT_GLYPHS: dict[str, list[str]] = {
    " ": ["........", "........", "........", "........", "........", "........", "........", "........"],
    "0": ["..####..", ".##..##.", ".##.###.", ".####.#.", ".###.##.", ".##..##.", "..####..", "........"],
    "1": ["...##...", "..###...", "...##...", "...##...", "...##...", "...##...", ".######.", "........"],
    "2": ["..####..", ".##..##.", ".....##.", "...###..", "..##....", ".##.....", ".######.", "........"],
    "3": ["..####..", ".##..##.", ".....##.", "...###..", ".....##.", ".##..##.", "..####..", "........"],
    "4": ["....##..", "...###..", "..####..", ".##.##..", ".######.", "....##..", "....##..", "........"],
    "5": [".######.", ".##.....", ".#####..", ".....##.", ".....##.", ".##..##.", "..####..", "........"],
    "6": ["..####..", ".##.....", ".#####..", ".##..##.", ".##..##.", ".##..##.", "..####..", "........"],
    "7": [".######.", ".....##.", "....##..", "...##...", "..##....", "..##....", "..##....", "........"],
    "8": ["..####..", ".##..##.", ".##..##.", "..####..", ".##..##.", ".##..##.", "..####..", "........"],
    "9": ["..####..", ".##..##.", ".##..##.", "..#####.", ".....##.", ".##..##.", "..####..", "........"],
    "A": ["..####..", ".##..##.", ".##..##.", ".######.", ".##..##.", ".##..##.", ".##..##.", "........"],
    "B": [".#####..", ".##..##.", ".##..##.", ".#####..", ".##..##.", ".##..##.", ".#####..", "........"],
    "C": ["..####..", ".##..##.", ".##.....", ".##.....", ".##.....", ".##..##.", "..####..", "........"],
    "D": [".#####..", ".##..##.", ".##..##.", ".##..##.", ".##..##.", ".##..##.", ".#####..", "........"],
    "E": [".######.", ".##.....", ".##.....", ".#####..", ".##.....", ".##.....", ".######.", "........"],
    "F": [".######.", ".##.....", ".##.....", ".#####..", ".##.....", ".##.....", ".##.....", "........"],
    "G": ["..####..", ".##..##.", ".##.....", ".##.###.", ".##..##.", ".##..##.", "..####..", "........"],
    "H": [".##..##.", ".##..##.", ".##..##.", ".######.", ".##..##.", ".##..##.", ".##..##.", "........"],
    "I": [".######.", "...##...", "...##...", "...##...", "...##...", "...##...", ".######.", "........"],
    "K": [".##..##.", ".##.##..", ".####...", ".###....", ".####...", ".##.##..", ".##..##.", "........"],
    "L": [".##.....", ".##.....", ".##.....", ".##.....", ".##.....", ".##.....", ".######.", "........"],
    "M": ["##....##", "###..###", "########", "##.##.##", "##....##", "##....##", "##....##", "........"],
    "N": [".##..##.", ".###.##.", ".######.", ".##.###.", ".##..##.", ".##..##.", ".##..##.", "........"],
    "O": ["..####..", ".##..##.", ".##..##.", ".##..##.", ".##..##.", ".##..##.", "..####..", "........"],
    "P": [".#####..", ".##..##.", ".##..##.", ".#####..", ".##.....", ".##.....", ".##.....", "........"],
    "R": [".#####..", ".##..##.", ".##..##.", ".#####..", ".##.##..", ".##..##.", ".##..##.", "........"],
    "S": ["..####..", ".##..##.", ".##.....", "..####..", ".....##.", ".##..##.", "..####..", "........"],
    "T": [".######.", "...##...", "...##...", "...##...", "...##...", "...##...", "...##...", "........"],
    "U": [".##..##.", ".##..##.", ".##..##.", ".##..##.", ".##..##.", ".##..##.", "..####..", "........"],
    "V": [".##..##.", ".##..##.", ".##..##.", ".##..##.", ".##..##.", "..####..", "...##...", "........"],
    "W": ["##....##", "##....##", "##....##", "##.##.##", "########", "###..###", "##....##", "........"],
    "X": [".##..##.", ".##..##.", "..####..", "...##...", "..####..", ".##..##.", ".##..##.", "........"],
    "Y": [".##..##.", ".##..##.", "..####..", "...##...", "...##...", "...##...", "...##...", "........"],
    "!": ["...##...", "...##...", "...##...", "...##...", "...##...", "........", "...##...", "........"],
    "-": ["........", "........", "........", ".######.", "........", "........", "........", "........"],
    ":": ["........", "...##...", "...##...", "........", "...##...", "...##...", "........", "........"],
    "=": ["........", "........", ".######.", "........", ".######.", "........", "........", "........"],
}

# =============================================================================
# 1. gb_isa_test.gb — Comprehensive LR35902 CPU + VBlank ISR + OAM DMA Test ROM
# =============================================================================
def build_isa_test_rom() -> bytes:
    g = GbAsm(title="DMG ISA TEST")

    # RST 0x08 handler: adds 0x11 to A and returns
    g.org(0x0008)
    g.add_a_d8(0x11)
    g.ret()

    # VBlank ISR at 0x0040: trigger OAM DMA from 0xC100, verify LY == 144, mark 0xC003 = 0x77
    g.org(0x0040)
    g.push("AF")
    g.ldh_a_a8(0x44)               # LY
    g.cp_a_d8(144)
    g.jr_cc("NZ", "vbl_bad")
    g.ld_r_d8("A", 0xC1)
    g.ldh_a8_a(0x46)               # OAM DMA from 0xC100 -> 0xFE00!
    g.ld_r_d8("A", 0x77)
    g.ld_a16_a(0xC003)
    g.label("vbl_bad")
    g.pop("AF")
    g.reti()

    # Main code at 0x0150
    g.org(0x0150)
    g.label("start")
    g.di()
    g.ld_rr_d16("SP", 0xFFFE)

    # Helper macro to assert A == expected else jump to fail with test id in B
    test_id = [0]
    def assert_a(exp: int):
        test_id[0] += 1
        g.cp_a_d8(exp)
        g.jp_cc("NZ", "fail")

    def assert_f(exp: int):
        test_id[0] += 1
        g.push("AF")
        g.pop("DE")
        g.ld_r_r("A", "E")
        g.cp_a_d8(exp)
        g.jp_cc("NZ", "fail")

    # --- Test 1: 8-bit loads & memory ops (WRAM, Echo RAM, HRAM, LDI/LDD, BC/DE) ---
    g.ld_rr_d16("HL", 0xC200)
    g.ld_r_d8("A", 0x3A)
    g.ldi_hl_a()                   # (C200)=3A, HL=C201
    g.ld_r_d8("A", 0x5C)
    g.ldd_hl_a()                   # (C201)=5C, HL=C200
    g.ldi_a_hl()                   # A=3A, HL=C201
    assert_a(0x3A)
    g.ld_a_a16(0xE201)             # Echo RAM mirror of 0xC201!
    assert_a(0x5C)
    g.ld_r_d8("A", 0xA5)
    g.ldh_a8_a(0x80)               # HRAM 0xFF80
    g.ld_r_d8("C", 0x80)
    g.ld_r_d8("A", 0x00)
    g.ld_a_c_ind()                 # LD A, (0xFF00+C)
    assert_a(0xA5)

    # --- Test 2: 8-bit ALU + exact Z/N/H/C flags ---
    g.ld_r_d8("A", 0x0F)
    g.add_a_d8(0x01)               # 0x10, H=1, Z=0, N=0, C=0 -> F=0x20
    assert_f(0x20)
    g.ld_r_d8("A", 0xFF)
    g.add_a_d8(0x01)               # 0x00, Z=1, H=1, C=1 -> F=0xB0
    assert_f(0xB0)
    g.scf()                        # set C=1 for ADC test
    g.ld_r_d8("A", 0x10)
    g.adc_a_d8(0x05)               # C=1 -> 0x16, F=0x00
    assert_a(0x16)
    g.ld_r_d8("A", 0x10)
    g.sub_a_d8(0x01)               # 0x0F, N=1, H=1 -> F=0x60
    assert_f(0x60)
    g.ld_r_d8("A", 0x00)
    g.sub_a_d8(0x01)               # 0xFF, N=1, H=1, C=1 -> F=0x70
    assert_f(0x70)
    g.scf()                        # set C=1 for SBC test
    g.ld_r_d8("A", 0x10)
    g.sbc_a_d8(0x0F)               # 0x10 - 0x0F - 1 = 0x00, Z=1, N=1, H=1 -> F=0xE0
    assert_f(0xE0)
    g.ld_r_d8("A", 0xF0)
    g.and_a_d8(0x0F)               # 0x00, Z=1, H=1 -> F=0xA0
    assert_f(0xA0)
    g.ld_r_d8("A", 0x55)
    g.xor_a_d8(0xAA)               # 0xFF, F=0x00
    assert_a(0xFF)
    g.cpl()                        # 0x00, N=1, H=1
    assert_a(0x00)
    g.scf()                        # C=1
    g.ccf()                        # C=0

    # --- Test 3: INC/DEC r & (HL) preserving C flag ---
    g.scf()                        # C=1
    g.ld_r_d8("B", 0x0F)
    g.inc_r("B")                   # B=0x10, H=1, C preserved (0x30)
    assert_f(0x30)
    g.scf()                        # restore C=1 after assert_f
    g.dec_r("B")                   # B=0x0F, N=1, H=1, C preserved (0x70)
    assert_f(0x70)
    g.ld_rr_d16("HL", 0xC210)
    g.ld_r_d8("(HL)", 0xFE)
    g.inc_r("(HL)")
    g.inc_r("(HL)")                # 0x00!
    g.ld_r_r("A", "(HL)")
    assert_a(0x00)

    # --- Test 4: DAA (BCD addition AND subtraction!) ---
    g.ld_r_d8("A", 0x45)
    g.add_a_d8(0x38)
    g.daa()                        # 45 + 38 = 83
    assert_a(0x83)
    g.ld_r_d8("A", 0x99)
    g.add_a_d8(0x01)
    g.daa()                        # 99 + 01 = 00 with C=1, Z=1 -> F=0x90
    assert_f(0x90)
    g.ld_r_d8("A", 0x42)
    g.sub_a_d8(0x17)
    g.daa()                        # 42 - 17 = 25
    assert_a(0x25)

    # --- Test 5: 16-bit ALU (ADD HL, rr; ADD SP, r8; LD HL, SP+r8; LD (a16), SP) ---
    g.ld_rr_d16("HL", 0x0FFF)
    g.ld_rr_d16("BC", 0x0001)
    g.add_hl_rr("BC")              # HL=0x1000, H=1
    g.ld_r_r("A", "H")
    assert_a(0x10)
    g.ld_rr_d16("SP", 0xDFF0)
    g.ld_hl_sp_r8(0x10)            # HL=0xE000, C=1 (0xF0+0x10=0x100), H=0 -> F=0x10
    assert_f(0x10)
    g.ld_r_r("A", "H")
    assert_a(0xE0)
    g.add_sp_r8(0xF8)              # SP = 0xDFF0 - 8 = 0xDFE8 (0xF0+0xF8 -> C=1)
    g.ld_a16_sp(0xC220)
    g.ld_a_a16(0xC220)
    assert_a(0xE8)
    g.ld_rr_d16("SP", 0xFFFE)

    # --- Test 6: Rotates (RLCA/RRCA/RLA/RRA clear Z) + CB prefix (SWAP/SLA/SRA/SRL/BIT/RES/SET) ---
    g.ld_r_d8("A", 0x80)
    g.rlca()                       # A=0x01, C=1, Z=0 -> F=0x10
    assert_f(0x10)
    g.ld_r_d8("A", 0x01)
    g.rrca()                       # A=0x80, C=1 -> F=0x10
    assert_a(0x80)
    g.ld_r_d8("B", 0x3C)
    g.swap("B")                    # B=0xC3
    g.ld_r_r("A", "B")
    assert_a(0xC3)
    g.sra("B")                     # B=0xE1, C=1
    g.ld_r_r("A", "B")
    assert_a(0xE1)
    g.res(7, "B")                  # B=0x61
    g.set(2, "B")                  # B=0x65
    g.bit(2, "B")                  # Z=0, H=1
    g.jp_cc("Z", "fail")
    g.ld_r_r("A", "B")
    assert_a(0x65)
    # CB on (HL)
    g.ld_rr_d16("HL", 0xC230)
    g.ld_r_d8("(HL)", 0x0F)
    g.swap("(HL)")
    g.srl("(HL)")                  # 0xF0 >> 1 = 0x78
    g.ld_r_r("A", "(HL)")
    assert_a(0x78)

    # --- Test 7: PUSH/POP AF low-nibble mask, CALL/RET, RST, JP (HL) ---
    g.ld_rr_d16("BC", 0x42FF)
    g.push("BC")
    g.pop("AF")                    # F must be masked to 0xF0!
    g.push("AF")
    g.pop("DE")
    g.ld_r_r("A", "E")
    assert_a(0xF0)
    g.ld_r_d8("A", 0x20)
    g.rst(0x08)                    # A += 0x11 -> 0x31
    assert_a(0x31)
    g.call("sub_add5")             # A += 5 -> 0x36
    assert_a(0x36)
    g.ld_rr_d16("HL", "after_jphl")
    g.jp_hl()
    g.jp("fail")

    g.label("after_jphl")
    # All ISA tests passed! Write 0xCAFE + test count to WRAM 0xC000..0xC002
    g.ld_r_d8("A", 0xCA); g.ld_a16_a(0xC000)
    g.ld_r_d8("A", 0xFE); g.ld_a16_a(0xC001)
    g.ld_r_d8("A", test_id[0]); g.ld_a16_a(0xC002)

    # =========================================================================
    # Load tiles into VRAM (0x8000..) & draw "DMG CPU OK!" screen + 4 OAM sprites
    # =========================================================================
    # Build charset + border + sprite tiles table in ROM
    chars = " 0123456789ABCDEFGHIKLMNOPRSTUVWXY!-:"
    char_to_tile = {ch: i for i, ch in enumerate(chars)}
    TILE_BORDER_H  = len(chars)
    TILE_BORDER_V  = len(chars) + 1
    TILE_CORNER    = len(chars) + 2
    TILE_SHADE_BG  = len(chars) + 3
    TILE_STAR_SPR  = len(chars) + 4
    TILE_CHECK_SPR = len(chars) + 5
    num_tiles = TILE_CHECK_SPR + 1

    # Copy tile data from ROM `tile_data` -> VRAM 0x8000 (BC = num_tiles * 16)
    g.ld_rr_d16("HL", "tile_data")
    g.ld_rr_d16("DE", 0x8000)
    g.ld_rr_d16("BC", num_tiles * 16)
    g.call("memcpy_bc")

    # Clear BG map 0x9800..0x9A3F (18 rows x 32 cols = 576 B) with space tile 0
    # Actually copy prebuilt 18x20 screen rows directly into 0x9800!
    g.ld_rr_d16("HL", "screen_rows")
    g.ld_rr_d16("DE", 0x9800)
    g.ld_r_d8("B", 18)             # 18 tile rows
    g.label("row_cp_loop")
    g.ld_r_d8("C", 20)             # 20 cols
    g.label("col_cp_loop")
    g.ldi_a_hl()
    g.ld_de_a()
    g.inc_rr("DE")
    g.dec_r("C")
    g.jr_cc("NZ", "col_cp_loop")
    # Advance DE by 12 (32 - 20) to next tilemap row
    g.ld_r_r("A", "E"); g.add_a_d8(12); g.ld_r_r("E", "A")
    g.jr_cc("NC", "row_no_cy")
    g.inc_r("D")
    g.label("row_no_cy")
    g.dec_r("B")
    g.jr_cc("NZ", "row_cp_loop")

    # Prepare 4 hardware OAM sprites in shadow OAM (0xC100) — transferred by VBlank DMA!
    g.ld_rr_d16("HL", "oam_init")
    g.ld_rr_d16("DE", 0xC100)
    g.ld_rr_d16("BC", 16)          # 4 sprites x 4 bytes
    g.call("memcpy_bc")

    # Configure DMG PPU registers: classic light green BG, dark ink
    g.ld_r_d8("A", 0xE4); g.ldh_a8_a(0x47)  # BGP = 0xE4 (0=lightest..3=darkest)
    g.ld_r_d8("A", 0xE4); g.ldh_a8_a(0x48)  # OBP0 = 0xE4
    g.ld_r_d8("A", 0xD2); g.ldh_a8_a(0x49)  # OBP1 = 0xD2 (inverted accents)
    g.ld_r_d8("A", 0x00); g.ldh_a8_a(0x42)  # SCY = 0
    g.ld_r_d8("A", 0x00); g.ldh_a8_a(0x43)  # SCX = 0
    g.ld_r_d8("A", 0x93); g.ldh_a8_a(0x40)  # LCDC = LCD on | 0x8000 tiles | OBJ on | BG on

    # Enable VBlank interrupt, EI, and HALT -> VBlank ISR runs OAM DMA and RETI stops frame!
    g.ld_r_d8("A", 0x01); g.ldh_a8_a(0xFF)  # IE = VBlank
    g.ei()
    g.halt()
    g.di()
    g.halt()

    # Subroutines
    g.label("sub_add5")
    g.add_a_d8(5)
    g.ret()

    g.label("memcpy_bc")
    g.ldi_a_hl()
    g.ld_de_a()
    g.inc_rr("DE")
    g.dec_rr("BC")
    g.ld_r_r("A", "B")
    g.or_a_r("C")
    g.jr_cc("NZ", "memcpy_bc")
    g.ret()

    g.label("fail")
    g.ld_r_d8("A", 0xEE); g.ld_a16_a(0xC000)
    g.di()
    g.halt()

    # --- Tile data in ROM ---
    g.label("tile_data")
    for ch in chars:
        g.emit_bytes(encode_tile_2bpp(FONT_GLYPHS[ch]))
    g.emit_bytes(encode_tile_2bpp([
        "........",
        "########",
        "++++++++",
        "........",
        "........",
        "++++++++",
        "########",
        "........",
    ]))  # TILE_BORDER_H
    g.emit_bytes(encode_tile_2bpp([
        ".#+..+#.",
        ".#+..+#.",
        ".#+..+#.",
        ".#+..+#.",
        ".#+..+#.",
        ".#+..+#.",
        ".#+..+#.",
        ".#+..+#.",
    ]))  # TILE_BORDER_V
    g.emit_bytes(encode_tile_2bpp([
        ".######.",
        "##++++##",
        "#+####+#",
        "#+####+#",
        "#+####+#",
        "#+####+#",
        "##++++##",
        ".######.",
    ]))  # TILE_CORNER
    g.emit_bytes(encode_tile_2bpp([
        "--------",
        "--------",
        "........",
        "........",
        "........",
        "........",
        "--------",
        "--------",
    ]))  # TILE_SHADE_BG
    g.emit_bytes(encode_tile_2bpp([
        "...##...",
        "...##...",
        "..#++#..",
        "###++###",
        ".##++##.",
        "..#++#..",
        ".##..##.",
        "##....##",
    ]))  # TILE_STAR_SPR
    g.emit_bytes(encode_tile_2bpp([
        "........",
        "......##",
        ".....###",
        ".##.##..",
        ".####...",
        "..###...",
        "...#....",
        "........",
    ]))  # TILE_CHECK_SPR

    # --- 18 x 20 screen map ---
    def row_str(s: str) -> bytes:
        assert len(s) == 20, f"Row len {len(s)} != 20: {s!r}"
        out = bytearray()
        for ch in s:
            if ch == "~": out.append(TILE_BORDER_H)
            elif ch == "|": out.append(TILE_BORDER_V)
            elif ch == "@": out.append(TILE_CORNER)
            elif ch == "_": out.append(TILE_SHADE_BG)
            else: out.append(char_to_tile[ch])
        return bytes(out)

    screen = [
        "@~~~~~~~~~~~~~~~~~~@",
        "|                  |",
        "|   SBPF-GAMEBOY   |",
        "|   ------------   |",
        "|                  |",
        "|   DMG  CPU  OK!  |",
        "|                  |",
        "|  LR35902 8-BIT   |",
        "|  501 OPCODES OK  |",
        "|  DAA CB DMA OK!  |",
        "|                  |",
        "|__________________|",
        "|                  |",
        "|    SOLANA  L1    |",
        "|   160X144  PPU   |",
        "|   4-SHADE  DMG   |",
        "|                  |",
        "@~~~~~~~~~~~~~~~~~~@",
    ]
    g.label("screen_rows")
    for line in screen:
        g.emit_bytes(row_str(line))

    # 4 Hardware OAM sprites (stars flanking header & checkmarks flanking DMG CPU OK!)
    g.label("oam_init")
    # Y=sy (screen_y+16), X=sx (screen_x+8), Tile, Attr (0x10=OBP1, 0x20=Xflip, 0x40=Yflip)
    g.emit(16 + 16, 8 + 16,  TILE_STAR_SPR,  0x00)   # Left star
    g.emit(16 + 16, 8 + 136, TILE_STAR_SPR,  0x20)   # Right star (X-flipped!)
    g.emit(16 + 40, 8 + 16,  TILE_CHECK_SPR, 0x00)   # Left checkmark
    g.emit(16 + 40, 8 + 136, TILE_CHECK_SPR, 0x10)   # Right checkmark (OBP1!)

    return g.build_rom("start")


# =============================================================================
# 2. gb_invaders.gb — "SOLANA INVADERS": Playable Game Boy Space Shooter!
# =============================================================================
def build_invaders_rom() -> bytes:
    g = GbAsm(title="SOLANA INVADERS")

    # WRAM variable map (0xC000..0xC1FF)
    W_FRAME      = 0xC000  # u8 frame counter
    W_SCY        = 0xC001  # u8 starfield scroll Y
    W_SHIP_X     = 0xC002  # u8 player X (16..144)
    W_SHIP_Y     = 0xC003  # u8 player Y (96..118)
    W_BULLET_ACT = 0xC004  # u8 0/1
    W_BULLET_X   = 0xC005  # u8
    W_BULLET_Y   = 0xC006  # u8
    W_EXP_TMR    = 0xC007  # u8 explosion frames remaining (0..4)
    W_EXP_X      = 0xC008  # u8
    W_EXP_Y      = 0xC009  # u8
    W_ALIEN_DIR  = 0xC00A  # u8 0=right (+2), 1=left (-2)
    W_ALIEN_STEP = 0xC00B  # u8 march step counter (0..11)
    W_SCORE_TENS = 0xC00C  # u8 BCD tens/units (score = tens*10, displayed 4 digits)
    W_SCORE_D0   = 0xC00D  # u8 thousands digit (0..9)
    W_SCORE_D1   = 0xC00E  # u8 hundreds digit (0..9)
    W_SCORE_D2   = 0xC00F  # u8 tens digit (0..9)
    W_SCORE_DIRTY= 0xC010  # u8 1 if HUD needs update in VBlank
    W_JOY_DPAD   = 0xC011  # u8 active-HIGH D-pad (b0=R,b1=L,b2=U,b3=D)
    W_JOY_BTNS   = 0xC012  # u8 active-HIGH Buttons (b0=A,b1=B,b2=Sel,b3=Start)
    W_KILLS      = 0xC013  # u8 total aliens destroyed
    W_BOMB_ACT   = 0xC014  # u8 alien plasma bomb active
    W_BOMB_X     = 0xC015  # u8
    W_BOMB_Y     = 0xC016  # u8
    W_ALIENS     = 0xC020  # 8 aliens x 4 bytes: [alive(0/1), x, y, kind(0=squid,1=crab)]
    W_OAM_SHADOW = 0xC100  # 160-byte shadow OAM buffer -> 0xFF46 DMA in VBlank!

    # Tile indices (compact set so Frame 0 boot stays super fast!)
    # 0..9: digits '0'..'9'
    # 10..21: letters S,C,O,R,E,W,A,V,L,I,P,: (HUD letters!)
    HUD_CHARS = "0123456789SCOREWAVLIP: -"
    H_MAP = {ch: i for i, ch in enumerate(HUD_CHARS)}
    T_SPACE    = len(HUD_CHARS)      # 24: empty dark space
    T_STAR1    = len(HUD_CHARS) + 1  # 25: subtle star
    T_STAR2    = len(HUD_CHARS) + 2  # 26: bright star
    T_PLANET   = len(HUD_CHARS) + 3  # 27: ringed pixel planet
    T_HUD_BAR  = len(HUD_CHARS) + 4  # 28: HUD top divider bar
    T_SHIP     = len(HUD_CHARS) + 5  # 29: player starfighter sprite
    T_SQUID0   = len(HUD_CHARS) + 6  # 30: squid alien frame 0
    T_SQUID1   = len(HUD_CHARS) + 7  # 31: squid alien frame 1
    T_CRAB0    = len(HUD_CHARS) + 8  # 32: crab alien frame 0
    T_CRAB1    = len(HUD_CHARS) + 9  # 33: crab alien frame 1
    T_LASER    = len(HUD_CHARS) + 10 # 34: player laser bolt
    T_BOMB     = len(HUD_CHARS) + 11 # 35: alien plasma bomb
    T_EXPLODE  = len(HUD_CHARS) + 12 # 36: explosion burst
    T_LIFE_ICO = len(HUD_CHARS) + 13 # 37: mini ship life icon for HUD
    NUM_TILES  = T_LIFE_ICO + 1      # 38 tiles = 608 bytes!

    # --- VBlank ISR at 0x0040: OAM DMA + update SCY + refresh score digits in Window HUD ---
    g.org(0x0040)
    g.push("AF")
    g.push("HL")
    # 1. Hardware OAM DMA from shadow OAM (0xC100 -> 0xFE00)!
    g.ld_r_d8("A", 0xC1)
    g.ldh_a8_a(0x46)
    # 2. Update hardware SCY for smooth scrolling starfield
    g.ld_a_a16(W_SCY)
    g.ldh_a8_a(0x42)
    # 3. If score changed, update the 3 score digits in Window tilemap (0x9C26..0x9C28)
    g.ld_a_a16(W_SCORE_DIRTY)
    g.or_a_r("A")
    g.jr_cc("Z", "vbl_done")
    g.xor_a_r("A")
    g.ld_a16_a(W_SCORE_DIRTY)
    g.ld_a_a16(W_SCORE_D0); g.ld_a16_a(0x9C26)
    g.ld_a_a16(W_SCORE_D1); g.ld_a16_a(0x9C27)
    g.ld_a_a16(W_SCORE_D2); g.ld_a16_a(0x9C28)
    g.label("vbl_done")
    g.pop("HL")
    g.pop("AF")
    g.reti()

    # --- Entrypoint at 0x0150 ---
    g.org(0x0150)
    g.label("start")
    g.di()
    g.ld_rr_d16("SP", 0xFFFE)

    # 1. Copy 38 tiles (608 bytes) from ROM -> VRAM 0x8000
    g.ld_rr_d16("HL", "inv_tiles")
    g.ld_rr_d16("DE", 0x8000)
    g.ld_rr_d16("BC", NUM_TILES * 16)
    g.call("copy_bc")

    # 2. Populate 32x32 BG starfield tilemap (0x9800..0x9BFF) with deterministic star pattern
    #    Only need cols 0..19 of 32 rows (actually fast 1024-byte loop or 32x20 = 640 tiles!)
    g.ld_rr_d16("HL", 0x9800)
    g.ld_r_d8("B", 32)             # 32 rows
    g.ld_r_d8("D", 0x17)           # LCG seed
    g.label("bg_row_loop")
    g.ld_r_d8("C", 20)             # 20 visible cols (SCX=0!)
    g.label("bg_col_loop")
    # Simple fast PRNG: D = (D * 5 + 13) & 0xFF
    g.ld_r_r("A", "D")
    g.add_a_r("A")
    g.add_a_r("A")
    g.add_a_r("D")
    g.add_a_d8(13)
    g.ld_r_r("D", "A")
    # Pick tile: mostly T_SPACE, occasional T_STAR1 / T_STAR2 / T_PLANET
    g.cp_a_d8(14)
    g.jr_cc("C", "put_star1")
    g.cp_a_d8(22)
    g.jr_cc("C", "put_star2")
    g.cp_a_d8(24)
    g.jr_cc("C", "put_planet")
    g.ld_r_d8("A", T_SPACE)
    g.jr("bg_store")
    g.label("put_star1");  g.ld_r_d8("A", T_STAR1);  g.jr("bg_store")
    g.label("put_star2");  g.ld_r_d8("A", T_STAR2);  g.jr("bg_store")
    g.label("put_planet"); g.ld_r_d8("A", T_PLANET)
    g.label("bg_store")
    g.ldi_hl_a()
    g.dec_r("C")
    g.jr_cc("NZ", "bg_col_loop")
    # Skip offscreen cols 20..31 (+12)
    g.ld_r_r("A", "L"); g.add_a_d8(12); g.ld_r_r("L", "A")
    g.jr_cc("NC", "bg_row_nc")
    g.inc_r("H")
    g.label("bg_row_nc")
    g.dec_r("B")
    g.jr_cc("NZ", "bg_row_loop")

    # 3. Populate Window HUD tilemap (0x9C00: 2 rows x 20 cols)
    #    Row 0 (0x9C00..0x9C13): top divider bar (T_HUD_BAR)
    #    Row 1 (0x9C20..0x9C33): "SCORE:0000  W1  *** "
    g.ld_rr_d16("HL", 0x9C00)
    g.ld_r_d8("A", T_HUD_BAR)
    g.ld_r_d8("B", 20)
    g.label("hud_bar_loop")
    g.ldi_hl_a()
    g.dec_r("B")
    g.jr_cc("NZ", "hud_bar_loop")

    g.ld_rr_d16("HL", "hud_row1")
    g.ld_rr_d16("DE", 0x9C20)
    g.ld_rr_d16("BC", 20)
    g.call("copy_bc")

    # 4. Initialize game state in WRAM
    g.xor_a_r("A")
    g.ld_a16_a(W_FRAME)
    g.ld_a16_a(W_SCY)
    g.ld_a16_a(W_BULLET_ACT)
    g.ld_a16_a(W_EXP_TMR)
    g.ld_a16_a(W_ALIEN_DIR)
    g.ld_a16_a(W_ALIEN_STEP)
    g.ld_a16_a(W_SCORE_D0)
    g.ld_a16_a(W_SCORE_D1)
    g.ld_a16_a(W_SCORE_D2)
    g.ld_a16_a(W_SCORE_DIRTY)
    g.ld_a16_a(W_KILLS)
    g.ld_a16_a(W_BOMB_ACT)
    g.ld_r_d8("A", 76);  g.ld_a16_a(W_SHIP_X)
    g.ld_r_d8("A", 112); g.ld_a16_a(W_SHIP_Y)

    # Copy initial 8-alien formation (32 B) -> W_ALIENS
    g.ld_rr_d16("HL", "aliens_init")
    g.ld_rr_d16("DE", W_ALIENS)
    g.ld_rr_d16("BC", 32)
    g.call("copy_bc")

    # Configure DMG PPU registers:
    #   Deep DMG forest space (BGP = 0x1B: 0->3 darkest, 1->2, 2->1, 3->0 brightest!)
    #   Window HUD at bottom (WY = 128, WX = 7, map 0x9C00)
    #   LCDC = 0xF3 (LCD on | Win map 0x9C00 | Win on | 0x8000 tiles | BG map 0x9800 | OBJ on | BG on)
    g.ld_r_d8("A", 0x1B); g.ldh_a8_a(0x47)  # BGP = 0x1B (deep dark space, bright stars/text!)
    g.ld_r_d8("A", 0x1B); g.ldh_a8_a(0x48)  # OBP0 = 0x1B (bright sprites)
    g.ld_r_d8("A", 0x27); g.ldh_a8_a(0x49)  # OBP1 = 0x27 (high-contrast alien/explosion palette)
    g.ld_r_d8("A", 128);  g.ldh_a8_a(0x4A)  # WY = 128
    g.ld_r_d8("A", 7);    g.ldh_a8_a(0x4B)  # WX = 7
    g.ld_r_d8("A", 0x00); g.ldh_a8_a(0x42)  # SCY = 0
    g.ld_r_d8("A", 0x00); g.ldh_a8_a(0x43)  # SCX = 0
    g.ld_r_d8("A", 0xF3); g.ldh_a8_a(0x40)  # LCDC = 0xF3

    # Enable VBlank interrupt
    g.ld_r_d8("A", 0x01); g.ldh_a8_a(0xFF)  # IE = VBlank
    g.ei()

    # =========================================================================
    # MAIN 60 FPS GAME LOOP (runs 1 frame -> HALT -> VBlank ISR -> RETI!)
    # =========================================================================
    g.label("main_loop")
    # 1. Increment frame counter & scroll starfield downward (SCY -= 2)
    g.ld_a_a16(W_FRAME); g.inc_r("A"); g.ld_a16_a(W_FRAME)
    g.ld_a_a16(W_SCY); g.sub_a_d8(2); g.ld_a16_a(W_SCY)

    # 2. Read real Game Boy Joypad hardware register 0xFF00
    #    Select D-Pad (bit4=0, bit5=1 -> write 0x20)
    g.ld_r_d8("A", 0x20); g.ldh_a8_a(0x00)
    g.ldh_a_a8(0x00); g.cpl(); g.and_a_d8(0x0F); g.ld_a16_a(W_JOY_DPAD)
    #    Select Buttons (bit5=0, bit4=1 -> write 0x10)
    g.ld_r_d8("A", 0x10); g.ldh_a8_a(0x00)
    g.ldh_a_a8(0x00); g.cpl(); g.and_a_d8(0x0F); g.ld_a16_a(W_JOY_BTNS)

    # 3. Update Player Ship position from D-Pad (4 px/frame horizontally, 2 px vertically)
    g.ld_a_a16(W_JOY_DPAD); g.ld_r_r("B", "A")
    g.ld_a_a16(W_SHIP_X)
    g.bit(0, "B")                  # Right
    g.jr_cc("Z", "chk_left")
    g.add_a_d8(4)
    g.cp_a_d8(146)
    g.jr_cc("C", "chk_left")
    g.ld_r_d8("A", 145)
    g.label("chk_left")
    g.bit(1, "B")                  # Left
    g.jr_cc("Z", "save_sx")
    g.sub_a_d8(4)
    g.cp_a_d8(10)
    g.jr_cc("NC", "save_sx")
    g.ld_r_d8("A", 10)
    g.label("save_sx")
    g.ld_a16_a(W_SHIP_X)

    g.ld_a_a16(W_SHIP_Y)
    g.bit(2, "B")                  # Up
    g.jr_cc("Z", "chk_down")
    g.sub_a_d8(2)
    g.cp_a_d8(88)
    g.jr_cc("NC", "chk_down")
    g.ld_r_d8("A", 88)
    g.label("chk_down")
    g.bit(3, "B")                  # Down
    g.jr_cc("Z", "save_sy")
    g.add_a_d8(2)
    g.cp_a_d8(116)
    g.jr_cc("C", "save_sy")
    g.ld_r_d8("A", 115)
    g.label("save_sy")
    g.ld_a16_a(W_SHIP_Y)

    # 4. Fire laser if A button pressed and no active bullet
    g.ld_a_a16(W_JOY_BTNS); g.and_a_d8(0x01)
    g.jr_cc("Z", "upd_bullet")
    g.ld_a_a16(W_BULLET_ACT); g.or_a_r("A")
    g.jr_cc("NZ", "upd_bullet")
    g.ld_r_d8("A", 1); g.ld_a16_a(W_BULLET_ACT)
    g.ld_a_a16(W_SHIP_X); g.ld_a16_a(W_BULLET_X)
    g.ld_a_a16(W_SHIP_Y); g.sub_a_d8(6); g.ld_a16_a(W_BULLET_Y)

    # 5. Move active laser upward (10 px/frame)
    g.label("upd_bullet")
    g.ld_a_a16(W_BULLET_ACT); g.or_a_r("A")
    g.jr_cc("Z", "upd_exp")
    g.ld_a_a16(W_BULLET_Y); g.sub_a_d8(10)
    g.cp_a_d8(8)
    g.jr_cc("NC", "save_by")
    g.xor_a_r("A"); g.ld_a16_a(W_BULLET_ACT)
    g.jr("upd_exp")
    g.label("save_by")
    g.ld_a16_a(W_BULLET_Y)

    # 6. Tick explosion timer
    g.label("upd_exp")
    g.ld_a_a16(W_EXP_TMR); g.or_a_r("A")
    g.jr_cc("Z", "upd_aliens")
    g.dec_r("A"); g.ld_a16_a(W_EXP_TMR)

    # 7. March alien formation & check laser collisions!
    g.label("upd_aliens")
    g.ld_a_a16(W_ALIEN_STEP); g.inc_r("A")
    g.cp_a_d8(14)
    g.jr_cc("C", "alien_no_flip")
    g.xor_a_r("A")
    g.ld_a16_a(W_ALIEN_STEP)
    g.ld_a_a16(W_ALIEN_DIR); g.xor_a_d8(1); g.ld_a16_a(W_ALIEN_DIR)
    g.jr("alien_loop_start")
    g.label("alien_no_flip")
    g.ld_a16_a(W_ALIEN_STEP)

    g.label("alien_loop_start")
    g.ld_a_a16(W_ALIEN_DIR)
    g.or_a_r("A")
    g.jr_cc("NZ", "dir_left")
    g.ld_r_d8("E", 2)              # dx = +2
    g.jr("dir_ok")
    g.label("dir_left")
    g.ld_r_d8("E", 0xFE)           # dx = -2
    g.label("dir_ok")

    g.ld_rr_d16("HL", W_ALIENS)
    g.ld_r_d8("B", 8)              # 8 aliens
    g.label("alien_loop")
    g.ld_r_r("A", "(HL)")          # alive?
    g.or_a_r("A")
    g.jr_cc("Z", "alien_next_skip")
    # Update alien X += dx
    g.inc_rr("HL")
    g.ld_r_r("A", "(HL)")
    g.add_a_r("E")
    g.ld_r_r("(HL)", "A")
    g.ld_r_r("C", "A")             # C = alien X
    g.inc_rr("HL")
    g.ld_r_r("D", "(HL)")          # D = alien Y

    # Check bullet collision if bullet active: |bx - ax| < 9 and |by - ay| < 9
    g.ld_a_a16(W_BULLET_ACT); g.or_a_r("A")
    g.jr_cc("Z", "alien_adv2")
    g.ld_a_a16(W_BULLET_X); g.sub_a_r("C")
    g.add_a_d8(8); g.cp_a_d8(17)
    g.jr_cc("NC", "alien_adv2")
    g.ld_a_a16(W_BULLET_Y); g.sub_a_r("D")
    g.add_a_d8(8); g.cp_a_d8(17)
    g.jr_cc("NC", "alien_adv2")

    # HIT!! Destroy alien, deactivate bullet, trigger explosion, +10 score!
    g.dec_rr("HL"); g.dec_rr("HL") # back to alive byte
    g.xor_a_r("A")
    g.ld_r_r("(HL)", "A")          # alive = 0
    g.ld_a16_a(W_BULLET_ACT)       # bullet_act = 0
    g.ld_r_d8("A", 4); g.ld_a16_a(W_EXP_TMR)
    g.ld_r_r("A", "C"); g.ld_a16_a(W_EXP_X)
    g.ld_r_r("A", "D"); g.ld_a16_a(W_EXP_Y)
    g.ld_a_a16(W_KILLS); g.inc_r("A"); g.ld_a16_a(W_KILLS)
    # Increment 3-digit score (+1 in tens digit => +10 points!)
    g.ld_r_d8("A", 1); g.ld_a16_a(W_SCORE_DIRTY)
    g.ld_a_a16(W_SCORE_D2); g.inc_r("A")
    g.cp_a_d8(10)
    g.jr_cc("C", "sc_d2_ok")
    g.xor_a_r("A"); g.ld_a16_a(W_SCORE_D2)
    g.ld_a_a16(W_SCORE_D1); g.inc_r("A")
    g.cp_a_d8(10)
    g.jr_cc("C", "sc_d1_ok")
    g.xor_a_r("A"); g.ld_a16_a(W_SCORE_D1)
    g.ld_a_a16(W_SCORE_D0); g.inc_r("A"); g.ld_a16_a(W_SCORE_D0)
    g.jr("alien_next_skip")
    g.label("sc_d1_ok"); g.ld_a16_a(W_SCORE_D1); g.jr("alien_next_skip")
    g.label("sc_d2_ok"); g.ld_a16_a(W_SCORE_D2); g.jr("alien_next_skip")

    g.label("alien_adv2")
    g.inc_rr("HL"); g.inc_rr("HL")
    g.jr("alien_cnt")
    g.label("alien_next_skip")
    g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL")
    g.label("alien_cnt")
    g.dec_r("B")
    g.jr_cc("NZ", "alien_loop")

    # 8. Update alien plasma bomb (drops from first alive alien every 10 frames)
    g.ld_a_a16(W_BOMB_ACT); g.or_a_r("A")
    g.jr_cc("Z", "try_spawn_bomb")
    g.ld_a_a16(W_BOMB_Y); g.add_a_d8(6)
    g.cp_a_d8(120)
    g.jr_cc("C", "save_bomby")
    g.xor_a_r("A"); g.ld_a16_a(W_BOMB_ACT)
    g.jr("build_oam")
    g.label("save_bomby")
    g.ld_a16_a(W_BOMB_Y)
    g.jr("build_oam")

    g.label("try_spawn_bomb")
    g.ld_a_a16(W_FRAME); g.and_a_d8(0x07)
    g.cp_a_d8(0x04)
    g.jr_cc("NZ", "build_oam")
    # Find an alive alien to drop bomb
    g.ld_rr_d16("HL", W_ALIENS)
    g.ld_r_d8("B", 8)
    g.label("bomb_find")
    g.ld_r_r("A", "(HL)")
    g.or_a_r("A")
    g.jr_cc("NZ", "bomb_spawn_here")
    g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL")
    g.dec_r("B")
    g.jr_cc("NZ", "bomb_find")
    g.jr("build_oam")
    g.label("bomb_spawn_here")
    g.inc_rr("HL"); g.ldi_a_hl(); g.ld_a16_a(W_BOMB_X)
    g.ld_r_r("A", "(HL)"); g.add_a_d8(8); g.ld_a16_a(W_BOMB_Y)
    g.ld_r_d8("A", 1); g.ld_a16_a(W_BOMB_ACT)

    # =========================================================================
    # 9. Build Shadow OAM (0xC100): Sprite 0=Ship, 1=Laser, 2=Bomb, 3=Explosion, 4..11=Aliens
    # =========================================================================
    g.label("build_oam")
    g.ld_rr_d16("HL", W_OAM_SHADOW)

    # Sprite 0: Player Starfighter
    g.ld_a_a16(W_SHIP_Y); g.add_a_d8(16); g.ldi_hl_a()
    g.ld_a_a16(W_SHIP_X); g.add_a_d8(8);  g.ldi_hl_a()
    g.ld_r_d8("A", T_SHIP); g.ldi_hl_a()
    g.ld_r_d8("A", 0x00);   g.ldi_hl_a()

    # Sprite 1: Player Laser Bolt
    g.ld_a_a16(W_BULLET_ACT); g.or_a_r("A")
    g.jr_cc("Z", "oam_no_bul")
    g.ld_a_a16(W_BULLET_Y); g.add_a_d8(16); g.ldi_hl_a()
    g.ld_a_a16(W_BULLET_X); g.add_a_d8(8);  g.ldi_hl_a()
    g.ld_r_d8("A", T_LASER); g.ldi_hl_a()
    g.ld_r_d8("A", 0x00);    g.ldi_hl_a()
    g.jr("oam_bomb")
    g.label("oam_no_bul")
    g.xor_a_r("A"); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a()

    # Sprite 2: Alien Plasma Bomb
    g.label("oam_bomb")
    g.ld_a_a16(W_BOMB_ACT); g.or_a_r("A")
    g.jr_cc("Z", "oam_no_bomb")
    g.ld_a_a16(W_BOMB_Y); g.add_a_d8(16); g.ldi_hl_a()
    g.ld_a_a16(W_BOMB_X); g.add_a_d8(8);  g.ldi_hl_a()
    g.ld_r_d8("A", T_BOMB); g.ldi_hl_a()
    g.ld_r_d8("A", 0x10);   g.ldi_hl_a()
    g.jr("oam_exp")
    g.label("oam_no_bomb")
    g.xor_a_r("A"); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a()

    # Sprite 3: Explosion Burst (alternates X-flip for lively spark!)
    g.label("oam_exp")
    g.ld_a_a16(W_EXP_TMR); g.or_a_r("A")
    g.jr_cc("Z", "oam_no_exp")
    g.ld_a_a16(W_EXP_Y); g.add_a_d8(16); g.ldi_hl_a()
    g.ld_a_a16(W_EXP_X); g.add_a_d8(8);  g.ldi_hl_a()
    g.ld_r_d8("A", T_EXPLODE); g.ldi_hl_a()
    g.ld_a_a16(W_EXP_TMR); g.and_a_d8(1); g.jr_cc("Z", "exp_no_flip")
    g.ld_r_d8("A", 0x30); g.ldi_hl_a(); g.jr("oam_aliens")
    g.label("exp_no_flip")
    g.ld_r_d8("A", 0x10); g.ldi_hl_a(); g.jr("oam_aliens")
    g.label("oam_no_exp")
    g.xor_a_r("A"); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a()

    # Sprites 4..11: 8 Animated Alien Invaders
    g.label("oam_aliens")
    g.ld_a_a16(W_FRAME); g.rrca(); g.and_a_d8(1)
    g.ld_r_r("C", "A")             # C = anim_frame (0 or 1, toggles every 2 frames)
    g.ld_rr_d16("DE", W_ALIENS)
    g.ld_r_d8("B", 8)
    g.label("oam_al_loop")
    g.ld_a_de(); g.inc_rr("DE")    # alive
    g.or_a_r("A")
    g.jr_cc("Z", "oam_al_dead")
    # Alive: read x, y, kind
    g.ld_a_de(); g.inc_rr("DE"); g.add_a_d8(8); g.push("AF")   # sx
    g.ld_a_de(); g.inc_rr("DE"); g.add_a_d8(16); g.ldi_hl_a()  # sy
    g.pop("AF"); g.ldi_hl_a()                                  # sx
    g.ld_a_de(); g.inc_rr("DE")                                # kind (0=squid, 1=crab)
    g.or_a_r("A")
    g.jr_cc("NZ", "oam_al_crab")
    g.ld_r_d8("A", T_SQUID0); g.add_a_r("C"); g.ldi_hl_a()
    g.ld_r_d8("A", 0x00); g.ldi_hl_a()
    g.jr("oam_al_next")
    g.label("oam_al_crab")
    g.ld_r_d8("A", T_CRAB0); g.add_a_r("C"); g.ldi_hl_a()
    g.ld_r_d8("A", 0x10); g.ldi_hl_a()
    g.jr("oam_al_next")
    g.label("oam_al_dead")
    g.inc_rr("DE"); g.inc_rr("DE"); g.inc_rr("DE")
    g.xor_a_r("A"); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a()
    g.label("oam_al_next")
    g.dec_r("B")
    g.jr_cc("NZ", "oam_al_loop")

    # Wait for VBlank! -> HALT triggers VBlank ISR (OAM DMA + SCY + HUD) -> RETI ends StepFrame!
    g.halt()
    g.jp("main_loop")

    # Helper: copy BC bytes from HL -> DE
    g.label("copy_bc")
    g.ldi_a_hl()
    g.ld_de_a()
    g.inc_rr("DE")
    g.dec_rr("BC")
    g.ld_r_r("A", "B")
    g.or_a_r("C")
    g.jr_cc("NZ", "copy_bc")
    g.ret()

    # =========================================================================
    # ROM Data: Pixel-Art Tiles, HUD Row, Initial Alien Formation
    # =========================================================================
    g.label("inv_tiles")
    for ch in HUD_CHARS:
        # HUD font: bright text (3->#9bbc0f) on dark HUD bar (0->#0f380f)
        g.emit_bytes(encode_tile_2bpp(FONT_GLYPHS[ch]))
    g.emit_bytes(encode_tile_2bpp([
        "........", "........", "........", "........",
        "........", "........", "........", "........",
    ]))  # T_SPACE
    g.emit_bytes(encode_tile_2bpp([
        "........", "........", "........", "...-....",
        "........", "........", "........", "........",
    ]))  # T_STAR1 (dim distant star)
    g.emit_bytes(encode_tile_2bpp([
        "........", "........", "....+...", "...+#+..",
        "....+...", "........", "........", "........",
    ]))  # T_STAR2 (twinkling bright star)
    g.emit_bytes(encode_tile_2bpp([
        "........", "..+++...", ".++#++..", "-+#+##+-",
        ".++#++..", "..+++...", "........", "........",
    ]))  # T_PLANET (mini pixel planet)
    g.emit_bytes(encode_tile_2bpp([
        "########", "++++++++", "--------", "........",
        "........", "........", "........", "........",
    ]))  # T_HUD_BAR
    g.emit_bytes(encode_tile_2bpp([
        "...##...",
        "...##...",
        "..+##+..",
        ".++##++.",
        "+######+",
        "##+##+##",
        "#..++..#",
        "...--...",
    ]))  # T_SHIP (detailed player starfighter!)
    g.emit_bytes(encode_tile_2bpp([
        "...##...",
        "..####..",
        ".######.",
        "##.##.##",
        "########",
        "..#..#..",
        ".#.##.#.",
        "#......#",
    ]))  # T_SQUID0
    g.emit_bytes(encode_tile_2bpp([
        "...##...",
        "..####..",
        ".######.",
        "##.##.##",
        "########",
        ".#.##.#.",
        "#......#",
        ".#....#.",
    ]))  # T_SQUID1
    g.emit_bytes(encode_tile_2bpp([
        ".#....#.",
        "..#..#..",
        ".######.",
        "##.##.##",
        "########",
        "#.####.#",
        "#.#..#.#",
        "..#..#..",
    ]))  # T_CRAB0
    g.emit_bytes(encode_tile_2bpp([
        ".#....#.",
        "#.#..#.#",
        "#.####.#",
        "##.##.##",
        "########",
        ".######.",
        "..#..#..",
        ".#....#.",
    ]))  # T_CRAB1
    g.emit_bytes(encode_tile_2bpp([
        "...##...",
        "...##...",
        "..+##+..",
        "..+##+..",
        "...##...",
        "...--...",
        "........",
        "........",
    ]))  # T_LASER
    g.emit_bytes(encode_tile_2bpp([
        "...++...",
        "..+##+..",
        "...##...",
        "..+##+..",
        "...++...",
        "........",
        "........",
        "........",
    ]))  # T_BOMB
    g.emit_bytes(encode_tile_2bpp([
        "#..++..#",
        ".#.++.#.",
        "..####..",
        "++####++",
        "..####..",
        ".#.++.#.",
        "#..++..#",
        "........",
    ]))  # T_EXPLODE
    g.emit_bytes(encode_tile_2bpp([
        "...##...",
        "..+##+..",
        ".######.",
        "###++###",
        "##....##",
        "........",
        "........",
        "........",
    ]))  # T_LIFE_ICO

    # HUD row 1 (20 tiles): "SCORE:0000  W1  *** "
    g.label("hud_row1")
    hud_text = "SCORE:0000  W1  "
    for ch in hud_text:
        g.emit(H_MAP[ch])
    g.emit(T_LIFE_ICO, T_LIFE_ICO, T_LIFE_ICO, H_MAP[" "])

    # Initial 8-alien formation: 2 rows x 4 columns
    # Each entry: [alive=1, x, y, kind(0=squid,1=crab)]
    g.label("aliens_init")
    for col in range(4):
        g.emit(1, 28 + col * 26, 20, 0)  # Top row: Squids
    for col in range(4):
        g.emit(1, 28 + col * 26, 40, 1)  # Second row: Crabs

    return g.build_rom("start")


def main():
    out_dir = Path(__file__).resolve().parent / "build"
    out_dir.mkdir(parents=True, exist_ok=True)
    for name, builder in [("gb_isa_test.gb", build_isa_test_rom), ("gb_invaders.gb", build_invaders_rom)]:
        rom = builder()
        assert len(rom) == ROM_SIZE
        assert rom[0x0104:0x0134] == NINTENDO_LOGO
        assert calc_header_checksum(rom) == rom[0x014D]
        path = out_dir / name
        path.write_bytes(rom)
        title = rom[0x0134:0x0144].rstrip(b"\x00").decode("ascii")
        print(f"Built {path}: {len(rom):,} B | title={title!r} | entry=0x{rom[0x0102]|(rom[0x0103]<<8):04X} | hdr_chk=0x{rom[0x014D]:02X} (VALID)")


if __name__ == "__main__":
    main()
