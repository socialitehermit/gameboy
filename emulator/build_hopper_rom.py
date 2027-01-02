#!/usr/bin/env python3
"""Build the genuine 2,048-byte Sharp LR35902 Game Boy ROM "BIT HOPPER" (gb_hopper.gb).

Ports tracework1/GrokBoy's built-in Bit Hopper end-runner cleanly to real 8-bit DMG hardware:
  * 160x144 4-shade DMG LCD, SCX parallax city skyline + moon, Window HUD + ground strip
  * Exported shared WRAM telemetry contract at 0xC000..0xC00A (StateAcct OFF_WRAM + 0..10)
  * Variable-height A/UP jump, 3 rolling pillars, 2 spinning +25 chips, 5-tier speed ramp,
    5-digit score + persistent HI score, title / active / game-over phases
  * Fits inside a 2,048 B MBC0 cartridge image (code + data <= 0x0800)

Usage:
  python3 emulator/build_hopper_rom.py            # build docs/roms/gb_hopper.gb + emulator/build/gb_hopper.gb
  python3 emulator/build_hopper_rom.py --verify   # + SbpfVM/RefGameBoy 400-frame bit-exact trace + CU checks
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "common"))

from gb_asm import GbAsm, encode_tile_2bpp
from constants import (
    NINTENDO_LOGO, calc_header_checksum, calc_global_checksum,
    COMPACT_STATE_SIZE, STATE_SIZE, OFF_FB, OFF_WRAM,
)
from build_roms import FONT_GLYPHS

OUT_PATHS = [ROOT / "docs" / "roms" / "gb_hopper.gb", HERE / "build" / "gb_hopper.gb"]
TRACE_PATH = HERE / "build" / "hopper_trace.json"
ROM_TARGET_BYTES = 2048

# ---------------------------------------------------------------------------
# Shared WRAM telemetry contract (StateAcct OFF_WRAM + 0..15)
# ---------------------------------------------------------------------------
W_MAGIC_B   = 0xC000  # 'B' (0x42) set once on boot after clearing WRAM
W_MAGIC_H   = 0xC001  # 'H' (0x48)
W_PHASE     = 0xC002  # 0=title, 1=active gameplay, 2=game over
W_SUBFRAME  = 0xC003  # 0..5 (+1 score every 6 alive frames)
W_SCORE     = 0xC004  # u32 LE HOP_SCORE
W_CHIPS     = 0xC008  # u16 LE HOP_CHIPS
W_SPEED_LV  = 0xC00A  # u8 1..5 speed tier

# ---------------------------------------------------------------------------
# Internal WRAM state (0xC010+; all inside low WRAM cleared at boot)
# ---------------------------------------------------------------------------
W_FRAME        = 0xC010
W_SPEED_TMR    = 0xC011
W_SPAWN_TMR    = 0xC012
W_RNG          = 0xC013
W_SCROLL_LO    = 0xC014
W_SCX          = 0xC015
W_PXDELTA      = 0xC016
W_TRIG         = 0xC017
W_EDGE         = 0xC018
W_PREV         = 0xC019
W_TMP          = 0xC01A
W_GAMEOVER_TMR = 0xC01B
W_YFP          = 0xC01C  # u16 8.8 robot jump height (0 on ground)
W_VYFP         = 0xC01E  # u16 8.8 robot velocity
W_SCORE_DIG    = 0xC020  # 5 decimal digits: units -> ten-thousands
W_HI_DIG       = 0xC025  # 5 decimal digits HI score (persists across runs)
W_TMP2         = 0xC02A  # OAM builder scratch (pillar top Y)
W_OBS          = 0xC030  # 3 slots x 4 B: [flags, x, height, oam_tiles]
                           # flags: bit0 = pillar active, bit1 = chip active (slots 0..1 only)
W_OAM          = 0xC100  # 56-byte OAM shadow (14 sprites) -> 0xFF46 DMA in VBlank

# Tile indices in VRAM 0x8000 (tile 0 stays blank; tiles 1..37 copied from ROM)
LETTERS = "ABCEGHIKMOPRSTVY"
TILE_OF = {" ": 0}
for i, ch in enumerate("0123456789"):
    TILE_OF[ch] = 1 + i
for i, ch in enumerate(LETTERS):
    TILE_OF[ch] = 11 + i

T_GROUND      = 27
T_SKY_FAR     = 28
T_ROBOT_TOP   = 29
T_ROBOT_LEG0  = 30
T_ROBOT_LEG1  = 31
T_PILLAR_CAP  = 32
T_COIN0       = 33  # 5 px wide
T_COIN1       = 34  # 3 px wide
T_COIN2       = 35  # 1 px wide
NUM_TILES     = 36  # tile indices 0..35; font 1..26 (1bpp ROM), raw 27..35 (2bpp ROM)


def tile_bytes(rows: list[str]) -> bytes:
    return encode_tile_2bpp(rows)


def font_bytes_1bpp(rows: list[str]) -> bytes:
    """8-byte 1bpp glyph bitmap for DMG shade 2 (expanded to lo=0, hi=bitmap in VRAM)."""
    assert len(rows) == 8
    out = bytearray(8)
    for y, row in enumerate(rows):
        assert len(row) == 8
        b = 0
        for x, ch in enumerate(row):
            if ch in "#+123":
                b |= 1 << (7 - x)
        out[y] = b
    return bytes(out)


# ---------------------------------------------------------------------------
# Pixel-art tiles
# ---------------------------------------------------------------------------
GROUND_ROWS = [
    "########",
    "########",
    "########",
    "--##--##",
    "########",
    "########",
    "########",
    "##--##--",
]
SKY_FAR_ROWS = [
    "--------",
    "-----+--",
    "--+--+--",
    "--+--+--",
    "--------",
    "-+--+--+",
    "-+--+--+",
    "--------",
]
SKY_MID_ROWS = [
    "++++++++",
    "+##++##+",
    "+##++##+",
    "++++++++",
    "+##++##+",
    "+##++##+",
    "++++++++",
    "+##++##+",
]
MOON_ROWS = [
    "...---..",
    "..---...",
    ".---....",
    ".---....",
    ".---....",
    "..---...",
    "...---..",
    "........",
]
ROBOT_TOP_ROWS = [
    "..####..",
    ".#----#.",
    ".#-#--#.",
    ".#----#.",
    "..####..",
    ".#++++#.",
    ".##++##.",
    "..####..",
]
ROBOT_LEG0_ROWS = [
    "..#..#..",
    "..#..#..",
    "..#..#..",
    "..#..#..",
    "..#..#..",
    "..#..#..",
    ".##..##.",
    ".##..##.",
]
ROBOT_LEG1_ROWS = [
    "..#..#..",
    "..#..#..",
    "..#..#..",
    ".##...##",
    ".##...##",
    ".#.....#",
    ".#.....#",
    "##....##",
]
PILLAR_CAP_ROWS = [
    "--######",
    "-#######",
    "-#######",
    "-#######",
    "-#######",
    "-#######",
    "-#######",
    "-#######",
]
PILLAR_BODY_ROWS = [
    "-#######",
    "-#++##+#",
    "-#++##+#",
    "-#######",
    "-#++##+#",
    "-#++##+#",
    "-#######",
    "-#++##+#",
]
COIN0_ROWS = [
    "........",
    "..###...",
    ".##+##..",
    ".#+++#..",
    ".#+++#..",
    ".##+##..",
    "..###...",
    "........",
]
COIN1_ROWS = [
    "........",
    "...#....",
    "..###...",
    "..#+#...",
    "..#+#...",
    "..###...",
    "...#....",
    "........",
]
COIN2_ROWS = [
    "........",
    "...#....",
    "...#....",
    "...#....",
    "...#....",
    "...#....",
    "...#....",
    "........",
]


def str_bytes(text: str) -> bytes:
    return bytes(TILE_OF[ch] for ch in text) + b"\xFF"


# ---------------------------------------------------------------------------
# Raw opcode helpers not wrapped by GbAsm
# ---------------------------------------------------------------------------
def ld_hl_mem(g: GbAsm, addr: int):
    """LR35902-safe 16-bit load: HL <- (addr) little-endian (no Z80 LD HL,(nn))."""
    g.ld_a_a16(addr); g.ld_r_r("L", "A")
    g.ld_a_a16(addr + 1); g.ld_r_r("H", "A")


def st_hl_mem(g: GbAsm, addr: int):
    """LR35902-safe 16-bit store: (addr) <- HL little-endian."""
    g.ld_r_r("A", "L"); g.ld_a16_a(addr)
    g.ld_r_r("A", "H"); g.ld_a16_a(addr + 1)


# ---------------------------------------------------------------------------
# ROM builder
# ---------------------------------------------------------------------------
def build_hopper_rom() -> tuple[bytes, dict]:
    g = GbAsm(title="BIT HOPPER")

    # =====================================================================
    # VBlank ISR at 0x0040: OAM DMA from shadow OAM 0xC100 -> 0xFE00
    # =====================================================================
    g.org(0x0040)
    g.push("AF")
    g.ld_r_d8("A", 0xC1)
    g.ldh_a8_a(0x46)
    g.pop("AF")
    g.reti()

    # =====================================================================
    # Entry point at 0x0150
    # =====================================================================
    g.org(0x0150)
    g.label("start")
    g.di()
    g.ld_rr_d16("SP", 0xFFFE)

    # --- Clear WRAM 0xC000..0xC1FF (512 bytes), then latch 'B','H' magic ---
    g.ld_rr_d16("HL", 0xC000)
    g.ld_rr_d16("BC", 0x0200)
    g.label("wram_clear")
    g.xor_a_r("A")
    g.ldi_hl_a()
    g.dec_rr("BC")
    g.ld_r_r("A", "B")
    g.or_a_r("C")
    g.jr_cc("NZ", "wram_clear")
    g.ld_r_d8("A", 0x42)
    g.ld_a16_a(W_MAGIC_B)
    g.ld_r_d8("A", 0x48)
    g.ld_a16_a(W_MAGIC_H)

    # --- Expand 26 1bpp font glyphs -> 2bpp shade-2 tiles at VRAM 0x8010..0x81AF ---
    #     (tile 0 stays blank; saves 208 ROM bytes vs 2bpp glyph tables)
    g.ld_rr_d16("HL", "font_data")
    g.ld_rr_d16("DE", 0x8010)
    g.ld_r_d8("B", 26)
    g.label("font_tile_loop")
    g.ld_r_d8("C", 8)
    g.label("font_row_loop")
    g.ldi_a_hl()                       # bitmap byte, HL++
    g.inc_rr("DE"); g.ld_de_a(); g.dec_rr("DE")
    g.xor_a_r("A"); g.ld_de_a()
    g.inc_rr("DE"); g.inc_rr("DE")     # advance 2 bytes (lo=0, hi=bitmap)
    g.dec_r("C"); g.jr_cc("NZ", "font_row_loop")
    g.dec_r("B"); g.jr_cc("NZ", "font_tile_loop")
    # --- Copy 9 raw 2bpp tiles (144 bytes) -> VRAM 0x81B0..0x823F (DE already 0x81B0) ---
    g.ld_rr_d16("HL", "tile_data")
    g.ld_rr_d16("BC", 9 * 16)
    g.call("copy_bc")

    # --- BG skyline rows 10..14 (32 cols each), alternating far / mid building tiles ---
    g.ld_rr_d16("HL", 0x9940)  # 0x9800 + 10*32
    g.ld_r_d8("B", 5)
    g.ld_r_d8("A", T_SKY_FAR)
    g.label("sky_row")
    g.ld_r_d8("C", 32)
    g.label("sky_col")
    g.ldi_hl_a()
    g.dec_r("C")
    g.jr_cc("NZ", "sky_col")
    g.dec_r("B")
    g.jr_cc("NZ", "sky_row")

    # --- Window map 0x9C00: row 0 ground strip, row 1 HUD text, row 2 blank ---
    g.ld_rr_d16("HL", 0x9C00)
    g.ld_r_d8("B", 20)
    g.ld_r_d8("A", T_GROUND)
    g.label("win_ground")
    g.ldi_hl_a()
    g.dec_r("B")
    g.jr_cc("NZ", "win_ground")
    g.ld_rr_d16("HL", 0x9C20)
    g.ld_rr_d16("DE", "str_hud")
    g.call("draw_str")

    # --- DMG palette + LCDC + Window at bottom (WY=120, WX=7) ---
    g.ld_r_d8("A", 0xE4); g.ldh_a8_a(0x47)  # BGP: 0->0 lightest sky, 3->3 darkest ink
    g.ld_r_d8("A", 0xE4); g.ldh_a8_a(0x48)  # OBP0: color 0 transparent, 1/2/3 -> 1/2/3
    g.ld_r_d8("A", 0xE4); g.ldh_a8_a(0x49)
    g.ld_r_d8("A", 120);  g.ldh_a8_a(0x4A)  # WY = 120
    g.ld_r_d8("A", 7);    g.ldh_a8_a(0x4B)  # WX = 7
    g.ld_r_d8("A", 0);    g.ldh_a8_a(0x42)  # SCY = 0
    g.ld_r_d8("A", 0);    g.ldh_a8_a(0x43)  # SCX = 0
    g.ld_r_d8("A", 0xF3); g.ldh_a8_a(0x40)  # LCD on | Win 0x9C00 | Win on | 0x8000 | BG 0x9800 | OBJ on

    # --- Title screen text: "GROKBOY", "BIT HOPPER", "PRESS A OR START" ---
    g.ld_rr_d16("HL", 0x9866); g.ld_rr_d16("DE", "str_grokboy"); g.call("draw_str")
    g.ld_rr_d16("HL", 0x98A5); g.ld_rr_d16("DE", "str_bit_hopper"); g.call("draw_str")
    g.ld_rr_d16("HL", 0x9C42); g.ld_rr_d16("DE", "str_press"); g.call("draw_str")

    # --- Initial OAM (robot standing on ground, no pillars/chips) ---
    g.call("build_oam")

    # --- Enable VBlank interrupt and drop into the HALT-per-frame game loop ---
    g.ld_r_d8("A", 0x01); g.ldh_a8_a(0xFF)  # IE = VBlank
    g.ei()
    g.jp("main_loop")

    # =====================================================================
    # MAIN LOOP: one pass per frame, then HALT -> VBlank ISR (OAM DMA) -> RETI
    # =====================================================================
    g.label("main_loop")
    g.call("read_joy")
    g.ld_a_a16(W_FRAME); g.inc_r("A"); g.ld_a16_a(W_FRAME)
    g.ld_a_a16(W_PHASE)
    g.dec_r("A")
    g.jp_cc("Z", "phase_active")
    g.dec_r("A")
    g.jp_cc("Z", "phase_gameover")

    # --- Phase 0: Title / Ready ---
    g.ld_a_a16(W_EDGE); g.and_a_d8(1)
    g.jr_cc("Z", "title_wait")
    g.call("start_run")
    g.jr("frame_end")
    g.label("title_wait")
    g.call("build_oam")
    g.jr("frame_end")

    # --- Phase 2: Game Over ---
    g.label("phase_gameover")
    g.ld_a_a16(W_GAMEOVER_TMR); g.or_a_r("A")
    g.jr_cc("Z", "go_chk_btn")
    g.dec_r("A"); g.ld_a16_a(W_GAMEOVER_TMR)
    g.jr("go_wait")
    g.label("go_chk_btn")
    g.ld_a_a16(W_EDGE); g.and_a_d8(1)
    g.jr_cc("Z", "go_wait")
    g.call("start_run")
    g.jr("frame_end")
    g.label("go_wait")
    g.call("build_oam")
    g.jr("frame_end")

    # --- Phase 1: Active gameplay ---
    g.label("phase_active")
    g.call("update_active")
    g.call("build_oam")

    g.label("frame_end")
    g.halt()
    g.jp("main_loop")

    # =====================================================================
    # start_run: reset current-run state, seed RNG from DIV, clear title text
    # =====================================================================
    g.label("start_run")
    g.ld_r_d8("A", 1); g.ld_a16_a(W_PHASE)
    # Clear contiguous subframe+score+chips (0xC003..0xC009, 7 bytes)
    g.ld_rr_d16("HL", W_SUBFRAME)
    g.ld_r_d8("B", 7)
    g.xor_a_r("A")
    g.label("sr_clr_sc")
    g.ldi_hl_a()
    g.dec_r("B"); g.jr_cc("NZ", "sr_clr_sc")
    g.ld_a16_a(W_SCROLL_LO)
    g.ld_a16_a(W_SCX)
    g.ldh_a8_a(0x43)                 # SCX = 0
    g.ld_r_d8("A", 1); g.ld_a16_a(W_SPEED_LV)
    g.ld_r_d8("A", 120); g.ld_a16_a(W_SPEED_TMR)
    g.ld_r_d8("A", 48); g.ld_a16_a(W_SPAWN_TMR)
    # y_fp = vy_fp = 0
    g.ld_rr_d16("HL", 0)
    st_hl_mem(g, W_YFP)
    st_hl_mem(g, W_VYFP)
    # Clear 3 obstacle/chip slots (12 B)
    g.ld_rr_d16("HL", W_OBS)
    g.ld_r_d8("B", 12)
    g.xor_a_r("A")
    g.label("sr_clr_obs")
    g.ldi_hl_a()
    g.dec_r("B")
    g.jr_cc("NZ", "sr_clr_obs")
    # Clear score digits (HI digits persist across runs)
    g.ld_rr_d16("HL", W_SCORE_DIG)
    g.ld_r_d8("B", 5)
    g.label("sr_clr_dig")
    g.ldi_hl_a()
    g.dec_r("B")
    g.jr_cc("NZ", "sr_clr_dig")
    g.call("write_hud_digits")
    # Clear title text rows: BG row 3, BG row 5, Window row 2
    g.ld_rr_d16("HL", 0x9860); g.call("clear_row")
    g.ld_rr_d16("HL", 0x98A0); g.call("clear_row")
    g.ld_rr_d16("HL", 0x9C40); g.call("clear_row")
    # Seed PRNG with DIV ^ frame counter (fresh pattern every run)
    g.ldh_a_a8(0x04)
    g.ld_r_r("B", "A")
    g.ld_a_a16(W_FRAME)
    g.xor_a_r("B")
    g.ld_a16_a(W_RNG)
    # Suppress the A/START start press so it cannot double as a jump
    g.ld_a_a16(W_TRIG); g.ld_a16_a(W_PREV)
    g.ret()

    # =====================================================================
    # read_joy: sample 0xFF00 -> W_TRIG (bit0=A/Start, bit1=A/Up) + W_EDGE
    # =====================================================================
    g.label("read_joy")
    g.ld_r_d8("A", 0x20); g.ldh_a8_a(0x00)       # select D-pad
    g.ldh_a_a8(0x00); g.cpl(); g.and_a_d8(0x0F); g.ld_r_r("C", "A")
    g.ld_r_d8("A", 0x10); g.ldh_a8_a(0x00)       # select Buttons
    g.ldh_a_a8(0x00); g.cpl(); g.and_a_d8(0x0F); g.ld_r_r("B", "A")
    g.ld_r_d8("D", 0)
    g.bit(0, "B"); g.jr_cc("Z", "rj_st")     # A -> bits 0 and 1
    g.ld_r_d8("D", 3)
    g.label("rj_st")
    g.bit(3, "B"); g.jr_cc("Z", "rj_up")     # START -> bit 0
    g.set(0, "D")
    g.label("rj_up")
    g.bit(2, "C"); g.jr_cc("Z", "rj_done")   # UP -> bit 1
    g.set(1, "D")
    g.label("rj_done")
    g.ld_r_r("A", "D"); g.ld_a16_a(W_TRIG)
    g.ld_a_a16(W_PREV); g.cpl(); g.and_a_r("D"); g.ld_a16_a(W_EDGE)
    g.ld_r_r("A", "D"); g.ld_a16_a(W_PREV)
    g.ret()

    # =====================================================================
    # update_active: scroll, physics, score, obstacles, chips, spawn, speed ramp
    # =====================================================================
    g.label("update_active")
    g.call("update_scroll")
    g.call("update_physics")
    g.call("update_score")
    g.call("update_obstacles")
    g.or_a_r("A")
    g.jr_cc("Z", "ua_no_hit")
    g.call("enter_gameover")
    g.ret()
    g.label("ua_no_hit")
    g.call("update_spawn")
    g.call("update_speed_ramp")
    g.ret()

    # --- update_scroll: 8.8 speed tier (2.0,2.5,3.0,3.5,4.0) -> fractional SCX + px delta ---
    g.label("update_scroll")
    g.ld_a_a16(W_SPEED_LV); g.dec_r("A")        # x = lv-1 (0..4)
    g.rrca()                                    # carry = x&1, A = x>>1 (bit7 = old bit0)
    g.ld_r_d8("E", 0)
    g.jr_cc("NC", "scroll_no_frac")
    g.ld_r_d8("E", 0x80)                        # 0.5 px subpixel component
    g.label("scroll_no_frac")
    g.and_a_d8(0x07); g.add_a_d8(2); g.ld_r_r("D", "A")  # DE = speed_fp (8.8)
    g.ld_a_a16(W_SCROLL_LO); g.add_a_r("E"); g.ld_a16_a(W_SCROLL_LO)
    g.ld_r_r("A", "D"); g.adc_a_d8(0); g.ld_a16_a(W_PXDELTA)
    g.ld_r_r("B", "A")
    g.ld_a_a16(W_SCX); g.add_a_r("B"); g.ld_a16_a(W_SCX); g.ldh_a8_a(0x43)
    g.ret()

    # --- update_physics: variable-height jump in 8.8 fixed point ---
    g.label("update_physics")
    ld_hl_mem(g, W_YFP)
    g.ld_r_r("A", "H"); g.or_a_r("L")
    g.jr_cc("NZ", "phys_air")
    # On ground: rising-edge A/UP launches jump (vy = +4.25 = 0x0440)
    g.ld_a_a16(W_EDGE); g.and_a_d8(2)
    g.jr_cc("Z", "phys_done")
    g.ld_rr_d16("HL", 0x0440)
    st_hl_mem(g, W_VYFP)
    g.label("phys_air")
    ld_hl_mem(g, W_YFP)               # HL = y
    g.ld_a_a16(W_VYFP); g.ld_r_r("E", "A")
    g.ld_a_a16(W_VYFP + 1); g.ld_r_r("D", "A")
    g.add_hl_rr("DE")                 # HL = y + vy
    g.ld_r_r("A", "H"); g.and_a_d8(0x80)
    g.jr_cc("NZ", "phys_land")        # negative y -> clamp to ground
    st_hl_mem(g, W_YFP)
    g.ld_r_r("A", "H"); g.or_a_r("L")
    g.jr_cc("Z", "phys_ground_vy")    # exactly y == 0 -> landed, vy = 0
    ld_hl_mem(g, W_VYFP)
    g.ld_r_d8("E", 92)                # default full gravity -0.36 = -92/256
    g.bit(7, "H"); g.jr_cc("NZ", "phys_apply_g")   # vy < 0
    g.ld_r_r("A", "H"); g.or_a_r("L")
    g.jr_cc("Z", "phys_apply_g")      # vy == 0
    g.ld_a_a16(W_TRIG); g.and_a_d8(2)
    g.jr_cc("Z", "phys_apply_g")      # not held -> full gravity
    g.ld_r_d8("E", 46)                # held while rising: half gravity -46/256
    g.label("phys_apply_g")
    g.ld_r_r("A", "L"); g.sub_a_r("E"); g.ld_r_r("L", "A")
    g.ld_r_r("A", "H"); g.sbc_a_d8(0); g.ld_r_r("H", "A")
    st_hl_mem(g, W_VYFP)
    g.ret()
    g.label("phys_ground_vy")
    g.ld_rr_d16("HL", 0)
    st_hl_mem(g, W_VYFP)
    g.ret()
    g.label("phys_land")
    g.ld_rr_d16("HL", 0)
    st_hl_mem(g, W_YFP)
    st_hl_mem(g, W_VYFP)
    g.label("phys_done")
    g.ret()

    # --- update_score: +1 every 6 alive frames ---
    g.label("update_score")
    g.ld_a_a16(W_SUBFRAME); g.inc_r("A"); g.cp_a_d8(6)
    g.jr_cc("NZ", "us_store")
    g.xor_a_r("A"); g.ld_a16_a(W_SUBFRAME)
    g.ld_r_d8("B", 1); g.call("add_score")
    g.ret()
    g.label("us_store")
    g.ld_a16_a(W_SUBFRAME)
    g.ret()

    # --- update_obstacles: scroll slots left; pillar collision -> A=1; chip collect -> +25 ---
    # Slot layout (4 B): [flags(bit0=pillar, bit1=chip), x, h, oam_tiles]
    g.label("update_obstacles")
    g.ld_rr_d16("HL", W_OBS)
    g.ld_r_d8("B", 3)
    g.label("obs_loop")
    g.ld_r_r("A", "(HL)"); g.or_a_r("A")
    g.jr_cc("Z", "obs_skip4")
    g.ld_r_r("C", "A")                # C = flags
    g.inc_rr("HL")                    # HL -> x
    g.ld_r_r("A", "(HL)"); g.ld_r_r("D", "A")  # D = old x
    g.ld_a_a16(W_PXDELTA); g.ld_r_r("E", "A")
    g.ld_r_r("A", "D"); g.sub_a_r("E")         # new x
    g.jr_cc("C", "obs_clear")
    g.ld_r_r("(HL)", "A")             # store new x
    g.ld_r_r("D", "A")                # D = new x
    g.inc_rr("HL")                    # HL -> h
    # Pillar collision if flags bit0 set
    g.bit(0, "C"); g.jr_cc("Z", "obs_chip_chk")
    g.ld_r_r("A", "D"); g.cp_a_d8(17); g.jr_cc("C", "obs_chip_chk")
    g.cp_a_d8(32); g.jr_cc("NC", "obs_chip_chk")
    g.ld_r_r("A", "(HL)"); g.sub_a_d8(2); g.ld_r_r("E", "A")  # E = h - 2
    g.ld_a_a16(W_YFP + 1); g.cp_a_r("E")
    g.jr_cc("C", "obs_hit")           # robot_y < h - 2 -> collision
    # Spinning chip collection if flags bit1 set
    g.label("obs_chip_chk")
    g.bit(1, "C"); g.jr_cc("Z", "obs_skip2")
    g.ld_r_r("A", "D"); g.sub_a_d8(24)         # |x - 24| < 11
    g.jr_cc("NC", "obs_cdx_pos")
    g.cpl(); g.inc_r("A")
    g.label("obs_cdx_pos")
    g.cp_a_d8(11); g.jr_cc("NC", "obs_skip2")
    g.ld_r_r("A", "(HL)"); g.ld_r_r("E", "A")  # E = h
    g.ld_r_d8("A", 100); g.sub_a_r("E"); g.ld_r_r("E", "A")    # chip_y = 100 - h
    g.ld_a_a16(W_YFP + 1); g.add_a_r("E"); g.sub_a_d8(104)     # chip_y + robot_y - 104
    g.jr_cc("NC", "obs_cdy_pos")
    g.cpl(); g.inc_r("A")
    g.label("obs_cdy_pos")
    g.cp_a_d8(12); g.jr_cc("NC", "obs_skip2")
    # Collected: clear chip flag (HL at h; flags at HL-2), chips++, +25 score
    g.dec_rr("HL"); g.dec_rr("HL")    # HL -> flags
    g.ld_r_r("A", "C"); g.and_a_d8(0xFD); g.ld_r_r("(HL)", "A")
    g.ld_a_a16(W_CHIPS); g.inc_r("A"); g.ld_a16_a(W_CHIPS)
    g.jr_cc("NZ", "obs_inc_ok")
    g.ld_a_a16(W_CHIPS + 1); g.inc_r("A"); g.ld_a16_a(W_CHIPS + 1)
    g.label("obs_inc_ok")
    g.push("HL"); g.push("BC")
    g.ld_r_d8("B", 25); g.call("add_score")
    g.pop("BC"); g.pop("HL")
    g.jr("obs_skip4")
    g.label("obs_clear")
    g.dec_rr("HL"); g.xor_a_r("A"); g.ld_r_r("(HL)", "A")
    g.jr("obs_skip4")
    g.label("obs_hit")
    g.ld_r_d8("A", 1)
    g.ret()
    g.label("obs_skip2")
    g.inc_rr("HL"); g.inc_rr("HL")
    g.jr("obs_dec")
    g.label("obs_skip4")
    g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL")
    g.label("obs_dec")
    g.dec_r("B"); g.jp_cc("NZ", "obs_loop")
    g.xor_a_r("A")
    g.ret()

    # --- update_spawn: scroll-distance timer; pillars 12/16/24 px, gap 52..83 px, chip above ---
    g.label("update_spawn")
    g.ld_a_a16(W_SPAWN_TMR); g.ld_r_r("B", "A")
    g.ld_a_a16(W_PXDELTA); g.ld_r_r("C", "A")
    g.ld_r_r("A", "B"); g.sub_a_r("C")
    g.jr_cc("C", "spawn_try")
    g.jr_cc("Z", "spawn_try")
    g.ld_a16_a(W_SPAWN_TMR)
    g.ret()
    g.label("spawn_try")
    g.ld_rr_d16("HL", W_OBS)
    g.ld_r_d8("B", 3)
    g.ld_r_d8("C", 0)                 # C = slot index (0..2)
    g.label("sp_find")
    g.ld_r_r("A", "(HL)"); g.or_a_r("A")
    g.jr_cc("Z", "sp_found")
    g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL"); g.inc_rr("HL")
    g.inc_r("C")
    g.dec_r("B"); g.jr_cc("NZ", "sp_find")
    g.ld_r_d8("A", 8); g.ld_a16_a(W_SPAWN_TMR)
    g.ret()
    g.label("sp_found")
    g.push("HL")
    g.call("prng")
    g.and_a_d8(3)
    g.ld_r_r("E", "A"); g.ld_r_d8("D", 0)
    g.ld_rr_d16("HL", "height_tab")
    g.add_hl_rr("DE")
    g.ld_r_r("A", "(HL)"); g.ld_r_r("D", "A")  # D = height (12/16/24)
    g.pop("HL")                       # HL = free slot base
    # flags = 1 | (slot < 2 ? 2 : 0): at most 2 live chips (slots 0 and 1)
    g.ld_r_r("A", "C"); g.cp_a_d8(2); g.ld_r_d8("A", 1)
    g.jr_cc("NC", "sp_flags_ok")
    g.ld_r_d8("A", 3)
    g.label("sp_flags_ok")
    g.ld_r_r("(HL)", "A")
    g.inc_rr("HL"); g.ld_r_d8("A", 168); g.ld_r_r("(HL)", "A")  # x
    g.inc_rr("HL"); g.ld_r_r("A", "D"); g.ld_r_r("(HL)", "A")   # h
    g.inc_rr("HL")
    g.ld_r_r("A", "D"); g.cp_a_d8(24); g.ld_r_d8("A", 2)
    g.jr_cc("NZ", "sp_tc")
    g.ld_r_d8("A", 3)
    g.label("sp_tc")
    g.ld_r_r("(HL)", "A")             # oam_tiles (2 or 3)
    g.call("prng")
    g.and_a_d8(0x1F)
    g.add_a_d8(52)
    g.ld_a16_a(W_SPAWN_TMR)           # next gap 52..83 px
    g.ret()

    # --- update_speed_ramp: 1..5 tiers, 120 alive frames per tier ---
    g.label("update_speed_ramp")
    g.ld_a_a16(W_SPEED_TMR); g.dec_r("A"); g.ld_a16_a(W_SPEED_TMR)
    g.jr_cc("NZ", "usr_done")
    g.ld_r_d8("A", 120); g.ld_a16_a(W_SPEED_TMR)
    g.ld_a_a16(W_SPEED_LV); g.cp_a_d8(5)
    g.jr_cc("NC", "usr_done")
    g.inc_r("A"); g.ld_a16_a(W_SPEED_LV)
    g.label("usr_done")
    g.ret()

    # --- enter_gameover: phase 2, 24-frame cooldown, Window row2 message ---
    g.label("enter_gameover")
    g.ld_r_d8("A", 2); g.ld_a16_a(W_PHASE)
    g.ld_r_d8("A", 24); g.ld_a16_a(W_GAMEOVER_TMR)
    g.ld_rr_d16("HL", 0x9C40)
    g.ld_rr_d16("DE", "str_gameover")
    g.call("draw_str")
    g.ret()

    # =====================================================================
    # add_score (B = 1 or 25): u32 + 5 decimal digits + HI + HUD tilemap
    # =====================================================================
    g.label("add_score")
    g.label("as_loop")
    # increment u32 LE at W_SCORE
    g.ld_rr_d16("HL", W_SCORE)
    g.inc_r("(HL)"); g.jr_cc("NZ", "as_u32_done")
    g.inc_rr("HL"); g.inc_r("(HL)"); g.jr_cc("NZ", "as_u32_done")
    g.inc_rr("HL"); g.inc_r("(HL)"); g.jr_cc("NZ", "as_u32_done")
    g.inc_rr("HL"); g.inc_r("(HL)")
    g.label("as_u32_done")
    # increment decimal digits units -> ten-thousands
    g.ld_rr_d16("HL", W_SCORE_DIG)
    g.ld_r_d8("C", 5)
    g.label("as_dig")
    g.inc_r("(HL)")
    g.ld_r_r("A", "(HL)"); g.cp_a_d8(10); g.jr_cc("C", "as_dig_done")
    g.xor_a_r("A"); g.ld_r_r("(HL)", "A")
    g.inc_rr("HL")
    g.dec_r("C"); g.jr_cc("NZ", "as_dig")
    g.label("as_dig_done")
    g.dec_r("B"); g.jr_cc("NZ", "as_loop")
    g.call("update_hi")
    g.call("write_hud_digits")
    g.ret()

    # --- update_hi: if score digits > HI digits, copy score -> HI ---
    g.label("update_hi")
    g.ld_rr_d16("HL", W_SCORE_DIG + 4)
    g.ld_rr_d16("DE", W_HI_DIG + 4)
    g.ld_r_d8("B", 5)
    g.label("uh_cmp")
    g.ld_a_de(); g.ld_r_r("C", "A")   # hi digit
    g.ld_r_r("A", "(HL)")             # score digit
    g.cp_a_r("C")
    g.jr_cc("C", "uh_done")           # score < hi
    g.jr_cc("NZ", "uh_copy")          # score > hi
    g.dec_rr("HL"); g.dec_rr("DE"); g.dec_r("B")
    g.jr_cc("NZ", "uh_cmp")
    g.ret()
    g.label("uh_copy")
    g.ld_rr_d16("HL", W_SCORE_DIG)
    g.ld_rr_d16("DE", W_HI_DIG)
    g.ld_r_d8("B", 5)
    g.label("uh_copy_loop")
    g.ld_r_r("A", "(HL)"); g.ld_de_a(); g.inc_rr("HL"); g.inc_rr("DE")
    g.dec_r("B"); g.jr_cc("NZ", "uh_copy_loop")
    g.label("uh_done")
    g.ret()

    # --- write_hud_digits: write score + HI digits into Window row1 tilemap ---
    g.label("write_hud_digits")
    g.ld_rr_d16("HL", 0x9C26)
    g.ld_rr_d16("DE", W_SCORE_DIG + 4)
    g.ld_r_d8("B", 5)
    g.label("whd_1")
    g.ld_a_de(); g.inc_r("A"); g.ldi_hl_a()
    g.dec_rr("DE"); g.dec_r("B"); g.jr_cc("NZ", "whd_1")
    g.ld_rr_d16("HL", 0x9C2F)
    g.ld_rr_d16("DE", W_HI_DIG + 4)
    g.ld_r_d8("B", 5)
    g.label("whd_2")
    g.ld_a_de(); g.inc_r("A"); g.ldi_hl_a()
    g.dec_rr("DE"); g.dec_r("B"); g.jr_cc("NZ", "whd_2")
    g.ret()

    # =====================================================================
    # build_oam: 14 fixed OAM shadow entries (2 robot + 3 slots x 4)
    # =====================================================================
    g.label("build_oam")
    g.ld_rr_d16("HL", W_OAM)
    # Robot OAM Y = 120 - jump_y (screen top 104 - jump_y, OAM Y = screen + 16)
    g.ld_a_a16(W_YFP + 1); g.ld_r_r("C", "A")
    g.ld_r_d8("A", 120); g.sub_a_r("C"); g.ld_r_r("D", "A")
    g.ld_r_r("A", "D"); g.ldi_hl_a()          # entry 0: Y
    g.ld_r_d8("A", 32); g.ldi_hl_a()          # X = 24 + 8
    g.ld_r_d8("A", T_ROBOT_TOP); g.ldi_hl_a()
    g.xor_a_r("A"); g.ldi_hl_a()
    # entry 1: legs / jump pose
    g.ld_r_r("A", "D"); g.add_a_d8(8); g.ldi_hl_a()
    g.ld_r_d8("A", 32); g.ldi_hl_a()
    g.ld_a_a16(W_YFP + 1); g.or_a_r("A")
    g.jr_cc("NZ", "oam_jump_pose")
    g.ld_a_a16(W_FRAME); g.rrca(); g.rrca(); g.and_a_d8(1)
    g.jr("oam_leg_pick")
    g.label("oam_jump_pose")
    g.xor_a_r("A")
    g.label("oam_leg_pick")
    g.add_a_d8(T_ROBOT_LEG0); g.ldi_hl_a()
    g.xor_a_r("A"); g.ldi_hl_a()
    # --- Obstacles + chips: 3 slots x 4 OAM entries (cap/body/pad + chip) ---
    g.ld_rr_d16("DE", W_OBS)
    g.ld_r_d8("B", 3)
    g.label("oam_obs_slot")
    g.ld_a_de(); g.or_a_r("A")
    g.jr_cc("Z", "oam_obs_empty")
    g.push("BC")                              # save slot counter B
    g.push("AF")                              # save flags
    g.inc_rr("DE")                            # DE -> x
    g.ld_a_de(); g.add_a_d8(8); g.ld_r_r("C", "A")  # C = OAM X
    g.inc_rr("DE")                            # DE -> h
    g.ld_a_de(); g.ld_r_r("B", "A")
    g.ld_r_d8("A", 136); g.sub_a_r("B"); g.ld_r_r("B", "A")  # B = pillar top OAM Y
    g.ld_r_r("A", "B"); g.ld_a16_a(W_TMP2)    # chip OAM Y = top Y - 20
    g.inc_rr("DE")                            # DE -> oam_tiles
    g.ld_a_de(); g.ld_a16_a(W_TMP)
    # cap tile
    g.ld_r_r("A", "B"); g.ldi_hl_a()
    g.ld_r_r("A", "C"); g.ldi_hl_a()
    g.ld_r_d8("A", T_PILLAR_CAP); g.ldi_hl_a()
    g.xor_a_r("A"); g.ldi_hl_a()
    # body tiles = oam_tiles - 1 (1 or 2)
    g.ld_a_a16(W_TMP); g.dec_r("A"); g.ld_a16_a(W_TMP)
    g.jr_cc("Z", "oam_obs_done_body")
    g.label("oam_body_loop")
    g.ld_r_r("A", "B"); g.add_a_d8(8); g.ld_r_r("B", "A")
    g.ld_r_r("A", "B"); g.ldi_hl_a()
    g.ld_r_r("A", "C"); g.ldi_hl_a()
    g.ld_r_d8("A", T_PILLAR_CAP); g.ldi_hl_a()
    g.xor_a_r("A"); g.ldi_hl_a()
    g.ld_a_a16(W_TMP); g.dec_r("A"); g.ld_a16_a(W_TMP)
    g.jr_cc("NZ", "oam_body_loop")
    g.label("oam_obs_done_body")
    # pad 2-tile pillars with one hidden entry so every slot emits 3 pillar entries
    g.ld_a_de(); g.cp_a_d8(2)
    g.jr_cc("NZ", "oam_chip_entry")
    g.call("emit_zero_entry")
    g.label("oam_chip_entry")
    g.pop("AF")                               # A = flags
    g.and_a_d8(2)
    g.jr_cc("Z", "oam_chip_hidden")
    g.ld_a_a16(W_TMP2); g.sub_a_d8(20); g.ldi_hl_a()
    g.ld_r_r("A", "C"); g.ldi_hl_a()
    # spin frame: (W_FRAME >> 3) & 3 -> tile index 36,37,38,37
    g.ld_a_a16(W_FRAME); g.rrca(); g.rrca(); g.rrca(); g.and_a_d8(3)
    g.cp_a_d8(3); g.jr_cc("NZ", "oam_spin_ok")
    g.ld_r_d8("A", 1)
    g.label("oam_spin_ok")
    g.add_a_d8(T_COIN0); g.ldi_hl_a()
    g.xor_a_r("A"); g.ldi_hl_a()
    g.jr("oam_obs_adv")
    g.label("oam_chip_hidden")
    g.call("emit_zero_entry")
    g.label("oam_obs_adv")
    g.pop("BC")                               # restore slot counter
    g.inc_rr("DE")                            # DE -> next slot base
    g.dec_r("B"); g.jp_cc("NZ", "oam_obs_slot")
    g.ret()
    g.label("oam_obs_empty")
    g.call("emit_zero_entry")
    g.call("emit_zero_entry")
    g.call("emit_zero_entry")
    g.call("emit_zero_entry")
    g.inc_rr("DE"); g.inc_rr("DE"); g.inc_rr("DE"); g.inc_rr("DE")
    g.dec_r("B"); g.jp_cc("NZ", "oam_obs_slot")
    g.ret()

    g.label("emit_zero_entry")
    g.xor_a_r("A")
    g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a(); g.ldi_hl_a()
    g.ret()

    # =====================================================================
    # Helpers: draw_str, clear_row, copy_bc, prng
    # =====================================================================
    g.label("draw_str")
    g.label("ds_loop")
    g.ld_a_de(); g.inc_rr("DE")
    g.cp_a_d8(0xFF); g.jr_cc("Z", "ds_done")
    g.ldi_hl_a()
    g.jr("ds_loop")
    g.label("ds_done")
    g.ret()

    g.label("clear_row")
    g.ld_r_d8("B", 20)
    g.xor_a_r("A")
    g.label("cr_loop")
    g.ldi_hl_a()
    g.dec_r("B"); g.jr_cc("NZ", "cr_loop")
    g.ret()

    g.label("copy_bc")
    g.ldi_a_hl()
    g.ld_de_a(); g.inc_rr("DE")
    g.dec_rr("BC")
    g.ld_r_r("A", "B"); g.or_a_r("C")
    g.jr_cc("NZ", "copy_bc")
    g.ret()

    g.label("prng")
    g.ld_a_a16(W_RNG)
    g.ld_r_r("B", "A")
    g.add_a_r("A"); g.add_a_r("A"); g.add_a_r("B")
    g.add_a_d8(13)
    g.ld_a16_a(W_RNG)
    g.ret()

    # =====================================================================
    # ROM data tables (all inside 0x0150..0x07FF)
    # =====================================================================
    g.label("height_tab")
    g.emit(12, 16, 24, 16)

    g.label("str_grokboy")
    g.emit_bytes(str_bytes("GROKBOY"))
    g.label("str_bit_hopper")
    g.emit_bytes(str_bytes("BIT HOPPER"))
    g.label("str_press")
    g.emit_bytes(str_bytes("PRESS A OR START"))
    g.label("str_gameover")
    g.emit_bytes(str_bytes("GAME OVER A OR START"))
    g.label("str_hud")
    g.emit_bytes(str_bytes("SCORE 00000 HI 00000"))

    # 26 1bpp glyph bitmaps (digits '0'..'9', then LETTERS) expanded to shade-2 2bpp tiles at boot
    g.label("font_data")
    for ch in "0123456789":
        g.emit_bytes(font_bytes_1bpp(FONT_GLYPHS[ch]))
    for ch in LETTERS:
        g.emit_bytes(font_bytes_1bpp(FONT_GLYPHS[ch]))
    #9 raw 2bpp tiles -> VRAM 0x81B0..0x823F (tiles 27..35)
    g.label("tile_data")
    g.emit_bytes(tile_bytes(GROUND_ROWS))       # T_GROUND
    g.emit_bytes(tile_bytes(SKY_FAR_ROWS))      # T_SKY_FAR
    g.emit_bytes(tile_bytes(ROBOT_TOP_ROWS))    # T_ROBOT_TOP
    g.emit_bytes(tile_bytes(ROBOT_LEG0_ROWS))   # T_ROBOT_LEG0
    g.emit_bytes(tile_bytes(ROBOT_LEG1_ROWS))   # T_ROBOT_LEG1
    g.emit_bytes(tile_bytes(PILLAR_CAP_ROWS))   # T_PILLAR_CAP
    g.emit_bytes(tile_bytes(COIN0_ROWS))        # T_COIN0
    g.emit_bytes(tile_bytes(COIN1_ROWS))        # T_COIN1
    g.emit_bytes(tile_bytes(COIN2_ROWS))        # T_COIN2

    g.label("end_of_rom_data")
    code_end = g.pc
    if code_end > ROM_TARGET_BYTES:
        _items = sorted(g.labels.items(), key=lambda kv: kv[1])
        for _i, (_name, _addr) in enumerate(_items):
            _nxt = _items[_i + 1][1] if _i + 1 < len(_items) else code_end
            print(f"  {_addr:04X}..{_nxt:04X} ({_nxt - _addr:3d} B) {_name}", file=sys.stderr)
        raise AssertionError(
            f"BIT HOPPER ROM overflow: code+data ends at 0x{code_end:04X} ({code_end} B) > 0x0800 (2048 B)"
        )

    full_rom = g.build_rom("start")
    assert len(full_rom) == 32768
    # Every byte after 2048 must be zero padding so the 2 KB slice is a complete cartridge image.
    assert all(b == 0 for b in full_rom[ROM_TARGET_BYTES:]), "non-zero bytes after 0x0800 in padded ROM"
    rom = bytearray(full_rom[:ROM_TARGET_BYTES])
    assert len(rom) == 2048
    assert rom[0x0100] == 0x00 and rom[0x0101] == 0xC3, "entry must be NOP; JP start"
    entry = rom[0x0102] | (rom[0x0103] << 8)
    assert 0x0150 <= entry < 0x0800, f"entry 0x{entry:04X} outside 2 KB image"
    assert bytes(rom[0x0104:0x0134]) == NINTENDO_LOGO, "Nintendo logo mismatch"
    title = bytes(rom[0x0134:0x0144]).split(b"\x00", 1)[0]
    assert title == b"BIT HOPPER", f"title {title!r} != b'BIT HOPPER'"
    assert rom[0x0147] == 0x00, "cartridge type must be MBC0 (0x00)"
    assert rom[0x0148] == 0x00 and rom[0x0149] == 0x00, "ROM/RAM size bytes must be 0x00"
    rom[0x014D] = calc_header_checksum(rom)
    # Keep global checksum consistent over the exact 2,048-byte image.
    gchk = 0
    for i, b in enumerate(rom):
        if i not in (0x014E, 0x014F):
            gchk = (gchk + b) & 0xFFFF
    rom[0x014E] = (gchk >> 8) & 0xFF
    rom[0x014F] = gchk & 0xFF
    assert rom[0x014D] == calc_header_checksum(rom)
    meta = {
        "size": len(rom),
        "code_end": code_end,
        "entry": entry,
        "title": title.decode("ascii"),
        "header_checksum": rom[0x014D],
        "global_checksum": (rom[0x014E] << 8) | rom[0x014F],
    }
    return bytes(rom), meta


def write_roms(rom: bytes, verbose: bool = True) -> None:
    for path in OUT_PATHS:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(rom)
        if verbose:
            print(f"Wrote {path} ({len(rom):,} B)")


# ---------------------------------------------------------------------------
# --verify: SbpfVM(compact + full) vs RefGameBoy 400-frame bit-exact trace
# ---------------------------------------------------------------------------
def verify(rom: bytes, emit_trace: bool = True) -> dict:
    from sbpf_sim import SbpfVM
    from ref_gameboy import RefGameBoy, unpack_fb_pixels
    from constants import (
        IX_INIT, IX_STEP_FRAME, OFF_FB, STATE_SIZE, COMPACT_STATE_SIZE,
        BTN_A, BTN_START,
    )
    from test_gameboy import (
        PK_ROM, PK_STATE, build_input_custom, extract_account_data, vm_init,
        vm_step_frame, unpack_compact_state,
    )

    vm = SbpfVM((HERE / "build" / "gameboy.so").read_bytes())

    def step_compact(st: bytes, joy: int, max_insns: int = 25000) -> tuple[int, int, bytes]:
        ix = struct.pack("<BBHB", IX_STEP_FRAME, joy & 0xFF, max_insns & 0xFFFF, 1)
        accts = [
            (PK_ROM, 1_000_000, rom, False, False, False),
            (PK_STATE, 1_000_000, st, True, False, False),
        ]
        inp = build_input_custom(accts, ix)
        res = vm.run(inp, cu_limit=1_400_000)
        return res["ret"], res["total_cu"], extract_account_data(inp, 1)

    def canon_digest(raw: bytes | bytearray) -> str:
        h = hashlib.sha256()
        h.update(bytes(raw[0:80]))
        h.update(bytes(raw[128:OFF_FB]))
        return h.hexdigest()

    def telemetry(raw: bytes | bytearray) -> dict:
        w = lambda off: raw[OFF_WRAM + off]
        return {
            "magic": bytes(raw[OFF_WRAM:OFF_WRAM + 2]).hex(),
            "phase": w(2),
            "subframe": w(3),
            "score": struct.unpack_from("<I", raw, OFF_WRAM + 4)[0],
            "chips": struct.unpack_from("<H", raw, OFF_WRAM + 8)[0],
            "speed_lv": w(10),
        }

    # --- 1. Full 22,560 B Init + Compact 8,192 B Init vs RefGameBoy ---
    ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref.init() == 0, "RefGameBoy init failed"
    ret, init_cu_full, vm_full = vm_init(vm, rom, bytes(STATE_SIZE))
    assert ret == 0 and vm_full == bytes(ref.state), f"full Init failed/mismatch ret={ret}"

    ref_c = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref_c.init() == 0
    inp = vm.build_input(
        [(PK_ROM, 1_000_000, rom), (PK_STATE, 1_000_000, bytes(COMPACT_STATE_SIZE))],
        bytes([IX_INIT]),
    )
    res = vm.run(inp)
    assert res["ret"] == 0, f"compact Init failed ret={res['ret']}"
    init_cu_compact = res["total_cu"]
    st_c = extract_account_data(inp, 1)
    assert len(st_c) == COMPACT_STATE_SIZE
    raw_c = unpack_compact_state(st_c)
    assert raw_c[:OFF_FB] == bytes(ref_c.state)[:OFF_FB], "compact Init mismatch vs RefGameBoy"

    # --- 2. Fixed 400-frame script: title -> start -> jump -> chip (+25) -> Game Over -> restart ---
    FRAMES = 400
    joys = [0] * FRAMES
    joys[6] = BTN_A          # title A -> start run
    joys[87] = BTN_A         # jump over 24px pillar + collect chip above it
    joys[160] = BTN_START    # rising-edge START after 24-frame Game Over cooldown
    joys[260] = BTN_START    # restart again after second collision

    ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref.init() == 0
    ref.state[:] = bytearray(raw_c)
    _orig_read8 = ref.read8
    def _checked_read8(addr, *args):
        a16 = addr & 0xFFFF
        assert not (ROM_TARGET_BYTES <= a16 < 0x8000), f"OOB ROM read at 0x{a16:04X} >= 0x{ROM_TARGET_BYTES:04X} (Agave direct-mapping boundary)"
        return _orig_read8(addr, *args)
    ref.read8 = _checked_read8
    st = st_c
    digests: list[str] = []
    teles: list[dict] = []
    cus: list[int] = []
    snapshots: dict[int, bytes] = {}
    full_targets = {0, 102, 128, 253, FRAMES - 1}
    active_cus: list[int] = []
    idle_cus: list[int] = []
    events = {"phase": [], "chips": [], "speed": [], "restarts": []}
    prev_phase, prev_chips, prev_lv = 0, 0, 1
    for f in range(FRAMES):
        joy = joys[f]
        if f in full_targets:
            snapshots[f] = bytes(raw_c if f == 0 else unpack_compact_state(st))
        assert ref.step_frame(joy, 25000, render_ppu=0) == 0, f"ref frame {f} failed"
        ret_c, cu, st_new = step_compact(st, joy, 25000)
        assert ret_c == 0, f"compact SbpfVM frame {f} ret={ret_c}"
        raw_vm = unpack_compact_state(st_new)
        if bytes(raw_vm[:OFF_FB]) != bytes(ref.state[:OFF_FB]):
            diffs = [(i, raw_vm[i], ref.state[i]) for i in range(OFF_FB) if raw_vm[i] != ref.state[i]]
            raise AssertionError(f"compact frame {f}: {len(diffs)} diffs vs Ref, first {diffs[:8]}")
        digests.append(canon_digest(raw_vm))
        info = telemetry(raw_vm)
        teles.append(info)
        cus.append(cu)
        ph = info["phase"]
        if ph == 1:
            active_cus.append(cu)
        elif f > 0:
            idle_cus.append(cu)      # steady title / Game-Over frames (frame 0 is boot setup)
        if ph != prev_phase:
            events["phase"].append([f, ph])
            if ph == 1 and prev_phase == 2:
                events["restarts"].append(f)
            prev_phase = ph
        if info["chips"] > prev_chips:
            events["chips"].append([f, info["chips"], info["score"]])
            prev_chips = info["chips"]
        if info["speed_lv"] > prev_lv:
            events["speed"].append([f, info["speed_lv"]])
            prev_lv = info["speed_lv"]
        st = st_new

    assert all(t["magic"] == "4248" for t in teles), "HOP_MAGIC != 'BH'"
    assert [p for _, p in events["phase"]][:5] == [1, 2, 1, 2], f"phase transitions {events['phase']}"
    assert events["chips"] and events["chips"][0][1] >= 1 and events["chips"][0][2] >= 25, f"no chip +25: {events['chips']}"
    assert events["speed"] and events["speed"][0][1] >= 2, f"speed did not ramp: {events['speed']}"
    assert max(t["score"] for t in teles) > 0
    # Game Over frames preserve final score/chips/speed; restart resets score/chips to 0.
    go1 = [t for t in teles[128:160]]
    assert len(go1) > 0 and all(t["phase"] == 2 for t in go1)
    assert len({t["score"] for t in go1}) == 1 and len({t["chips"] for t in go1}) == 1, "Game Over mutated score/chips"
    assert teles[160]["score"] == 0 and teles[160]["chips"] == 0 and teles[160]["speed_lv"] == 1, "restart did not reset run"

    max_active_cu = max(active_cus)
    max_idle_cu = max(idle_cus)
    assert max(cus) < 175_000, f"compact StepFrame CU {max(cus):,} >= 175,000"
    assert max_active_cu < 175_000, f"active compact StepFrame CU {max_active_cu:,} >= 175,000"
    assert max_idle_cu < 140_000, f"idle title/Game-Over compact StepFrame CU {max_idle_cu:,} >= 140,000"

    # --- 3. Full 22,560 B StateAcct SbpfVM frames (with PPU) vs RefGameBoy, key frames ---
    ref_full = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref_full.init() == 0
    ret_f, cu_f0, st_f = vm_step_frame(vm, rom, vm_full, 0, 25000, render_ppu=1)
    assert ret_f == 0
    assert ref_full.step_frame(0, 25000, render_ppu=1) == 0
    assert st_f == bytes(ref_full.state), "full-state boot frame mismatch vs RefGameBoy"
    full_frames: dict[str, dict] = {}
    for f in sorted(full_targets):
        snap = snapshots[f]
        if f != 0:
            full_in = bytearray(snap)   # unpack_compact_state already returns 22,560 B (FB zeroed)
            assert len(full_in) == STATE_SIZE
            r2 = RefGameBoy(rom, rom_pubkey=PK_ROM)
            assert r2.init() == 0
            r2.state[:] = bytearray(full_in)
            assert r2.step_frame(joys[f], 25000, render_ppu=1) == 0
            ret_f, cu_f, st_after = vm_step_frame(vm, rom, bytes(full_in), joys[f], 25000, render_ppu=1)
            assert ret_f == 0, f"full frame {f} ret={ret_f}"
            assert st_after == bytes(r2.state), f"full frame {f} state mismatch vs RefGameBoy"
        else:
            cu_f, st_after = cu_f0, st_f
        fb = st_after[OFF_FB:OFF_FB + 5760]
        px = unpack_fb_pixels(fb)
        shades = sorted(set(px))
        counts = {str(s): px.count(s) for s in shades}
        assert len(shades) >= 3, f"frame {f}: rendered LCD shades {shades}"
        assert sum(counts.values()) == 160 * 144
        full_frames[str(f)] = {
            "state_digest": hashlib.sha256(st_after).hexdigest(),
            "fb_digest": hashlib.sha256(fb).hexdigest(),
            "shades": shades,
            "cu": cu_f,
        }

    final_raw = unpack_compact_state(st)
    result = {
        "frames": FRAMES,
        "joy": joys,
        "digests": digests,
        "telemetry": teles,
        "cu": {
            "init_full": init_cu_full,
            "init_compact": init_cu_compact,
            "compact_active_max": max_active_cu,
            "compact_idle_max": max_idle_cu,
            "compact_active_frames": len(active_cus),
            "compact_idle_frames": len(idle_cus),
            "compact_all_max": max(cus),
        },
        "events": events,
        "full_frames": full_frames,
        "final_state_b64": base64.b64encode(bytes(final_raw)).decode("ascii"),
    }
    if emit_trace:
        TRACE_PATH.parent.mkdir(parents=True, exist_ok=True)
        TRACE_PATH.write_text(json.dumps(result))
    print(f"[PASS] 400-frame compact run: 0/{OFF_FB} state byte mismatches vs RefGameBoy; digests={len(digests)}/400")
    print(f"       Events: phases={events['phase']} chips={events['chips']} speed={events['speed']}")
    print(f"       Compact CU: active max={max_active_cu:,} ({len(active_cus)}f) idle max={max_idle_cu:,} ({len(idle_cus)}f)")
    print(f"       Full 22,560 B + PPU frames verified: {sorted(full_frames)} (shades: "
          + ", ".join(f"f{k}={v['shades']}" for k, v in sorted(full_frames.items(), key=lambda kv: int(kv[0]))) + ")")
    return result


def main():
    ap = argparse.ArgumentParser(description="Build / verify the 2,048-byte Bit Hopper Game Boy ROM")
    ap.add_argument("--verify", action="store_true", help="run SbpfVM + RefGameBoy 400-frame verification")
    ap.add_argument("--no-trace", action="store_true", help="do not write emulator/build/hopper_trace.json")
    args = ap.parse_args()
    rom, meta = build_hopper_rom()
    write_roms(rom)
    print(
        f"BIT HOPPER: {meta['size']:,} B | code+data end=0x{meta['code_end']:04X} "
        f"({meta['code_end'] - 0x150:,} B payload) | entry=0x{meta['entry']:04X} | "
        f"title={meta['title']!r} | hdr_chk=0x{meta['header_checksum']:02X} VALID"
    )
    if args.verify:
        verify(rom, emit_trace=not args.no_trace)


if __name__ == "__main__":
    main()
