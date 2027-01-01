#!/usr/bin/env python3
"""Exhaustive bit-exact verification, CU benchmark, visual DMG renderer, and adversarial suite
for `sbpf-gameboy` (`build/gameboy.so` on exact Agave 4.5.0 oracle `SbpfVM` vs `RefGameBoy`).
"""
import json
import struct
import sys
from pathlib import Path
from PIL import Image, ImageDraw

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "common"))
from sbpf_sim import SbpfVM

from constants import (
    ROM_SIZE, STATE_SIZE, COMPACT_STATE_SIZE, HDR_SIZE,
    pack_compact_state, unpack_compact_state,
    OFF_ROM_BANK, OFF_KEY1, OFF_B,
    OFF_AF, OFF_BC, OFF_DE, OFF_HL, OFF_SP, OFF_PC,
    OFF_LY, OFF_DIV, OFF_TIMA, OFF_IF, OFF_IE, OFF_LCDC, OFF_SCY, OFF_SCX, OFF_BGP,
    OFF_FRAME_COUNT, OFF_TOTAL_INSNS, OFF_TOTAL_CYCLES, OFF_LAST_INSNS, OFF_LAST_HALT_FF,
    OFF_LOOP_READ, OFF_ROM_PUBKEY, OFF_AUTH_16,
    OFF_VRAM, OFF_WRAM, OFF_OAM, OFF_HRAM, OFF_FB,
    FB_WIDTH, FB_HEIGHT, FB_PIXELS, FB_SIZE,
    IX_INIT, IX_WRITE_ROM_CHUNK, IX_STEP_FRAME, IX_CLOSE_ACCT,
    ERR_BAD_IX, ERR_BAD_ACCT, ERR_BAD_ROM, ERR_UNINIT, ERR_ILLEGAL_OP,
    BTN_RIGHT, BTN_LEFT, BTN_UP, BTN_DOWN, BTN_A, BTN_B, BTN_START,
    calc_header_checksum, calc_global_checksum,
)
from gb_asm import GbAsm, encode_tile_2bpp
from ref_gameboy import RefGameBoy, unpack_fb_pixels, fb_to_dmg_image, save_dmg_png, save_dmg_gif

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"
PK_ROM = b"\xAA" * 32
PK_STATE = b"\xBB" * 32


def extract_account_data(inp_buf: bytearray, acct_index: int) -> bytes:
    """Extract account `acct_index` data slice directly from Solana entrypoint input buffer."""
    pos = 8  # skip num_accounts
    idx = 0
    while True:
        dup = inp_buf[pos]
        if dup != 0xFF:
            if idx == acct_index:
                raise ValueError("Duplicate account")
            pos += 8
        else:
            dlen = struct.unpack_from("<Q", inp_buf, pos + 80)[0]
            if idx == acct_index:
                return bytes(inp_buf[pos + 88 : pos + 88 + dlen])
            pos += 88 + dlen + 10240
            pos = (pos + 7) & ~7
            pos += 8
        idx += 1


def build_input_custom(accounts: list[tuple], ix_data: bytes) -> bytearray:
    """Build Solana entrypoint buffer supporting readonly/duplicate/signer account flags for adversarial tests."""
    prog = b"\x11" * 32
    buf = bytearray()
    buf.extend(struct.pack("<Q", len(accounts)))
    for acct in accounts:
        pk, lamports, data, is_writable, is_dup = acct[:5]
        is_signer = acct[5] if len(acct) > 5 else False
        if is_dup:
            buf.append(0)  # dup of acct 0
            buf.extend(b"\x00" * 7)
            continue
        buf.append(0xFF)
        buf.append(1 if is_signer else 0)
        buf.append(1 if is_writable else 0)
        buf.append(0)
        buf.extend(b"\x00" * 4)
        buf.extend(pk)
        buf.extend(prog)
        buf.extend(struct.pack("<Q", lamports))
        buf.extend(struct.pack("<Q", len(data)))
        buf.extend(data)
        buf.extend(b"\x00" * 10240)
        pad = (-len(buf)) % 8
        buf.extend(b"\x00" * pad)
        buf.extend(struct.pack("<Q", 0))
    buf.extend(struct.pack("<Q", len(ix_data)))
    buf.extend(ix_data)
    buf.extend(prog)
    return buf


def vm_init(vm: SbpfVM, rom: bytes, state: bytes) -> tuple[int, int, bytes]:
    inp = vm.build_input([(PK_ROM, 1_000_000, rom), (PK_STATE, 1_000_000, state)], bytes([IX_INIT]))
    res = vm.run(inp)
    return res["ret"], res["total_cu"], extract_account_data(inp, 1)


def vm_write_rom_chunk(vm: SbpfVM, rom: bytes, offset: int, chunk: bytes) -> tuple[int, int, bytes]:
    ix = struct.pack("<BI", IX_WRITE_ROM_CHUNK, offset) + chunk
    inp = build_input_custom([(PK_ROM, 1_000_000, rom, True, False, True)], ix)
    res = vm.run(inp)
    return res["ret"], res["total_cu"], extract_account_data(inp, 0)


def vm_step_frame(vm: SbpfVM, rom: bytes, state: bytes, joy: int, max_insns: int, render_ppu: int = 1, cu_limit: int = 1_400_000) -> tuple[int, int, bytes]:
    ix = struct.pack("<BBHB", IX_STEP_FRAME, joy & 0xFF, max_insns & 0xFFFF, render_ppu & 0xFF)
    inp = vm.build_input([(PK_ROM, 1_000_000, rom), (PK_STATE, 1_000_000, state)], ix)
    res = vm.run(inp, cu_limit=cu_limit)
    return res["ret"], res["total_cu"], extract_account_data(inp, 1)


def compact_wire_len(buf: bytes | bytearray) -> int:
    """Length of the Compact Zero-RLE wire stream (header + RLE payload up to EOF/end)."""
    pos = HDR_SIZE
    dst = HDR_SIZE
    n = len(buf)
    while pos < n and dst < OFF_FB:
        b = buf[pos]
        pos += 1
        if b != 0:
            dst += 1
        else:
            run = buf[pos]
            pos += 1
            if run == 0:
                break
            dst += run
    return pos


def diff_states(label: str, vm_st: bytes, ref_st: bytes) -> int:
    """Assert 100% bit-exactness across entire StateAcct and return pixel diff count."""
    assert len(vm_st) == STATE_SIZE and len(ref_st) == STATE_SIZE
    vm_px = unpack_fb_pixels(vm_st[OFF_FB : OFF_FB + FB_SIZE])
    ref_px = unpack_fb_pixels(ref_st[OFF_FB : OFF_FB + FB_SIZE])
    px_diffs = sum(1 for a, b in zip(vm_px, ref_px) if a != b)
    if vm_st != ref_st:
        # Show detailed diagnostic
        diffs = [(i, vm_st[i], ref_st[i]) for i in range(STATE_SIZE) if vm_st[i] != ref_st[i]]
        first = diffs[:16]
        raise AssertionError(
            f"[{label}] State mismatch! {len(diffs)} byte diffs (pixel diffs={px_diffs}/{FB_PIXELS}). "
            f"First diffs (off, vm, ref): {first}"
        )
    return px_diffs


def run_isa_test(vm: SbpfVM) -> dict:
    rom = (BUILD / "gb_isa_test.gb").read_bytes()
    ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref.init() == 0
    ret, init_cu, vm_st = vm_init(vm, rom, bytes(STATE_SIZE))
    assert ret == 0, f"Init failed: {ret}"
    assert diff_states("isa_init", vm_st, bytes(ref.state)) == 0

    # Measure CPU-only StepFrame vs CPU+PPU StepFrame on fresh copies!
    ret_cpu, cpu_only_cu, _ = vm_step_frame(vm, rom, vm_st, 0, 20000, render_ppu=0)
    assert ret_cpu == 0

    assert ref.step_frame(0, 20000, render_ppu=1) == 0
    ret, full_cu, vm_st = vm_step_frame(vm, rom, vm_st, 0, 20000, render_ppu=1)
    assert ret == 0, f"ISA StepFrame failed: {ret}"
    px_diffs = diff_states("isa_step", vm_st, bytes(ref.state))
    assert px_diffs == 0

    # Verify WRAM test signature: 0xCA, 0xFE, test_count, 0x77 (VBlank ISR marker!)
    wram = vm_st[OFF_WRAM : OFF_WRAM + 16]
    assert wram[0] == 0xCA and wram[1] == 0xFE, f"ISA test failed on ROM! WRAM[0..3]={list(wram[:4])}"
    assert wram[3] == 0x77, f"VBlank ISR did not run! WRAM[3]={wram[3]:#x}"
    test_cnt = wram[2]
    insns = struct.unpack_from("<I", vm_st, OFF_LAST_INSNS)[0]
    halt_ff = vm_st[OFF_LAST_HALT_FF]
    assert halt_ff == 1, "Expected HALT-to-VBlank fast-forward!"

    # Save crisp 3x DMG green screenshot
    png_path = BUILD / "gb_isa_test.png"
    save_dmg_png(vm_st[OFF_FB : OFF_FB + FB_SIZE], png_path, scale=3)

    ppu_cu = full_cu - cpu_only_cu
    return {
        "init_cu": init_cu,
        "cpu_only_cu": cpu_only_cu,
        "full_cu": full_cu,
        "ppu_cu": ppu_cu,
        "insns": insns,
        "cu_per_insn": cpu_only_cu / max(1, insns),
        "rom_asserts": test_cnt,
        "px_diffs": px_diffs,
        "png": str(png_path),
        "fb": vm_st[OFF_FB : OFF_FB + FB_SIZE],
    }


def run_invaders_gameplay(vm: SbpfVM) -> dict:
    rom = (BUILD / "gb_invaders.gb").read_bytes()
    ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref.init() == 0
    ret, init_cu, vm_st = vm_init(vm, rom, bytes(STATE_SIZE))
    assert ret == 0
    assert diff_states("inv_init", vm_st, bytes(ref.state)) == 0

    # Scripted 30-frame live arcade playthrough: move left/right, dodge, fire lasers, destroy aliens!
    script = [
        0,                   # F0: boot & draw initial formation
        BTN_A,               # F1: fire first shot at center-right crab!
        BTN_LEFT,            # F2: strafe left
        BTN_LEFT,            # F3
        BTN_LEFT,            # F4
        BTN_LEFT,            # F5
        BTN_LEFT | BTN_A,    # F6: aim & fire at second alien!
        BTN_LEFT,            # F7
        BTN_LEFT,            # F8
        BTN_UP,              # F9: thrust up slightly
        BTN_A,               # F10: fire!
        BTN_RIGHT,           # F11: sweep right across field
        BTN_RIGHT,           # F12
        BTN_RIGHT,           # F13
        BTN_RIGHT | BTN_A,   # F14: fire!
        BTN_RIGHT,           # F15
        BTN_RIGHT,           # F16
        BTN_RIGHT,           # F17
        BTN_RIGHT,           # F18
        BTN_RIGHT | BTN_A,   # F19: fire at right flank!
        BTN_RIGHT,           # F20
        BTN_RIGHT,           # F21
        BTN_DOWN | BTN_A,    # F22: fire!
        BTN_LEFT,            # F23
        BTN_LEFT,            # F24
        BTN_LEFT | BTN_A,    # F25: fire!
        BTN_LEFT,            # F26
        BTN_LEFT,            # F27
        BTN_A,               # F28: fire!
        0,                   # F29: observe explosion & updated HUD score
    ]

    frames_fb = []
    frame_stats = []
    total_px_diffs = 0

    for fi, joy in enumerate(script):
        # Measure CPU-only CU on this exact pre-step state
        ret_c, cpu_cu, _ = vm_step_frame(vm, rom, vm_st, joy, 25000, render_ppu=0)
        assert ret_c == 0

        assert ref.step_frame(joy, 25000, render_ppu=1) == 0
        ret, full_cu, vm_st = vm_step_frame(vm, rom, vm_st, joy, 25000, render_ppu=1)
        assert ret == 0, f"Invaders frame {fi} failed: {ret}"
        px_diffs = diff_states(f"inv_f{fi}", vm_st, bytes(ref.state))
        total_px_diffs += px_diffs

        insns = struct.unpack_from("<I", vm_st, OFF_LAST_INSNS)[0]
        halt_ff = vm_st[OFF_LAST_HALT_FF]
        assert halt_ff == 1, f"Frame {fi} did not hit HALT-to-VBlank!"
        kills = vm_st[OFF_WRAM + 0x13]
        score = (vm_st[OFF_WRAM + 0x0D] * 1000 + vm_st[OFF_WRAM + 0x0E] * 100 + vm_st[OFF_WRAM + 0x0F] * 10)
        frames_fb.append(vm_st[OFF_FB : OFF_FB + FB_SIZE])
        frame_stats.append({
            "frame": fi,
            "joy": joy,
            "insns": insns,
            "cpu_cu": cpu_cu,
            "ppu_cu": full_cu - cpu_cu,
            "full_cu": full_cu,
            "cu_per_insn": cpu_cu / max(1, insns),
            "kills": kills,
            "score": score,
        })

    assert frame_stats[-1]["kills"] >= 2, f"Expected >= 2 alien kills in gameplay, got {frame_stats[-1]['kills']}"
    assert frame_stats[-1]["score"] == frame_stats[-1]["kills"] * 10

    gif_path = BUILD / "gb_gameplay.gif"
    save_dmg_gif(frames_fb, gif_path, scale=3, duration_ms=110)

    # Steady-state stats (Frames 1..29, after Frame 0 boot tile-upload)
    steady = frame_stats[1:]
    avg_full_cu = sum(s["full_cu"] for s in steady) / len(steady)
    max_full_cu = max(s["full_cu"] for s in steady)
    min_full_cu = min(s["full_cu"] for s in steady)
    avg_cpu_cu = sum(s["cpu_cu"] for s in steady) / len(steady)
    avg_ppu_cu = sum(s["ppu_cu"] for s in steady) / len(steady)
    avg_insns = sum(s["insns"] for s in steady) / len(steady)
    avg_cu_per_insn = sum(s["cpu_cu"] for s in steady) / sum(s["insns"] for s in steady)

    return {
        "init_cu": init_cu,
        "frames": len(script),
        "boot_frame": frame_stats[0],
        "steady_avg_full_cu": avg_full_cu,
        "steady_min_full_cu": min_full_cu,
        "steady_max_full_cu": max_full_cu,
        "steady_avg_cpu_cu": avg_cpu_cu,
        "steady_avg_ppu_cu": avg_ppu_cu,
        "steady_avg_insns": avg_insns,
        "steady_cu_per_insn": avg_cu_per_insn,
        "final_kills": frame_stats[-1]["kills"],
        "final_score": frame_stats[-1]["score"],
        "total_px_diffs": total_px_diffs,
        "gif": str(gif_path),
        "frames_fb": frames_fb,
        "script": script,
        "frame_stats": frame_stats,
    }


def build_showcase_png(isa_fb: bytes, inv_frames_fb: list[bytes]) -> str:
    """Create a 2x3 multi-frame DMG showcase PNG (ISA test + 5 gameplay moments)."""
    picks = [
        ("ISA TEST: DMG CPU OK!", isa_fb),
        ("INVADERS: FRAME 0", inv_frames_fb[0]),
        ("INVADERS: LASER FIRE", inv_frames_fb[5]),
        ("INVADERS: ALIEN HIT!", inv_frames_fb[11]),
        ("INVADERS: MID-WAVE", inv_frames_fb[18]),
        ("INVADERS: SCORE CLIMB", inv_frames_fb[29]),
    ]
    scale = 2
    tile_w = FB_WIDTH * scale   # 320
    tile_h = FB_HEIGHT * scale  # 288
    pad = 16
    hdr_h = 24
    cols, rows = 3, 2
    canvas_w = cols * tile_w + (cols + 1) * pad
    canvas_h = rows * (tile_h + hdr_h) + (rows + 1) * pad
    canvas = Image.new("RGB", (canvas_w, canvas_h), (0x08, 0x1E, 0x08))
    draw = ImageDraw.Draw(canvas)
    for idx, (title, fb) in enumerate(picks):
        r, c = divmod(idx, cols)
        x = pad + c * (tile_w + pad)
        y = pad + r * (tile_h + hdr_h + pad)
        draw.text((x + 4, y + 4), title, fill=(0x9B, 0xBC, 0x0F))
        img = fb_to_dmg_image(fb, scale=scale)
        canvas.paste(img, (x, y + hdr_h))
        draw.rectangle([x - 1, y + hdr_h - 1, x + tile_w, y + hdr_h + tile_h], outline=(0x8B, 0xAC, 0x0F))
    out_path = BUILD / "gb_showcase.png"
    canvas.save(out_path)
    return str(out_path)


def run_edge_case_microtests(vm: SbpfVM) -> tuple[int, int]:
    """Verify bit-exactness on PPU & CPU edge cases: SCX%8!=0, 0x8800 signed tiles, WX!=7,
    8x16 OAM sprites, BG-priority bit 7, TIMA overflow, DAA/ADD SP/CB edge cases, WriteRomChunk."""
    passed = 0
    total = 0

    def check_rom(name: str, rom: bytes, steps: int = 2000, joy: int = 0):
        nonlocal passed, total
        total += 1
        ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
        assert ref.init() == 0
        ret, _, vm_st = vm_init(vm, rom, bytes(STATE_SIZE))
        assert ret == 0
        assert ref.step_frame(joy, steps, render_ppu=1) == 0
        ret, _, vm_st = vm_step_frame(vm, rom, vm_st, joy, steps, render_ppu=1)
        assert ret == 0, f"{name} returned {ret}"
        assert diff_states(name, vm_st, bytes(ref.state)) == 0
        passed += 1

    # 1. PPU Stress ROM: SCX=3 (unaligned!), SCY=5, signed 0x8800 tiles, BGP=0xD2, WX=35 (non-7!),
    #    WY=96, 8x16 sprites with X-flip, Y-flip, OBP1, and BG-priority bit 7 (0x80)!
    g = GbAsm("PPU STRESS")
    g.org(0x0150)
    g.label("start")
    # Write 4 distinct tiles at 0x9000 (signed tile 0..3) and 0x8000 (sprite tiles 0..3)
    g.ld_rr_d16("HL", "tpat"); g.ld_rr_d16("DE", 0x9000); g.ld_rr_d16("BC", 64); g.call("cp")
    g.ld_rr_d16("HL", "tpat"); g.ld_rr_d16("DE", 0x8000); g.ld_rr_d16("BC", 64); g.call("cp")
    g.ld_rr_d16("HL", "tpat"); g.ld_rr_d16("DE", 0x8800); g.ld_rr_d16("BC", 64); g.call("cp")
    # Fill BG map 0x9800 with pattern (including signed negative tile -128 = 0x80!)
    g.ld_rr_d16("HL", 0x9800); g.ld_r_d8("B", 0)
    g.label("mloop")
    g.ld_r_r("A", "B"); g.and_a_d8(3); g.cp_a_d8(3); g.jr_cc("NZ", "m_pos"); g.ld_r_d8("A", 0x80)
    g.label("m_pos")
    g.ldi_hl_a(); g.inc_r("B"); g.jr_cc("NZ", "mloop")
    # Fill Window map 0x9C00
    g.ld_rr_d16("HL", 0x9C00); g.ld_r_d8("A", 2); g.ld_r_d8("B", 128)
    g.label("wloop"); g.ldi_hl_a(); g.dec_r("B"); g.jr_cc("NZ", "wloop")
    # Put 4 OAM sprites (8x16 tall, Xflip, Yflip, BG-prio, OBP1, partially offscreen x=-3, y=-4)
    g.ld_rr_d16("HL", "sprs"); g.ld_rr_d16("DE", 0xFE00); g.ld_rr_d16("BC", 16); g.call("cp")
    # Set registers: SCX=3, SCY=5, BGP=0xD2, OBP0=0xE4, OBP1=0x1B, WY=96, WX=35, LCDC=0xE7 (signed 0x8800, 8x16 OBJ, Win 0x9C00!)
    g.ld_r_d8("A", 5);    g.ldh_a8_a(0x42)
    g.ld_r_d8("A", 3);    g.ldh_a8_a(0x43)
    g.ld_r_d8("A", 0xD2); g.ldh_a8_a(0x47)
    g.ld_r_d8("A", 0xE4); g.ldh_a8_a(0x48)
    g.ld_r_d8("A", 0x1B); g.ldh_a8_a(0x49)
    g.ld_r_d8("A", 96);   g.ldh_a8_a(0x4A)
    g.ld_r_d8("A", 35);   g.ldh_a8_a(0x4B)
    g.ld_r_d8("A", 0xE7); g.ldh_a8_a(0x40)
    # Also enable Timer TIMA overflow (TAC=0x05 -> 16 T-cycle period, TMA=0x80, TIMA=0xF0)
    g.ld_r_d8("A", 0xF0); g.ldh_a8_a(0x05)
    g.ld_r_d8("A", 0x80); g.ldh_a8_a(0x06)
    g.ld_r_d8("A", 0x05); g.ldh_a8_a(0x07)
    g.di(); g.halt()
    g.label("cp")
    g.ldi_a_hl(); g.ld_de_a(); g.inc_rr("DE"); g.dec_rr("BC")
    g.ld_r_r("A", "B"); g.or_a_r("C"); g.jr_cc("NZ", "cp"); g.ret()
    g.label("tpat")
    g.emit_bytes(encode_tile_2bpp(["........", "..####..", ".##..##.", ".#.##.#.", ".#.##.#.", ".##..##.", "..####..", "........"]))
    g.emit_bytes(encode_tile_2bpp(["+-#..#-+", "-#....#-", "#..++..#", "..+##+..", "..+##+..", "#..++..#", "-#....#-", "+-#..#-+"]))
    g.emit_bytes(encode_tile_2bpp(["########", "#++++++#", "#+----+#", "#+-..-#+", "#+-..-#+", "#+----+#", "#++++++#", "########"]))
    g.emit_bytes(encode_tile_2bpp(["##....##", ".##..##.", "..####..", "...##...", "..####..", ".##..##.", "##....##", "........"]))
    g.label("sprs")
    g.emit(16 + 20, 8 + 20, 0, 0x00)   # normal 8x16
    g.emit(16 + 24, 8 + 24, 0, 0x60)   # X+Y flip
    g.emit(16 + 40, 8 + 50, 2, 0x90)   # OBP1 + BG priority bit 7!
    g.emit(16 - 4,  8 - 3,  0, 0x20)   # clipped top-left corner
    check_rom("ppu_stress_scx_signed_win_8x16_bgprio_tima", g.build_rom("start"), steps=4000)

    # 2. Same PPU stress with BGP == 0xE4 and SCX = 5 (tests bg2 BGP==0xE4 fast branch!)
    g2 = GbAsm("PPU SCX E4")
    g2.org(0x0150)
    g2.label("start")
    g2.ld_rr_d16("HL", "tpat"); g2.ld_rr_d16("DE", 0x8000); g2.ld_rr_d16("BC", 32); g2.call("cp")
    g2.ld_r_d8("A", 1); g2.ld_a16_a(0x9800); g2.ld_a16_a(0x9801)
    g2.ld_r_d8("A", 5); g2.ldh_a8_a(0x43)     # SCX = 5
    g2.ld_r_d8("A", 0xE4); g2.ldh_a8_a(0x47)  # BGP = 0xE4
    g2.ld_r_d8("A", 0x91); g2.ldh_a8_a(0x40)
    g2.di(); g2.halt()
    g2.label("cp")
    g2.ldi_a_hl(); g2.ld_de_a(); g2.inc_rr("DE"); g2.dec_rr("BC")
    g2.ld_r_r("A", "B"); g2.or_a_r("C"); g2.jr_cc("NZ", "cp"); g2.ret()
    g2.label("tpat")
    g2.emit_bytes(encode_tile_2bpp(["........"] * 8))
    g2.emit_bytes(encode_tile_2bpp(["#+-..-+.", "+-....-+", "-......-", "........", "........", "-......-", "+-....-+", "#+-..-+#"]))
    check_rom("ppu_scx5_bgpE4", g2.build_rom("start"), steps=1000)

    # 3. LCD Off (LCDC bit 7 == 0) & BG Off (LCDC bit 0 == 0, OBJ On)
    g3 = GbAsm("LCD OFF")
    g3.org(0x0150); g3.label("start")
    g3.ld_r_d8("A", 0x00); g3.ldh_a8_a(0x40); g3.di(); g3.halt()
    check_rom("ppu_lcd_off", g3.build_rom("start"), steps=100)

    g4 = GbAsm("BG OFF")
    g4.org(0x0150); g4.label("start")
    g4.ld_r_d8("A", 0x82); g4.ldh_a8_a(0x40); g4.di(); g4.halt()
    check_rom("ppu_bg_off_obj_on", g4.build_rom("start"), steps=100)

    # 4. CPU ALU/CB/DAA/SP/Stack/Conditional-RET edge cases
    g5 = GbAsm("CPU EDGE")
    g5.org(0x0150); g5.label("start")
    g5.ld_rr_d16("SP", 0xC400)
    # Test every CB shift/rotate on register + (HL)
    g5.ld_r_d8("A", 0x85); g5.rla(); g5.rra(); g5.rlca(); g5.rrca()
    g5.ld_r_d8("B", 0x93)
    for fn in [g5.rlc, g5.rrc, g5.rl, g5.rr, g5.sla, g5.sra, g5.swap, g5.srl]:
        fn("B")
    # Conditional CALL & RET (all 4 CCs: NZ, Z, NC, C)
    g5.xor_a_r("A")  # Z=1, C=0
    g5.call_cc("Z", "sub_z")
    g5.call_cc("NZ", "sub_z")
    g5.call_cc("NC", "sub_nc")
    g5.scf()
    g5.call_cc("C", "sub_c")
    # DAA carry + half-carry edge cases (0x99+0x99, 0x00-0x01)
    g5.ld_r_d8("A", 0x99); g5.add_a_d8(0x99); g5.daa(); g5.ld_a16_a(0xC010)
    g5.ld_r_d8("A", 0x10); g5.sub_a_d8(0x25); g5.daa(); g5.ld_a16_a(0xC011)
    # Read DIV mid-frame (verifies live DIV offset math matches ref_gameboy!)
    g5.ldh_a_a8(0x04); g5.ld_a16_a(0xC012)
    # Read STAT, LY, TAC, IF
    g5.ldh_a_a8(0x41); g5.ld_a16_a(0xC013)
    g5.ldh_a_a8(0x07); g5.ld_a16_a(0xC014)
    g5.ldh_a_a8(0x0F); g5.ld_a16_a(0xC015)
    g5.di(); g5.halt()
    g5.label("sub_z");  g5.inc_r("C"); g5.ret_cc("Z"); g5.ret()
    g5.label("sub_nc"); g5.inc_r("D"); g5.ret_cc("NC"); g5.ret()
    g5.label("sub_c");  g5.inc_r("E"); g5.ret_cc("C"); g5.ret()
    check_rom("cpu_edge_cb_daa_retcc_div", g5.build_rom("start"), steps=2000)

    # 5. WriteRomChunk multi-chunk upload verification
    total += 1
    orig_rom = (BUILD / "gb_invaders.gb").read_bytes()
    buf_rom = bytes(ROM_SIZE)
    chunk_sz = 4096
    for off in range(0, ROM_SIZE, chunk_sz):
        ret, _, buf_rom = vm_write_rom_chunk(vm, buf_rom, off, orig_rom[off : off + chunk_sz])
        assert ret == 0
    assert buf_rom == orig_rom, "WriteRomChunk round-trip mismatch!"
    passed += 1

    return passed, total


def run_adversarial_suite(vm: SbpfVM) -> tuple[int, int, list[tuple[str, int, int]]]:
    """Adversarial rejection suite on SbpfVM: every malformed/hostile call must fail with exact error code."""
    valid_rom = bytearray((BUILD / "gb_isa_test.gb").read_bytes())
    valid_state = bytearray(STATE_SIZE)
    ret, _, init_state = vm_init(vm, bytes(valid_rom), bytes(valid_state))
    assert ret == 0

    cases = []

    def check(name: str, inp: bytearray, expected_err: int):
        res = vm.run(inp)
        got = res["ret"]
        assert got == expected_err, f"Adversarial '{name}': expected err={expected_err}, got {got}"
        cases.append((name, expected_err, got))

    # 1. Bad ROM header checksum (0x014D)
    bad_chk = bytearray(valid_rom)
    bad_chk[0x014D] ^= 0x01
    check("bad_rom_checksum", vm.build_input([(PK_ROM, 1_000_000, bytes(bad_chk)), (PK_STATE, 1_000_000, bytes(STATE_SIZE))], bytes([IX_INIT])), ERR_BAD_ROM)

    # 2. Bad Nintendo logo (0x0104)
    bad_logo = bytearray(valid_rom)
    bad_logo[0x0104] ^= 0xFF
    check("bad_nintendo_logo", vm.build_input([(PK_ROM, 1_000_000, bytes(bad_logo)), (PK_STATE, 1_000_000, bytes(STATE_SIZE))], bytes([IX_INIT])), ERR_BAD_ROM)

    # 3. Uninitialized StateAcct on StepFrame
    ix_sf = struct.pack("<BBHB", IX_STEP_FRAME, 0, 100, 1)
    check("uninitialized_state", vm.build_input([(PK_ROM, 1_000_000, bytes(valid_rom)), (PK_STATE, 1_000_000, bytes(STATE_SIZE))], ix_sf), ERR_UNINIT)

    # 4. OOB WriteRomChunk (offset + len > 32768)
    ix_oob1 = struct.pack("<BI", IX_WRITE_ROM_CHUNK, ROM_SIZE - 4) + b"\x00" * 8
    check("oob_write_rom_chunk", build_input_custom([(PK_ROM, 1_000_000, bytes(valid_rom), True, False, True)], ix_oob1), ERR_BAD_IX)

    # 5. OOB WriteRomChunk (huge u32 offset)
    ix_oob2 = struct.pack("<BI", IX_WRITE_ROM_CHUNK, 0xFFFFF000) + b"\x00" * 4
    check("oob_write_rom_huge_off", build_input_custom([(PK_ROM, 1_000_000, bytes(valid_rom), True, False, True)], ix_oob2), ERR_BAD_IX)

    # 5b. Non-signer WriteRomChunk rejected (prevents ROM griefing on mainnet/devnet)
    ix_w_ok = struct.pack("<BI", IX_WRITE_ROM_CHUNK, 0) + b"\xAA\xBB"
    check("unsigned_write_rom_chunk", build_input_custom([(PK_ROM, 1_000_000, bytes(valid_rom), True, False, False)], ix_w_ok), ERR_BAD_ACCT)

    # 6. Unknown instruction opcode
    check("unknown_ix_op", vm.build_input([(PK_ROM, 1_000_000, bytes(valid_rom)), (PK_STATE, 1_000_000, init_state)], bytes([0x99])), ERR_BAD_IX)

    # 7. Illegal LR35902 opcodes (0xD3, 0xFC, 0xDD)
    for bad_op in (0xD3, 0xFC, 0xDD):
        g = GbAsm("ILLEGAL")
        g.org(0x0150); g.label("start"); g.emit(bad_op)
        bad_op_rom = g.build_rom("start")
        r_i, _, st_i = vm_init(vm, bad_op_rom, bytes(STATE_SIZE))
        assert r_i == 0
        check(f"illegal_lr35902_0x{bad_op:02X}", vm.build_input([(PK_ROM, 1_000_000, bad_op_rom), (PK_STATE, 1_000_000, st_i)], ix_sf), ERR_ILLEGAL_OP)

    # 8. Undersized RomAcct (< 2,048 B)
    check("undersized_rom_acct", vm.build_input([(PK_ROM, 1_000_000, bytes(1024)), (PK_STATE, 1_000_000, bytes(STATE_SIZE))], bytes([IX_INIT])), ERR_BAD_ACCT)

    # 9. Undersized StateAcct (< COMPACT_STATE_SIZE 8,192 B; full 22,560 B and compact >= 8,192 B accepted)
    check("undersized_state_acct_4k", vm.build_input([(PK_ROM, 1_000_000, bytes(valid_rom)), (PK_STATE, 1_000_000, bytes(4096))], bytes([IX_INIT])), ERR_BAD_ACCT)
    check("undersized_state_acct_8191", vm.build_input([(PK_ROM, 1_000_000, bytes(valid_rom)), (PK_STATE, 1_000_000, bytes(8191))], bytes([IX_INIT])), ERR_BAD_ACCT)

    # 10. Duplicate accounts (StateAcct == RomAcct)
    inp_dup = build_input_custom([
        (PK_ROM, 1_000_000, bytes(valid_rom), True, False),
        (PK_ROM, 1_000_000, b"", True, True),
    ], bytes([IX_INIT]))
    check("duplicate_accounts", inp_dup, ERR_BAD_ACCT)

    # 11. Read-only StateAcct
    inp_ro = build_input_custom([
        (PK_ROM, 1_000_000, bytes(valid_rom), False, False),
        (PK_STATE, 1_000_000, bytes(STATE_SIZE), False, False),
    ], bytes([IX_INIT]))
    check("readonly_state_acct", inp_ro, ERR_BAD_ACCT)

    # 12. CloseAccount: non-signer rejected
    inp_close_unsig = build_input_custom([
        (PK_STATE, 158_000_000, init_state, True, False, False),
        (PK_ROM, 10_000, b"", True, False, False),
    ], bytes([IX_CLOSE_ACCT]))
    check("close_acct_unsigned", inp_close_unsig, ERR_BAD_ACCT)

    # 13. CloseAccount: duplicate self-close rejected (prevents lamport inflation)
    inp_close_dup = build_input_custom([
        (PK_STATE, 158_000_000, init_state, True, False, True),
        (PK_STATE, 0, b"", True, True, True),
    ], bytes([IX_CLOSE_ACCT]))
    check("close_acct_duplicate", inp_close_dup, ERR_BAD_ACCT)

    # 14. CloseAccount: valid signed close drains lamports to dest & zeroes data_len
    inp_close_ok = build_input_custom([
        (PK_STATE, 158_000_000, init_state, True, False, True),
        (PK_ROM, 10_000, b"", True, False, False),
    ], bytes([IX_CLOSE_ACCT]))
    res_close = vm.run(inp_close_ok)
    assert res_close["ret"] == 0, f"close_acct_ok failed: {res_close}"
    a0_lamp = struct.unpack_from("<Q", inp_close_ok, 8 + 72)[0]
    a0_dlen = struct.unpack_from("<Q", inp_close_ok, 8 + 80)[0]
    a0_magic = struct.unpack_from("<Q", inp_close_ok, 8 + 88)[0]
    a1_off = 8 + 88 + len(init_state) + 10240
    a1_off = ((a1_off + 7) & ~7) + 8
    a1_lamp = struct.unpack_from("<Q", inp_close_ok, a1_off + 72)[0]
    assert a0_lamp == 0 and a0_dlen == 0 and a0_magic == 0 and a1_lamp == 158_010_000, (
        f"close_acct_ok bad state: a0_lamp={a0_lamp} a0_dlen={a0_dlen} a0_magic={a0_magic} a1_lamp={a1_lamp}"
    )
    cases.append(("close_acct_ok", 0, 0))

    return len(cases), len(cases), cases


def run_adversarial_tests(vm: SbpfVM) -> tuple[int, int, list[tuple[str, int, int]]]:
    """StateAcct header pinning tests (OFF_ROM_PUBKEY 80..111, OFF_AUTH_16 112..127):
    RomAcct swap rejection, authority-locked StepFrame/Init signer enforcement, anti-wipe."""
    rom = (BUILD / "gb_isa_test.gb").read_bytes()
    ix_sf = struct.pack("<BBHB", IX_STEP_FRAME, 0, 100, 0)
    PK_AUTH = b"\xDD" * 32
    PK_ROM_BAD = b"\xCC" * 32
    PK_AUTH_BAD = b"\xEE" * 32

    cases = []

    def run_case(name: str, accounts: list[tuple], ix: bytes, expected_err: int, state_idx: int | None = None):
        inp = build_input_custom(accounts, ix)
        res = vm.run(inp)
        got = res["ret"]
        assert got == expected_err, f"Pinning test '{name}': expected err={expected_err}, got {got}"
        st = extract_account_data(inp, state_idx) if state_idx is not None else None
        cases.append((name, expected_err, got))
        return inp, st

    def accts(state: bytes, rom_pk: bytes = PK_ROM, include_auth: bool = False,
              auth: tuple[bytes, bool] = (PK_AUTH, True)):
        out = [
            (rom_pk, 1_000_000, rom, False, False, False),
            (PK_STATE, 1_000_000, state, True, False, False),
        ]
        if include_auth:
            auth_pk, auth_signer = auth
            out.append((auth_pk, 1_000_000, b"", False, False, auth_signer))
        return out

    # 2-account Init pins RomAcct pubkey and leaves OFF_AUTH_16 zeroed (backward compatible).
    _, locked2 = run_case(
        "pinning_2acct_init",
        accts(bytes(STATE_SIZE)),
        bytes([IX_INIT]),
        0,
        state_idx=1,
    )
    assert locked2[OFF_ROM_PUBKEY : OFF_ROM_PUBKEY + 32] == PK_ROM
    assert locked2[OFF_AUTH_16 : OFF_AUTH_16 + 16] == b"\x00" * 16

    # 1. swapped_rom_on_step_frame: Init with PK_ROM, StepFrame with a different ROM pubkey -> ERR_BAD_ROM
    run_case(
        "swapped_rom_on_step_frame",
        accts(locked2, rom_pk=PK_ROM_BAD),
        ix_sf,
        ERR_BAD_ROM,
    )

    # 3-account Init with signed PK_AUTH pins both keys.
    _, locked3 = run_case(
        "pinning_3acct_init",
        accts(bytes(STATE_SIZE), include_auth=True, auth=(PK_AUTH, True)),
        bytes([IX_INIT]),
        0,
        state_idx=1,
    )
    assert locked3[OFF_ROM_PUBKEY : OFF_ROM_PUBKEY + 32] == PK_ROM
    assert locked3[OFF_AUTH_16 : OFF_AUTH_16 + 16] == PK_AUTH[:16]

    # 2. auth_locked_step_missing_signer: 2-account StepFrame on authority-locked StateAcct -> ERR_BAD_ACCT
    run_case("auth_locked_step_missing_signer", accts(locked3), ix_sf, ERR_BAD_ACCT)

    # 3. auth_locked_step_unsigned_acct2: 3-account StepFrame with PK_AUTH (is_signer=False) -> ERR_BAD_ACCT
    run_case(
        "auth_locked_step_unsigned_acct2",
        accts(locked3, include_auth=True, auth=(PK_AUTH, False)),
        ix_sf,
        ERR_BAD_ACCT,
    )

    # 4. auth_locked_step_wrong_signer: 3-account StepFrame with wrong signer -> ERR_BAD_ACCT
    run_case(
        "auth_locked_step_wrong_signer",
        accts(locked3, include_auth=True, auth=(PK_AUTH_BAD, True)),
        ix_sf,
        ERR_BAD_ACCT,
    )

    # 5. auth_locked_wipe_via_2acct_init: 2-account Init on authority-locked StateAcct -> ERR_BAD_ACCT
    #    and StateAcct bytes remain untouched (anti-wipe check runs before sol_memset_).
    _, wiped = run_case(
        "auth_locked_wipe_via_2acct_init",
        accts(locked3),
        bytes([IX_INIT]),
        ERR_BAD_ACCT,
        state_idx=1,
    )
    assert wiped == locked3, "Rejected 2-account Init modified authority-locked StateAcct!"

    # 5b. 3-account Init with wrong authority signer must also be rejected (key mismatch).
    run_case(
        "auth_locked_wipe_wrong_authority",
        accts(locked3, include_auth=True, auth=(PK_AUTH_BAD, True)),
        bytes([IX_INIT]),
        ERR_BAD_ACCT,
    )

    # 6. auth_locked_valid_step_and_reinit: matching signed Acct[2] succeeds for StepFrame and Init.
    _, stepped = run_case(
        "auth_locked_valid_step",
        accts(locked3, include_auth=True, auth=(PK_AUTH, True)),
        ix_sf,
        0,
        state_idx=1,
    )
    assert stepped[OFF_ROM_PUBKEY : OFF_ROM_PUBKEY + 32] == PK_ROM
    assert stepped[OFF_AUTH_16 : OFF_AUTH_16 + 16] == PK_AUTH[:16]
    _, reinit = run_case(
        "auth_locked_valid_reinit",
        accts(stepped, include_auth=True, auth=(PK_AUTH, True)),
        bytes([IX_INIT]),
        0,
        state_idx=1,
    )
    assert reinit[OFF_ROM_PUBKEY : OFF_ROM_PUBKEY + 32] == PK_ROM
    assert reinit[OFF_AUTH_16 : OFF_AUTH_16 + 16] == PK_AUTH[:16]

    return len(cases), len(cases), cases


def build_mbc1_test_rom() -> bytes:
    """Build 64 KB MBC1 test ROM (4 x 16 KB banks, CGB-capable 0x0143=0x80)."""
    g = GbAsm("MBC1 KEY1")
    g.org(0x0150)
    g.label("start")
    # 1. Boot: bank 1 mapped at 0x4000 -> read marker 0x11
    g.ld_a_a16(0x4000); g.ld_a16_a(0xC000)
    # 2. Switch to bank 2 -> marker 0x22
    g.ld_r_d8("A", 2); g.ld_a16_a(0x2000)
    g.ld_a_a16(0x4000); g.ld_a16_a(0xC001)
    # 3. Switch to bank 3 -> marker 0x33
    g.ld_r_d8("A", 3); g.ld_a16_a(0x2000)
    g.ld_a_a16(0x4000); g.ld_a16_a(0xC002)
    # 4. Write 0 -> MBC1 5-bit register 0 maps to bank 1
    g.ld_r_d8("A", 0); g.ld_a16_a(0x2000)
    g.ld_a_a16(0x4000); g.ld_a16_a(0xC003)
    # 5. Execute code in bank 2: call 0x4010 writes 0x5A to 0xC004
    g.ld_r_d8("A", 2); g.ld_a16_a(0x2000)
    g.call(0x4010)
    # 6. GBC KEY1 (0xFF4D) + STOP double-speed switch: arm bit0, STOP flips bit7
    g.ld_r_d8("A", 1); g.ldh_a8_a(0x4D)
    g.stop()
    g.ldh_a_a8(0x4D); g.ld_a16_a(0xC005)
    # 7. GBC palette registers must be safely ignored
    g.ld_r_d8("A", 0x80); g.ldh_a8_a(0x68)
    g.ld_r_d8("A", 0x55); g.ldh_a8_a(0x69)
    # Done marker
    g.ld_r_d8("A", 0xA5); g.ld_a16_a(0xC006)
    g.di(); g.halt()

    base = bytearray(g.build_rom("start"))
    assert len(base) == ROM_SIZE
    rom = bytearray(4 * 0x4000)
    rom[:ROM_SIZE] = base
    # Fixed-bank window markers for banks 1, 2, 3
    rom[0x4000] = 0x11
    rom[0x8000] = 0x22
    rom[0xC000] = 0x33
    # Bank 2 subroutine at physical 0x8010 (virtual 0x4010 when bank 2 mapped):
    #   ld a, 0x5A ; ld (0xC004), a ; ret
    rom[0x8010:0x8016] = bytes([0x3E, 0x5A, 0xEA, 0x04, 0xC0, 0xC9])
    # CGB-capable + MBC1 + 64 KB ROM size header
    rom[0x0143] = 0x80
    rom[0x0147] = 0x01
    rom[0x0148] = 0x01
    rom[0x014D] = calc_header_checksum(rom)
    gchk = calc_global_checksum(rom)
    rom[0x014E] = (gchk >> 8) & 0xFF
    rom[0x014F] = gchk & 0xFF
    return bytes(rom)


def run_mbc1_key1_test(vm: SbpfVM) -> dict:
    """Verify 64 KB MBC1 ROM banking, banked code execution, and GBC KEY1/STOP, bit-exact."""
    rom = build_mbc1_test_rom()
    assert len(rom) == 0x10000
    assert rom[0x0143] == 0x80 and rom[0x0147] == 0x01 and rom[0x0148] == 0x01
    (BUILD / "gb_mbc1_test.gb").write_bytes(rom)

    ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref.init() == 0
    ret, init_cu, vm_st = vm_init(vm, rom, bytes(STATE_SIZE))
    assert ret == 0, f"MBC1 Init failed: {ret}"
    assert diff_states("mbc1_init", vm_st, bytes(ref.state)) == 0
    assert vm_st[OFF_ROM_BANK] == 1 and vm_st[OFF_KEY1] == 0

    assert ref.step_frame(0, 2000, render_ppu=1) == 0
    ret, cu, vm_st = vm_step_frame(vm, rom, vm_st, 0, 2000, render_ppu=1)
    assert ret == 0, f"MBC1 StepFrame failed: {ret}"
    px_diffs = diff_states("mbc1_key1", vm_st, bytes(ref.state))
    assert px_diffs == 0
    assert vm_st[OFF_FB : OFF_FB + FB_SIZE] == bytes(FB_SIZE)  # LCDC default off -> blank FB

    wram = vm_st[OFF_WRAM : OFF_WRAM + 8]
    assert wram[0] == 0x11, f"Boot bank 1 mismatch: {wram[0]:#x}"
    assert wram[1] == 0x22, f"Bank 2 switch mismatch: {wram[1]:#x}"
    assert wram[2] == 0x33, f"Bank 3 switch mismatch: {wram[2]:#x}"
    assert wram[3] == 0x11, f"MBC1 bank 0->1 mapping mismatch: {wram[3]:#x}"
    assert wram[4] == 0x5A, f"Bank 2 code execution mismatch: {wram[4]:#x}"
    assert wram[5] == 0xFE and (wram[5] & 0x80) == 0x80, f"KEY1 read mismatch: {wram[5]:#x}"
    assert wram[6] == 0xA5, "MBC1/KEY1 test ROM did not complete"
    assert vm_st[OFF_KEY1] == 0x80
    assert vm_st[OFF_ROM_BANK] == 2

    # Init validates 16 KB multiple and <= 512 KB maximum
    ret_bad_align, _, _ = vm_init(vm, rom + b"\x00", bytes(STATE_SIZE))
    assert ret_bad_align == ERR_BAD_ACCT, f"Non-16KB-multiple ROM accepted: {ret_bad_align}"
    ret_bad_big, _, _ = vm_init(vm, rom * 9, bytes(STATE_SIZE))
    assert ret_bad_big == ERR_BAD_ACCT, f"Oversized ROM accepted: {ret_bad_big}"

    # WriteRomChunk accepts offsets up to full 64 KB account, rejects beyond it
    ret_wr, _, uploaded = vm_write_rom_chunk(vm, rom, 0xF000, b"\xAB" * 0x1000)
    assert ret_wr == 0, f"64KB WriteRomChunk failed: {ret_wr}"
    assert uploaded[0xF000:0x10000] == b"\xAB" * 0x1000
    ret_oob, _, _ = vm_write_rom_chunk(vm, rom, 0xF800, b"\x00" * 0x1000)
    assert ret_oob == ERR_BAD_IX, f"64KB WriteRomChunk OOB accepted: {ret_oob}"

    return {"init_cu": init_cu, "step_cu": cu, "px_diffs": px_diffs, "wram": list(wram[:7])}


def run_vblank_irq_test(vm: SbpfVM) -> dict:
    """Busy-wait VBlank IRQ (no HALT): main polls HRAM FF85 set by the ISR; RETI ends the frame."""
    g = GbAsm("VB IRQ")
    g.org(0x0040)
    g.push("AF")
    g.ld_a_a16(0xC000); g.inc_r("A"); g.ld_a16_a(0xC000)
    g.ld_r_d8("A", 1); g.ldh_a8_a(0x85)
    g.pop("AF"); g.reti()
    g.org(0x0150); g.label("start")
    g.di(); g.ld_r_d8("A", 0x01); g.ldh_a8_a(0xFF)
    g.ld_r_d8("A", 0x91); g.ldh_a8_a(0x40)
    g.ei()
    g.label("wait")
    g.ldh_a_a8(0x85); g.and_a_r("A"); g.jr_cc("Z", "wait")
    g.xor_a_r("A"); g.ldh_a8_a(0x85)
    g.ld_a_a16(0xC001); g.inc_r("A"); g.ld_a16_a(0xC001)
    g.jr("wait")
    rom = g.build_rom("start")
    ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref.init() == 0
    ret, _, vm_st = vm_init(vm, rom, bytes(STATE_SIZE))
    assert ret == 0
    cu = 0
    for f in range(3):
        assert ref.step_frame(0, 25000, render_ppu=1) == 0
        ret, cu, vm_st = vm_step_frame(vm, rom, vm_st, 0, 25000, render_ppu=1, cu_limit=2_000_000)
        assert ret == 0
        assert diff_states(f"vblank_irq_f{f}", vm_st, bytes(ref.state)) == 0
    assert ref.state[OFF_WRAM] == 3, f"Expected 3 VBlank ISRs, got {ref.state[OFF_WRAM]}"
    assert ref.state[OFF_WRAM + 1] == 2, f"Expected 2 main wait-loop passes, got {ref.state[OFF_WRAM + 1]}"
    return {"cu": cu, "isr_count": ref.state[OFF_WRAM]}


def run_idle_loop_gate_test(vm: SbpfVM) -> dict:
    """Idle-loop VBlank fast-forward gate: OFF_LOOP_READ / OFF_LOOP_WRITE parity with docs/gb.js."""
    # (a) Pure register delay loop with LCD on: no IO/HRAM reads -> must NOT fast-forward.
    g = GbAsm("IDLE REG LOOP")
    g.org(0x0150); g.label("start")
    g.ld_r_d8("A", 0x91); g.ldh_a8_a(0x40)         # LCD on
    g.ei(); g.nop()
    g.ld_r_d8("B", 200)
    g.label("loop")
    g.dec_r("B"); g.jr_cc("NZ", "loop")
    g.halt()
    rom_a = g.build_rom("start")
    ref_a = RefGameBoy(rom_a, rom_pubkey=PK_ROM); assert ref_a.init() == 0
    ret, _, vm_st = vm_init(vm, rom_a, bytes(STATE_SIZE)); assert ret == 0
    assert ref_a.step_frame(0, 25000, render_ppu=1) == 0
    ret, _, vm_st = vm_step_frame(vm, rom_a, vm_st, 0, 25000, render_ppu=1); assert ret == 0
    assert diff_states("idle_reg_loop", vm_st, bytes(ref_a.state)) == 0
    insns_a = struct.unpack_from("<I", ref_a.state, OFF_LAST_INSNS)[0]
    assert insns_a < 1000, f"Register delay loop fast-forwarded: executed={insns_a}"
    assert ref_a.state[OFF_B] == 0, f"Register delay loop incomplete: B={ref_a.state[OFF_B]}"

    # (b) IO polling loop: LDH A,(0x44) sets OFF_LOOP_READ -> fast-forwards to VBlank.
    g = GbAsm("IDLE IO LOOP")
    g.org(0x0150); g.label("start")
    g.ld_r_d8("A", 0x91); g.ldh_a8_a(0x40)         # LCD on
    g.ei(); g.nop()
    g.label("loop")
    g.ldh_a_a8(0x44); g.cp_a_d8(144); g.jr_cc("C", "loop")
    g.halt()
    rom_b = g.build_rom("start")
    ref_b = RefGameBoy(rom_b, rom_pubkey=PK_ROM); assert ref_b.init() == 0
    ret, _, vm_st = vm_init(vm, rom_b, bytes(STATE_SIZE)); assert ret == 0
    assert ref_b.step_frame(0, 25000, render_ppu=1) == 0
    ret, _, vm_st = vm_step_frame(vm, rom_b, vm_st, 0, 25000, render_ppu=1); assert ret == 0
    assert diff_states("idle_io_loop", vm_st, bytes(ref_b.state)) == 0
    insns_b = struct.unpack_from("<I", ref_b.state, OFF_LAST_INSNS)[0]
    assert insns_b >= 16416, f"IO polling loop did not fast-forward: executed={insns_b}"

    # (c) POP / RET with SP in HRAM (0xFFFC): HRAM fast paths must set OFF_LOOP_READ.
    g = GbAsm("HRAM POP")
    g.org(0x0150); g.label("start")
    g.ld_rr_d16("SP", 0xFFFC)
    g.label("loop")
    g.pop("BC")
    g.ld_rr_d16("SP", 0xFFFC)
    g.jr("loop")
    rom_c = g.build_rom("start")
    ref_c = RefGameBoy(rom_c, rom_pubkey=PK_ROM); assert ref_c.init() == 0
    ret, _, vm_st = vm_init(vm, rom_c, bytes(STATE_SIZE)); assert ret == 0
    assert ref_c.step_frame(0, 300, render_ppu=0) == 0
    ret, _, vm_st = vm_step_frame(vm, rom_c, vm_st, 0, 300, render_ppu=0); assert ret == 0
    assert diff_states("hram_pop", vm_st, bytes(ref_c.state)) == 0
    assert ref_c.state[OFF_LOOP_READ] == 1, f"HRAM POP did not set OFF_LOOP_READ: {ref_c.state[OFF_LOOP_READ]}"

    g = GbAsm("HRAM RET")
    g.org(0x0150); g.label("start")
    g.ld_rr_d16("SP", 0xFFFC)
    g.ld_r_d8("A", 0x60); g.ldh_a8_a(0xFC)         # return addr low  = 0x0160
    g.ld_r_d8("A", 0x01); g.ldh_a8_a(0xFD)         # return addr high = 0x01
    g.ret()
    g.org(0x0160); g.label("after")
    g.nop(); g.jr("after")
    rom_d = g.build_rom("start")
    ref_d = RefGameBoy(rom_d, rom_pubkey=PK_ROM); assert ref_d.init() == 0
    ret, _, vm_st = vm_init(vm, rom_d, bytes(STATE_SIZE)); assert ret == 0
    assert ref_d.step_frame(0, 300, render_ppu=0) == 0
    ret, _, vm_st = vm_step_frame(vm, rom_d, vm_st, 0, 300, render_ppu=0); assert ret == 0
    assert diff_states("hram_ret", vm_st, bytes(ref_d.state)) == 0
    assert ref_d.state[OFF_LOOP_READ] == 1, f"HRAM RET did not set OFF_LOOP_READ: {ref_d.state[OFF_LOOP_READ]}"

    return {"reg_insns": insns_a, "io_insns": insns_b}


def run_sbc_boundary_test(vm: SbpfVM) -> dict:
    """Exhaustive boundary test for standalone SBC (r, (HL), d8) and all fused SBC/sub16 peepholes
    across (A=0x00, B=0xFF, C=1) [diff=-256], (0x00, 0xFF, C=0), (0xFF, 0x00, C=1),
    (0x00, 0x00, C=1), (0x00, 0x00, C=0), and (0x10, 0x0F, C=1)."""
    vectors = [
        (0x00, 0xFF, 1),  # diff = -256 -> A=0x00, F=0xF0 (Z=1, N=1, H=1, C=1)
        (0x00, 0xFF, 0),  # diff = -255 -> A=0x01, F=0x70 (Z=0, N=1, H=1, C=1)
        (0xFF, 0x00, 1),  # diff = +254 -> A=0xFE, F=0x60 (Z=0, N=1, H=1, C=0)
        (0x00, 0x00, 1),  # diff = -1   -> A=0xFF, F=0x70 (Z=0, N=1, H=1, C=1)
        (0x00, 0x00, 0),  # diff = 0    -> A=0x00, F=0xC0 (Z=1, N=1, H=0, C=0)
        (0x10, 0x0F, 1),  # diff = 0    -> A=0x00, F=0xE0 (Z=1, N=1, H=1, C=0)
    ]

    g = GbAsm("SBC BOUNDARY")
    g.org(0x0150)
    g.label("start")
    g.di()
    g.ld_rr_d16("SP", 0xDFFE)
    out_ptr = 0xC200

    def emit_set_cy(cy: int):
        if cy:
            g.scf()
        else:
            g.and_a_r("A")  # clears C

    def emit_save_af():
        nonlocal out_ptr
        # Push AF -> pop DE -> write E (flags) and D (A) to out_ptr!
        g.emit(0xF5, 0xD1)
        g.ld_r_r("A", "D"); g.ld_a16_a(out_ptr)
        g.ld_r_r("A", "E"); g.ld_a16_a(out_ptr + 1)
        out_ptr += 2

    # 1..3: Standalone SBC A, B (0x98), SBC A, (HL) (0x9E), SBC A, d8 (0xDE)
    for a_val, b_val, cy in vectors:
        # SBC A, B
        emit_set_cy(cy)
        g.ld_r_d8("A", a_val); g.ld_r_d8("B", b_val)
        g.emit(0x98)
        emit_save_af()

        # SBC A, (HL) (standalone, followed by F5 PUSH AF so unfused)
        g.ld_r_d8("A", b_val); g.ld_a16_a(0xC100)
        g.ld_rr_d16("HL", 0xC100)
        emit_set_cy(cy)
        g.ld_r_d8("A", a_val)
        g.emit(0x9E)
        emit_save_af()

        # SBC A, d8
        emit_set_cy(cy)
        g.ld_r_d8("A", a_val)
        g.emit(0xDE, b_val)
        emit_save_af()

    # 4: Fused op1a_sbc_de (1A 9E 12 1C 2C) across all 6 vectors (plus E=0xFF, L=0xFF wrap!)
    for idx, (a_val, b_val, cy) in enumerate(vectors):
        de_addr = 0xC110 if idx < 5 else 0xC1FF
        hl_addr = 0xC120 if idx < 5 else 0xC3FF
        g.ld_r_d8("A", a_val); g.ld_a16_a(de_addr)
        g.ld_r_d8("A", b_val); g.ld_a16_a(hl_addr)
        g.ld_rr_d16("DE", de_addr); g.ld_rr_d16("HL", hl_addr)
        emit_set_cy(cy)
        g.emit(0x1A, 0x9E, 0x12, 0x1C, 0x2C)
        emit_save_af()

    # 5: Fused op1a_sbc_bc_chk (1A 9E 02 1C 2C 0C) across all 6 vectors (with C=0xFF wrap on idx=0!)
    for idx, (a_val, b_val, cy) in enumerate(vectors):
        bc_addr = 0xC4FF if idx == 0 else (0xC410 + idx)
        g.ld_r_d8("A", a_val); g.ld_a16_a(0xC130)
        g.ld_r_d8("A", b_val); g.ld_a16_a(0xC140)
        g.ld_rr_d16("DE", 0xC130); g.ld_rr_d16("HL", 0xC140); g.ld_rr_d16("BC", bc_addr)
        emit_set_cy(cy)
        g.emit(0x1A, 0x9E, 0x02, 0x1C, 0x2C, 0x0C)
        emit_save_af()

    # 6: Fused op1a_fe_sub_chk (1A 9E 02 13 23 03) across all 6 vectors
    for idx, (a_val, b_val, cy) in enumerate(vectors):
        g.ld_r_d8("A", a_val); g.ld_a16_a(0xC150)
        g.ld_r_d8("A", b_val); g.ld_a16_a(0xC160)
        g.ld_rr_d16("DE", 0xC150); g.ld_rr_d16("HL", 0xC160); g.ld_rr_d16("BC", 0xC430 + idx)
        emit_set_cy(cy)
        g.emit(0x1A, 0x9E, 0x02, 0x13, 0x23, 0x03)
        emit_save_af()

    # 7: Fused op1a_ml_sub_lo (1A 9E 02 1C 23 0C) with HL in ROM (0x3900..0x3905) AND HL in WRAM
    for idx, (a_val, b_val, cy) in enumerate(vectors):
        # HL in ROM at 0x3900 + idx
        g.ld_r_d8("A", a_val); g.ld_a16_a(0xC170)
        g.ld_rr_d16("DE", 0xC170); g.ld_rr_d16("HL", 0x3900 + idx); g.ld_rr_d16("BC", 0xC450 + idx)
        emit_set_cy(cy)
        g.emit(0x1A, 0x9E, 0x02, 0x1C, 0x23, 0x0C)
        emit_save_af()
        # HL in WRAM
        g.ld_r_d8("A", a_val); g.ld_a16_a(0xC170)
        g.ld_r_d8("A", b_val); g.ld_a16_a(0xC180)
        g.ld_rr_d16("DE", 0xC170); g.ld_rr_d16("HL", 0xC180); g.ld_rr_d16("BC", 0xC460 + idx)
        emit_set_cy(cy)
        g.emit(0x1A, 0x9E, 0x02, 0x1C, 0x23, 0x0C)
        emit_save_af()

    # 8: Fused op1a_ml_sub_mid (1A DE 00 02 1C 0C 25) with (A=0x00, C=1) and (A=0x00, C=0)
    for a_val, cy in [(0x00, 1), (0x00, 0), (0xFF, 1), (0x01, 1)]:
        g.ld_r_d8("A", a_val); g.ld_a16_a(0xC190)
        g.ld_rr_d16("DE", 0xC190); g.ld_rr_d16("BC", 0xC480); g.ld_r_d8("H", 0x01)
        emit_set_cy(cy)
        g.emit(0x1A, 0xDE, 0x00, 0x02, 0x1C, 0x0C, 0x25)
        emit_save_af()

    # 9: Fused op7b_sub16 (7B 96 5F 26 3C 7A 9E 57 30 01 0D) across 4 16-bit LUT slots at 0x3A00/0x3C00:
    #   slot 0: E=0x00, D=0x00, lo=0x01, hi=0xFF -> borrow0=1, diff_hi = 0 - 255 - 1 = -256! (C=0x00 -> 0xFF)
    #   slot 1: E=0x05, D=0x00, lo=0x05, hi=0xFF -> borrow0=0, diff_hi = 0 - 255 - 0 = -255! (C=0x01 -> 0x00)
    #   slot 2: E=0x00, D=0xFF, lo=0x01, hi=0xFE -> borrow0=1, diff_hi = 255 - 254 - 1 = 0!  (no DEC C)
    #   slot 3: E=0x00, D=0x00, lo=0x00, hi=0x00 -> borrow0=0, diff_hi = 0!                  (no DEC C)
    sub16_cases = [
        (0, 0x00, 0x00, 0x00),
        (1, 0x05, 0x00, 0x01),
        (2, 0x00, 0xFF, 0x42),
        (3, 0x00, 0x00, 0x42),
    ]
    for slot, e_in, d_in, c_in in sub16_cases:
        g.ld_r_d8("E", e_in); g.ld_r_d8("D", d_in); g.ld_r_d8("C", c_in)
        g.ld_rr_d16("HL", 0x3A00 + slot)
        g.emit(0x7B, 0x96, 0x5F, 0x26, 0x3C, 0x7A, 0x9E, 0x57, 0x30, 0x01, 0x0D)
        # Save C, D, E, then AF
        g.emit(0xF5)
        g.ld_r_r("A", "C"); g.ld_a16_a(out_ptr)
        g.ld_r_r("A", "D"); g.ld_a16_a(out_ptr + 1)
        g.ld_r_r("A", "E"); g.ld_a16_a(out_ptr + 2)
        out_ptr += 3
        g.emit(0xD1)
        g.ld_r_r("A", "D"); g.ld_a16_a(out_ptr)
        g.ld_r_r("A", "E"); g.ld_a16_a(out_ptr + 1)
        out_ptr += 2

    g.halt()

    rom = bytearray(g.build_rom("start"))
    # Populate ROM operands for op1a_ml_sub_lo at 0x3900..0x3905
    for idx, (_, b_val, _) in enumerate(vectors):
        rom[0x3900 + idx] = b_val
    # Populate ROM table entries for op7b_sub16 at 0x3A00..0x3A03 (lo) and 0x3C00..0x3C03 (hi)
    for slot, lo_b, hi_b in [(0, 0x01, 0xFF), (1, 0x05, 0xFF), (2, 0x01, 0xFE), (3, 0x00, 0x00)]:
        rom[0x3A00 + slot] = lo_b
        rom[0x3C00 + slot] = hi_b
    rom[0x014D] = calc_header_checksum(rom)
    gchk = calc_global_checksum(rom)
    rom[0x014E] = (gchk >> 8) & 0xFF
    rom[0x014F] = gchk & 0xFF
    rom_bytes = bytes(rom)

    ref = RefGameBoy(rom_bytes, rom_pubkey=PK_ROM)
    assert ref.init() == 0
    ret, _, vm_st = vm_init(vm, rom_bytes, bytes(STATE_SIZE))
    assert ret == 0
    assert ref.step_frame(0, 10000, render_ppu=0) == 0
    ret, cu, vm_st = vm_step_frame(vm, rom_bytes, vm_st, 0, 10000, render_ppu=0)
    assert ret == 0
    assert diff_states("sbc_boundary_all_paths", vm_st, bytes(ref.state)) == 0

    # Explicitly assert (A=0x00, B=0xFF, C=1) [diff=-256] produced A=0x00, F=0xF0 (Z=1,N=1,H=1,C=1)
    # on standalone SBC A,B / SBC A,(HL) / SBC A,d8 and C=0xFF, D=0x00, E=0xFF, F&0x10==0x10 on op7b_sub16 slot 0!
    w0 = vm_st[OFF_WRAM + 0x200 : OFF_WRAM + 0x206]
    assert list(w0) == [0x00, 0xF0, 0x00, 0xF0, 0x00, 0xF0], f"Standalone SBC -256 mismatch: {[hex(x) for x in w0]}"
    # Check last 4 op7b_sub16 records (5 bytes each: C, D, E, A, F)
    sub16_off = OFF_WRAM + (out_ptr - 0xC000) - 20
    s0 = list(vm_st[sub16_off : sub16_off + 5])
    assert s0 == [0xFF, 0x00, 0xFF, 0x00, 0x70], f"op7b_sub16 -256 slot 0 mismatch: {[hex(x) for x in s0]}"
    return {"cu": cu, "checks": (out_ptr - 0xC200) // 2}


def run_compact_rle_test(vm: SbpfVM) -> dict:
    """Compact Zero-RLE StateAcct (8,192 B) lossless parity vs RefGameBoy on real ROMs."""
    PK_AUTH = b"\xDD" * 32

    def vm_step_compact(rom: bytes, st: bytes, joy: int, max_insns: int, auth: bool = False,
                        cu_limit: int = 1_400_000) -> tuple[int, int, bytes]:
        ix = struct.pack("<BBHB", IX_STEP_FRAME, joy & 0xFF, max_insns & 0xFFFF, 1)
        accts = [
            (PK_ROM, 1_000_000, rom, False, False, False),
            (PK_STATE, 1_000_000, st, True, False, False),
        ]
        if auth:
            accts.append((PK_AUTH, 1_000_000, b"", False, False, True))
        inp = build_input_custom(accts, ix)
        res = vm.run(inp, cu_limit=cu_limit)
        return res["ret"], res["total_cu"], extract_account_data(inp, 1)

    def check_frame(label: str, rom: bytes, ref: RefGameBoy, st: bytes, joy: int,
                    max_insns: int, auth: bool = False) -> tuple[int, int, bytes]:
        assert ref.step_frame(joy, max_insns, render_ppu=0) == 0, f"{label}: ref StepFrame failed"
        ret, cu, st2 = vm_step_compact(rom, st, joy, max_insns, auth=auth)
        assert ret == 0, f"{label}: compact StepFrame returned {ret}"
        assert len(st2) == COMPACT_STATE_SIZE
        raw = unpack_compact_state(st2)
        ref_raw = bytes(ref.state)
        if raw[:OFF_FB] != ref_raw[:OFF_FB]:
            diffs = [(i, raw[i], ref_raw[i]) for i in range(OFF_FB) if raw[i] != ref_raw[i]]
            raise AssertionError(
                f"{label}: {len(diffs)} byte diffs over 0..{OFF_FB}; first {diffs[:16]}"
            )
        assert raw[OFF_FB:] == bytes(STATE_SIZE - OFF_FB), f"{label}: compact FB must be omitted/zero"
        pk = ref.pack_compact()
        wlen = compact_wire_len(st2)
        assert wlen == compact_wire_len(pk), f"{label}: wire len {wlen} != packed {compact_wire_len(pk)}"
        assert st2[:wlen] == pk[:wlen], f"{label}: compact RLE stream mismatch vs pack_compact_state"
        return cu, wlen, st2

    # 1. Real Tetris: boot (320 frames) + Start pulses (320/330/340) + active Type-A gameplay.
    tet_rom = (ROOT.parent / "docs" / "roms" / "gb_tetris.gb").read_bytes()
    tet_ref = RefGameBoy(tet_rom, rom_pubkey=PK_ROM)
    assert tet_ref.init() == 0
    ret, tet_init_cu, tet_st = vm_init(vm, tet_rom, bytes(COMPACT_STATE_SIZE))
    assert ret == 0, f"compact Tetris Init failed: {ret}"
    assert tet_st == tet_ref.pack_compact(), "compact Init bytes != pack_compact_state"
    assert unpack_compact_state(tet_st)[:OFF_FB] == bytes(tet_ref.state)[:OFF_FB]
    tmp_ref = RefGameBoy(tet_rom, rom_pubkey=PK_ROM)
    tmp_ref.load_compact(tet_st)
    assert bytes(tmp_ref.state)[:OFF_FB] == bytes(tet_ref.state)[:OFF_FB]

    gameplay_seq = [
        BTN_LEFT, 0, BTN_RIGHT, 0, BTN_DOWN, 0, BTN_A, 0,
        BTN_RIGHT | BTN_A, 0, BTN_LEFT, 0, BTN_DOWN, BTN_B, 0,
    ]
    tet_frames = 360
    tet_max_wire = 0
    tet_max_cu = 0
    tet_total_cu = 0
    gameplay_wram = set()
    for f in range(tet_frames):
        if f in (320, 321, 330, 331, 340, 341):
            joy = BTN_START
        elif 345 <= f < 345 + len(gameplay_seq):
            joy = gameplay_seq[f - 345]
        else:
            joy = 0
        cu, wlen, tet_st = check_frame(f"tetris_compact_f{f}", tet_rom, tet_ref, tet_st, joy, 25000)
        tet_max_wire = max(tet_max_wire, wlen)
        tet_max_cu = max(tet_max_cu, cu)
        tet_total_cu += cu
        if 345 <= f < 345 + len(gameplay_seq):
            gameplay_wram.add(bytes(tet_ref.state[OFF_WRAM : OFF_WRAM + 4]))
    assert tet_ref.state[OFF_HRAM + 0x61] == 0x00, (
        f"Tetris did not reach active Type-A gameplay (HRAM61={tet_ref.state[OFF_HRAM + 0x61]:#x})"
    )
    assert tet_ref.state[OFF_HRAM + 0x40] != 0x00, "Tetris active gameplay marker HRAM40 == 0"
    assert len(gameplay_wram) >= 2, "Tetris gameplay inputs did not mutate WRAM state"
    assert tet_max_wire < 7_500, f"Tetris compact wire size {tet_max_wire:,} B >= 7,500 B"
    assert tet_max_wire <= COMPACT_STATE_SIZE

    # 2. Real signer_multi4.gb with 3-account authority lock (PK_AUTH) on 8,192 B compact StateAcct.
    sig_rom = (ROOT.parent / "docs" / "roms" / "signer_multi4.gb").read_bytes()
    sig_ref = RefGameBoy(sig_rom, rom_pubkey=PK_ROM, auth_pubkey=PK_AUTH)
    assert sig_ref.init() == 0
    inp_sig_init = build_input_custom([
        (PK_ROM, 1_000_000, sig_rom, False, False, False),
        (PK_STATE, 1_000_000, bytes(COMPACT_STATE_SIZE), True, False, False),
        (PK_AUTH, 1_000_000, b"", False, False, True),
    ], bytes([IX_INIT]))
    res_sig_init = vm.run(inp_sig_init)
    assert res_sig_init["ret"] == 0, f"compact signer 3-acct Init failed: {res_sig_init['ret']}"
    sig_init_cu = res_sig_init["total_cu"]
    sig_st = extract_account_data(inp_sig_init, 1)
    assert sig_st == sig_ref.pack_compact(), "compact signer Init bytes != pack_compact_state"
    assert sig_st[OFF_ROM_PUBKEY : OFF_ROM_PUBKEY + 32] == PK_ROM
    assert sig_st[OFF_AUTH_16 : OFF_AUTH_16 + 16] == PK_AUTH[:16]

    sig_frames = 0
    sig_max_wire = 0
    sig_max_cu = 0
    for label, joy, maxi in [("boot", 0, 25000), ("a_press", BTN_A, 25000), ("a_rel", 0, 5000)]:
        cu, wlen, sig_st = check_frame(f"signer_compact_{label}", sig_rom, sig_ref, sig_st, joy, maxi, auth=True)
        sig_frames += 1
        sig_max_wire = max(sig_max_wire, wlen)
        sig_max_cu = max(sig_max_cu, cu)
    for pidx, btn in enumerate((BTN_UP, BTN_DOWN, BTN_LEFT, BTN_RIGHT)):
        cu, wlen, sig_st = check_frame(f"signer_compact_pass{pidx}", sig_rom, sig_ref, sig_st, btn, 25000, auth=True)
        sig_frames += 1
        sig_max_wire = max(sig_max_wire, wlen)
        sig_max_cu = max(sig_max_cu, cu)
        if sig_ref.state[OFF_WRAM] != 0x51:
            cu, wlen, sig_st = check_frame(f"signer_compact_pass{pidx}_rel", sig_rom, sig_ref, sig_st, 0, 5000, auth=True)
            sig_frames += 1
            sig_max_wire = max(sig_max_wire, wlen)
            sig_max_cu = max(sig_max_cu, cu)
    assert sig_ref.state[OFF_WRAM] == 0x51, f"expected signing status 0x51, got {sig_ref.state[OFF_WRAM]:#x}"

    sign_cus = []
    prev_sig_raw = bytes(sig_ref.state)
    for sidx in range(2):
        cu, wlen, sig_st = check_frame(f"signer_compact_sign{sidx}", sig_rom, sig_ref, sig_st, 0, 65000, auth=True)
        sig_frames += 1
        sign_cus.append(cu)
        sig_max_wire = max(sig_max_wire, wlen)
        sig_max_cu = max(sig_max_cu, cu)
        assert bytes(sig_ref.state) != prev_sig_raw, f"signing chunk {sidx} did not advance state"
        prev_sig_raw = bytes(sig_ref.state)
    assert sig_ref.state[OFF_WRAM] in (0x51, 0xA1), f"unexpected signing status {sig_ref.state[OFF_WRAM]:#x}"
    assert sig_max_wire <= COMPACT_STATE_SIZE

    # Malformed compact RLE must be rejected with ERR_BAD_ACCT (2) on-chain (and ValueError in Python).
    ix_sf = struct.pack("<BBHB", IX_STEP_FRAME, 0, 100, 1)

    def run_bad_rle(name: str, bad_state: bytes | bytearray) -> int:
        inp = build_input_custom([
            (PK_ROM, 1_000_000, sig_rom, False, False, False),
            (PK_STATE, 1_000_000, bytes(bad_state), True, False, False),
            (PK_AUTH, 1_000_000, b"", False, False, True),
        ], ix_sf)
        res = vm.run(inp)
        assert res["ret"] == ERR_BAD_ACCT, f"{name}: expected ERR_BAD_ACCT({ERR_BAD_ACCT}), got {res['ret']}"
        return res["ret"]

    # Truncated zero-run: 8,063 literals then a lone trailing 0x00 at the final byte.
    bad_trunc = bytearray(sig_st)
    bad_trunc[HDR_SIZE : COMPACT_STATE_SIZE - 1] = b"\xFF" * (COMPACT_STATE_SIZE - 1 - HDR_SIZE)
    bad_trunc[COMPACT_STATE_SIZE - 1] = 0x00
    try:
        unpack_compact_state(bad_trunc)
        raise AssertionError("unpack_compact_state accepted truncated zero-run")
    except ValueError:
        pass
    trunc_ret = run_bad_rle("compact_truncated_zero_run", bad_trunc)

    # Overflow: 65 x [0x00, 0xFF] zero-runs reach dst=16,703; final [0x00, 0xFF] overflows 16,800.
    bad_ovf = bytearray(sig_st)
    bad_ovf[HDR_SIZE:COMPACT_STATE_SIZE] = bytes(COMPACT_STATE_SIZE - HDR_SIZE)
    payload = b"\x00\xFF" * 66
    bad_ovf[HDR_SIZE : HDR_SIZE + len(payload)] = payload
    try:
        unpack_compact_state(bad_ovf)
        raise AssertionError("unpack_compact_state accepted overflowing zero-run")
    except ValueError:
        pass
    ovf_ret = run_bad_rle("compact_overflow_zero_run", bad_ovf)

    # 3. Undersized StateAcct (< 8,192 B) rejected on Init and StepFrame with ERR_BAD_ACCT.
    undersized = {}
    for sz in (4096, 8191):
        inp_u = vm.build_input([
            (PK_ROM, 1_000_000, sig_rom),
            (PK_STATE, 1_000_000, bytes(sz)),
        ], bytes([IX_INIT]))
        res_u = vm.run(inp_u)
        assert res_u["ret"] == ERR_BAD_ACCT, f"undersized Init {sz}: expected ERR_BAD_ACCT, got {res_u['ret']}"
        undersized[f"init_{sz}"] = res_u["ret"]
    inp_u_sf = build_input_custom([
        (PK_ROM, 1_000_000, sig_rom, False, False, False),
        (PK_STATE, 1_000_000, bytes(sig_st[:8191]), True, False, False),
        (PK_AUTH, 1_000_000, b"", False, False, True),
    ], ix_sf)
    res_u_sf = vm.run(inp_u_sf)
    assert res_u_sf["ret"] == ERR_BAD_ACCT, f"undersized StepFrame 8191: expected ERR_BAD_ACCT, got {res_u_sf['ret']}"
    undersized["step_8191"] = res_u_sf["ret"]

    return {
        "tetris_frames": tet_frames,
        "tetris_init_cu": tet_init_cu,
        "tetris_max_cu": tet_max_cu,
        "tetris_total_cu": tet_total_cu,
        "tetris_max_wire": tet_max_wire,
        "signer_frames": sig_frames,
        "signer_init_cu": sig_init_cu,
        "signer_max_cu": sig_max_cu,
        "signer_max_wire": sig_max_wire,
        "signer_sign_cus": sign_cus,
        "signer_status": sig_ref.state[OFF_WRAM],
        "malformed_trunc_ret": trunc_ret,
        "malformed_ovf_ret": ovf_ret,
        "undersized": undersized,
    }


def run_tetris_test(vm: SbpfVM) -> dict:
    """Real 32 KB Tetris (World) (Rev A): LY==148 LCD init wait + busy-wait VBlank IRQ boot frames."""
    rom_path = ROOT.parent / "docs" / "roms" / "gb_tetris.gb"
    rom = rom_path.read_bytes()
    assert len(rom) == ROM_SIZE
    ref = RefGameBoy(rom, rom_pubkey=PK_ROM)
    assert ref.init() == 0
    ret, init_cu, vm_st = vm_init(vm, rom, bytes(STATE_SIZE))
    assert ret == 0
    assert diff_states("tetris_init", vm_st, bytes(ref.state)) == 0
    last_cu = 0
    for f in range(4):
        assert ref.step_frame(0, 25000, render_ppu=1) == 0
        ret, last_cu, vm_st = vm_step_frame(vm, rom, vm_st, 0, 25000, render_ppu=1)
        assert ret == 0
        assert diff_states(f"tetris_boot_f{f}", vm_st, bytes(ref.state)) == 0
    fb = bytes(ref.state[OFF_FB : OFF_FB + FB_SIZE])
    assert sum(1 for b in fb if b) == 1959, "Tetris copyright screen did not render by frame 4"
    # Steady VBlank-spin frames: idle-loop fast-forward must keep them under 150k CU
    steady_cu = 0
    for f in range(2):
        assert ref.step_frame(0, 25000, render_ppu=1) == 0
        ret, steady_cu, vm_st = vm_step_frame(vm, rom, vm_st, 0, 25000, render_ppu=1)
        assert ret == 0
        assert diff_states(f"tetris_steady_f{f}", vm_st, bytes(ref.state)) == 0
    assert steady_cu < 150_000, f"Tetris steady frame regressed to {steady_cu:,} CU (expected < 150,000)"
    return {"init_cu": init_cu, "step_cu": last_cu, "fb_nonzero": 1959, "steady_cu": steady_cu}


def main():
    elf = (BUILD / "gameboy.so").read_bytes()
    vm = SbpfVM(elf)

    print(f"=== sbpf-gameboy Verification & Benchmark (ELF: {len(elf):,} B, StateAcct: {STATE_SIZE:,} B) ===\n")

    isa = run_isa_test(vm)
    print(f"[PASS] gb_isa_test.gb ({isa['rom_asserts']} on-ROM asserts + VBlank ISR + OAM DMA)")
    print(f"       Init CU           : {isa['init_cu']:,} CU")
    print(f"       StepFrame CPU-only: {isa['cpu_only_cu']:,} CU ({isa['insns']:,} LR35902 insns = {isa['cu_per_insn']:.2f} CU/insn)")
    print(f"       StepFrame CPU+PPU : {isa['full_cu']:,} CU (160x144 PPU render = {isa['ppu_cu']:,} CU)")
    print(f"       Pixel diffs       : {isa['px_diffs']}/{FB_PIXELS} (100% BIT-EXACT across all {STATE_SIZE:,} state bytes!)")
    print(f"       PNG saved         : {isa['png']}\n")

    inv = run_invaders_gameplay(vm)
    bf = inv["boot_frame"]
    print(f"[PASS] gb_invaders.gb ({inv['frames']} live interactive frames, {inv['final_kills']} alien kills, score={inv['final_score']:04d})")
    print(f"       Init CU           : {inv['init_cu']:,} CU")
    print(f"       Frame 0 (boot)    : {bf['full_cu']:,} CU (CPU={bf['cpu_cu']:,} [{bf['insns']:,} insns] + PPU={bf['ppu_cu']:,} CU)")
    print(f"       Steady Frames 1-29: avg {inv['steady_avg_full_cu']:,.1f} CU (min {inv['steady_min_full_cu']:,} / max {inv['steady_max_full_cu']:,} CU)")
    print(f"         CPU-only avg    : {inv['steady_avg_cpu_cu']:,.1f} CU ({inv['steady_avg_insns']:.1f} LR35902 insns/frame = {inv['steady_cu_per_insn']:.2f} CU/insn)")
    print(f"         160x144 PPU avg : {inv['steady_avg_ppu_cu']:,.1f} CU (BG + SCY scroll + Window HUD + OAM sprites!)")
    print(f"       Total pixel diffs : {inv['total_px_diffs']}/{FB_PIXELS * inv['frames']:,} (0/{FB_PIXELS} on ALL {inv['frames']} frames!)")
    print(f"       GIF saved         : {inv['gif']}\n")

    showcase_path = build_showcase_png(isa["fb"], inv["frames_fb"])
    print(f"[PASS] Showcase PNG      : {showcase_path}\n")

    edge_pass, edge_tot = run_edge_case_microtests(vm)
    print(f"[PASS] Edge-case suite   : {edge_pass}/{edge_tot} passed (0/{FB_PIXELS} pixel diffs on all PPU/CPU edge modes!)")

    adv_pass, adv_tot, adv_cases = run_adversarial_suite(vm)
    print(f"[PASS] Adversarial suite : {adv_pass}/{adv_tot} REJECTED with exact error codes:")
    for name, exp, got in adv_cases:
        print(f"         - {name:26s}: err={got} (expected {exp})")

    pin_pass, pin_tot, pin_cases = run_adversarial_tests(vm)
    print(f"[PASS] StateAcct pinning : {pin_pass}/{pin_tot} passed (ROM pin + authority lock + anti-wipe):")
    for name, exp, got in pin_cases:
        print(f"         - {name:34s}: err={got} (expected {exp})")

    mbc = run_mbc1_key1_test(vm)
    print(f"[PASS] gb_mbc1_test.gb   : 64 KB MBC1 4-bank + GBC KEY1/STOP (wram={[hex(x) for x in mbc['wram']]})")
    print(f"       StepFrame CU      : {mbc['step_cu']:,} CU, pixel diffs: {mbc['px_diffs']}/{FB_PIXELS} (0/{STATE_SIZE} state byte diffs)")
    print(f"       ROM saved         : {BUILD / 'gb_mbc1_test.gb'}\n")

    vb = run_vblank_irq_test(vm)
    print(f"[PASS] VBlank IRQ busy-wait : 3 frames bit-exact, {vb['isr_count']} ISRs (no HALT)")

    idle = run_idle_loop_gate_test(vm)
    print(f"[PASS] Idle-loop VBlank gate: reg-delay executed={idle['reg_insns']} (<1000, no FF), IO-poll executed={idle['io_insns']} (>=16416, FF), HRAM POP/RET OFF_LOOP_READ=1 bit-exact")

    sbc_b = run_sbc_boundary_test(vm)
    print(f"[PASS] SBC/-256 boundary    : {sbc_b['checks']} standalone & fused register/flag checks bit-exact ({sbc_b['cu']:,} CU)")

    tet = run_tetris_test(vm)
    print(f"[PASS] gb_tetris.gb (World Rev A, 32 KB): 4 boot frames + 2 steady frames bit-exact, copyright screen 1,959 B FB")
    print(f"       Init CU           : {tet['init_cu']:,} CU | Boot frame CU: {tet['step_cu']:,} CU | Steady frame CU: {tet['steady_cu']:,} CU (idle-loop fast-forward)")

    cr = run_compact_rle_test(vm)
    print(f"[PASS] Compact Zero-RLE StateAcct ({COMPACT_STATE_SIZE:,} B = 0.0216 SOL, 63.7% smaller than {STATE_SIZE:,} B):")
    print(f"       Tetris: {cr['tetris_frames']} frames (boot + Start pulses + active Type-A gameplay), 0/{OFF_FB:,} byte diffs vs RefGameBoy")
    print(f"       Max compressed wire size: {cr['tetris_max_wire']:,} B (< 7,500 B <= {COMPACT_STATE_SIZE:,} B)")
    print(f"       Init CU {cr['tetris_init_cu']:,} | max StepFrame CU {cr['tetris_max_cu']:,} | total StepFrame CU {cr['tetris_total_cu']:,}")
    print(f"       signer_multi4.gb 3-acct auth: {cr['signer_frames']} frames, 0/{OFF_FB:,} byte diffs; max wire {cr['signer_max_wire']:,} B")
    print(f"       signer Init CU {cr['signer_init_cu']:,} | max StepFrame CU {cr['signer_max_cu']:,} | signing chunks CU {cr['signer_sign_cus']}")
    print(f"       Malformed RLE rejected: truncated={cr['malformed_trunc_ret']}, overflow={cr['malformed_ovf_ret']} (ERR_BAD_ACCT={ERR_BAD_ACCT}); undersized={cr['undersized']}\n")

    # Save reference vectors for bench_agave_gameboy.mjs live verification!
    vectors = {
        "isa_fb_hex": isa["fb"].hex(),
        "isa_insns": isa["insns"],
        "isa_rom_asserts": isa["rom_asserts"],
        "invaders_script": inv["script"][:12],
        "invaders_frames_hex": [fb.hex() for fb in inv["frames_fb"][:12]],
        "invaders_frame_scores": [s["score"] for s in inv["frame_stats"][:12]],
        "invaders_frame_kills": [s["kills"] for s in inv["frame_stats"][:12]],
        "invaders_frame_insns": [s["insns"] for s in inv["frame_stats"][:12]],
    }
    vec_path = BUILD / "ref_vectors.json"
    vec_path.write_text(json.dumps(vectors))
    print(f"\nSaved reference verification vectors: {vec_path}")
    print("\nALL sbpf-gameboy TESTS PASSED 100% BIT-EXACT!")


if __name__ == "__main__":
    main()
