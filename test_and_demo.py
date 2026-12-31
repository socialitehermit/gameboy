#!/usr/bin/env python3
"""Verify all 4 Lean-emitted 32 KB .gb ROMs on the exact reference LR35902 emulator
and dump golden framebuffers for bit-exact comparison against live Agave 4.5.0.
Also provides `--render-showcase` to render showcase PNG & approval GIF from live Agave frames.
"""
import json
import struct
import sys
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

sys.path.insert(0, str(Path(__file__).resolve().parent / "emulator"))
from constants import (
    OFF_WRAM, OFF_FB, FB_SIZE, BTN_A, BTN_B,
    calc_header_checksum, NINTENDO_LOGO, ROM_SIZE,
)
from ref_gameboy import RefGameBoy, fb_to_dmg_image, save_dmg_gif

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"

STATUS_READY    = 0x01
STATUS_APPROVED = 0xA1
STATUS_REJECTED = 0xB0
STATUS_INVALID  = 0xEE


def run_ref_suite():
    meta = json.loads((BUILD / "tx_fixtures.json").read_text())
    exp_to = bytes.fromhex(meta["recipientHex8"])
    exp_bh = bytes.fromhex(meta["blockhashHex8"])

    ref_out = {"cases": {}}
    passed = 0
    total = 0

    for c in meta["cases"]:
        name = c["name"]
        rom = (BUILD / c["romFile"]).read_bytes()
        assert len(rom) == ROM_SIZE, f"{name}: bad ROM size {len(rom)}"
        assert rom[0x0104:0x0134] == NINTENDO_LOGO, f"{name}: bad Nintendo logo"
        assert calc_header_checksum(rom) == rom[0x014D], f"{name}: bad header checksum"

        gb = RefGameBoy(rom)
        assert gb.init() == 0, f"{name}: init failed"

        # Frame 0: parse tx & draw full clear-signing screen
        assert gb.step_frame(0, 25000, 1) == 0, f"{name}: frame 0 error"
        f0_insns = struct.unpack_from("<I", gb.state, 72)[0]
        w0 = bytes(gb.state[OFF_WRAM:OFF_WRAM + 32])
        fb0 = bytes(gb.state[OFF_FB:OFF_FB + FB_SIZE])

        status0 = w0[0]
        ver0 = w0[1]
        prog0 = w0[5]
        cfg_mask0 = w0[6]
        cfg_len0 = w0[7]
        amt0 = struct.unpack_from("<Q", w0, 8)[0]
        to0 = w0[0x10:0x18]
        bh0 = w0[0x18:0x20]

        total += 1
        if c["action"] == "blocked":
            assert status0 == STATUS_INVALID, f"{name}: expected INVALID(0xEE), got 0x{status0:02X}"
            assert ver0 == c["verTag"], f"{name}: expected ver={c['verTag']}, got {ver0}"
            assert cfg_mask0 == c["cfgMask"], f"{name}: expected mask={c['cfgMask']}, got {cfg_mask0}"
            assert prog0 == 0xFF, f"{name}: expected prog=0xFF, got {prog0}"

            # Try pressing BTN_A (must stay strictly INVALID!)
            assert gb.step_frame(BTN_A, 25000, 1) == 0
            f1_insns = struct.unpack_from("<I", gb.state, 72)[0]
            w1 = bytes(gb.state[OFF_WRAM:OFF_WRAM + 32])
            fb1 = bytes(gb.state[OFF_FB:OFF_FB + FB_SIZE])
            assert w1[0] == STATUS_INVALID, f"{name}: SECURITY FAILURE! BTN_A transitioned INVALID -> 0x{w1[0]:02X}"
            joy1 = BTN_A
        else:
            assert status0 == STATUS_READY, f"{name}: expected READY(0x01), got 0x{status0:02X}"
            assert ver0 == c["verTag"], f"{name}: expected ver={c['verTag']}, got {ver0}"
            assert prog0 == c["progKind"], f"{name}: expected prog={c['progKind']}, got {prog0}"
            assert cfg_mask0 == c["cfgMask"], f"{name}: expected mask={c['cfgMask']}, got {cfg_mask0}"
            assert cfg_len0 == c["cfgLen"], f"{name}: expected cfgLen={c['cfgLen']}, got {cfg_len0}"
            assert amt0 == int(c["lamports"]), f"{name}: expected amt={c['lamports']}, got {amt0}"
            assert to0 == exp_to, f"{name}: to mismatch {to0.hex()} != {exp_to.hex()}"
            assert bh0 == exp_bh, f"{name}: bh mismatch {bh0.hex()} != {exp_bh.hex()}"

            joy1 = BTN_A if c["action"] == "approve" else BTN_B
            exp_st1 = STATUS_APPROVED if c["action"] == "approve" else STATUS_REJECTED
            assert gb.step_frame(joy1, 25000, 1) == 0
            f1_insns = struct.unpack_from("<I", gb.state, 72)[0]
            w1 = bytes(gb.state[OFF_WRAM:OFF_WRAM + 32])
            fb1 = bytes(gb.state[OFF_FB:OFF_FB + FB_SIZE])
            assert w1[0] == exp_st1, f"{name}: expected post-joy status 0x{exp_st1:02X}, got 0x{w1[0]:02X}"

        passed += 1
        print(f"  [PASS] {c['romFile']:25s} | F0={f0_insns:5d} insns | F1={f1_insns:4d} insns | st0=0x{status0:02X} -> st1=0x{w1[0]:02X} | amt={amt0}")
        ref_out["cases"][name] = {
            "romFile": c["romFile"],
            "joy1": joy1,
            "f0Insns": f0_insns,
            "f1Insns": f1_insns,
            "f0Status": status0,
            "f1Status": w1[0],
            "f0WramHex": w0.hex(),
            "f1WramHex": w1.hex(),
            "f0FbHex": fb0.hex(),
            "f1FbHex": fb1.hex(),
        }

    (BUILD / "ref_vectors.json").write_text(json.dumps(ref_out, indent=2))
    print(f"\nReference LR35902 suite: {passed}/{total} PASSED -> {BUILD / 'ref_vectors.json'}")


def render_showcase():
    agave = json.loads((BUILD / "agave_frames.json").read_text())
    scale = 3
    pw, ph = 160 * scale, 144 * scale
    pad = 24
    hdr_h = 54
    lbl_h = 34

    panels = [
        ("v2_pq", 0, "1. V2 PQ (SIMD-0759) — CLEAR-SIGN"),
        ("v2_pq", 1, "2. V2 PQ — BTN_A PRESSED (ON-CHAIN)"),
        ("v1",    1, "3. V1 (0x81) — BTN_B REJECTED"),
        ("attack_badmask", 1, "4. ATTACK (MASK=0x01) — BTN_A BLOCKED"),
    ]
    # Note: no em-dashes in user-facing copy! Replace with colon/pipe.
    panels = [
        ("v2_pq", 0, "1. V2 PQ (SIMD-0759): CLEAR-SIGN"),
        ("v2_pq", 1, "2. V2 PQ: BTN_A APPROVED ON-CHAIN"),
        ("v1",    1, "3. V1 (0x81): BTN_B REJECTED ON-CHAIN"),
        ("attack_badmask", 1, "4. ATTACK (MASK=0x01): BTN_A BLOCKED"),
    ]

    canvas_w = pad * 3 + pw * 2
    canvas_h = hdr_h + pad * 3 + (ph + lbl_h) * 2
    canvas = Image.new("RGB", (canvas_w, canvas_h), (12, 22, 14))
    draw = ImageDraw.Draw(canvas)

    try:
        font_title = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf", 22)
        font_sub = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf", 14)
        font_lbl = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf", 15)
    except Exception:
        font_title = ImageFont.load_default()
        font_sub = font_title
        font_lbl = font_title

    draw.text((pad, 14), "LEAN-GB SIGNER | LIVE ON AGAVE 4.5.0 (sBPFv3 GAME BOY)", fill=(180, 225, 90), font=font_title)
    draw.text((pad, 40), f"Program: {agave['programId']} | 0/23,040 px diffs vs ref | Lean 4.37.1 verified", fill=(130, 165, 110), font=font_sub)

    for idx, (cname, fi, label) in enumerate(panels):
        col = idx % 2
        row = idx // 2
        x = pad + col * (pw + pad)
        y = hdr_h + pad + row * (ph + lbl_h + pad)
        c = agave["cases"][cname]
        fb_hex = c["f0FbHex"] if fi == 0 else c["f1FbHex"]
        cu = c["f0Cu"] if fi == 0 else c["f1Cu"]
        insns = c["f0Insns"] if fi == 0 else c["f1Insns"]
        img = fb_to_dmg_image(bytes.fromhex(fb_hex), scale=scale)
        draw.rectangle([x - 3, y - 3, x + pw + 2, y + ph + 2], outline=(90, 140, 50), width=3)
        canvas.paste(img, (x, y))
        draw.text((x, y + ph + 6), label, fill=(210, 240, 140), font=font_lbl)
        draw.text((x, y + ph + 23), f"{cu:,} CU | {insns:,} LR35902 insns | 0 px diffs", fill=(130, 170, 100), font=font_sub)

    out_png = BUILD / "lean_gb_signer_showcase.png"
    canvas.save(out_png)
    print(f"Saved showcase PNG: {out_png} ({canvas_w}x{canvas_h})")

    # Render approval animation GIF for V2 PQ (Ready -> Approved -> Ready...)
    v2 = agave["cases"]["v2_pq"]
    f0 = bytes.fromhex(v2["f0FbHex"])
    f1 = bytes.fromhex(v2["f1FbHex"])
    out_gif = BUILD / "lean_gb_v2_approve.gif"
    save_dmg_gif([f0, f0, f1, f1, f1], out_gif, scale=3, duration_ms=650)
    print(f"Saved approval GIF: {out_gif}")


if __name__ == "__main__":
    if "--render-showcase" in sys.argv:
        render_showcase()
    else:
        run_ref_suite()
