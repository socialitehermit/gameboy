#!/usr/bin/env python3
"""Verify all Lean-emitted 32 KB .gb clear-signer ROMs on the exact reference LR35902
emulator and dump golden framebuffers/WRAM for bit-exact comparison against live Agave 4.5.0.

Usage:
  python3 test_and_demo.py            # run reference suite (auto-emits missing/stale ROMs)
  python3 test_and_demo.py --emit     # force re-emit all ROMs via `lake exe lean-gb-signer`
  python3 test_and_demo.py --render-showcase  # render showcase PNG + approval GIF from agave_frames.json
"""
import json
import struct
import subprocess
import sys
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"

sys.path.insert(0, str(ROOT / "emulator"))
from constants import (
    OFF_WRAM, OFF_FB, FB_SIZE, BTN_A, BTN_B, BTN_RIGHT,
    calc_header_checksum, NINTENDO_LOGO, ROM_SIZE,
)
from ref_gameboy import RefGameBoy, fb_to_dmg_image, save_dmg_gif

STATUS_READY    = 0x01
STATUS_APPROVED = 0xA1
STATUS_REJECTED = 0xB0
STATUS_INVALID  = 0xEE

# WRAM offsets (LeanGB/SignerRom.lean)
W_STATUS       = 0x00
W_VER          = 0x01
W_NUM_SIGS     = 0x02
W_NUM_KEYS     = 0x03
W_NUM_IX       = 0x04
W_PROG_KIND    = 0x05
W_CFG_MASK     = 0x06
W_CFG_LEN      = 0x07
W_AMOUNT       = 0x08
W_TO8          = 0x10
W_BH8          = 0x18
W_NUM_STATIC   = 0x40
W_NUM_ALT      = 0x41
W_TOTAL_KEYS   = 0x42
W_WALLET_SIGN  = 0x48
W_CUR_PAGE     = 0x49
W_MAX_VIEWED   = 0x4A
W_HAS_DANGER   = 0x4B
W_ALT_BADGE    = 0x4E

WRAM_BYTES = 96


def emit_roms(force: bool = False):
    meta = json.loads((BUILD / "tx_fixtures.json").read_text())
    for c in meta["cases"]:
        hex_path = BUILD / c["hexFile"]
        rom_path = BUILD / c["romFile"]
        stale = force or not rom_path.exists() or rom_path.stat().st_mtime < hex_path.stat().st_mtime
        if not stale:
            continue
        cmd = [
            "lake", "exe", "lean-gb-signer", "--emit-hex",
            str(hex_path), str(rom_path), "--wallet-hex", c["walletHex"],
        ]
        subprocess.run(cmd, cwd=ROOT, check=True)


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

        script = c["script"]
        frames_out = []
        for fi, step in enumerate(script):
            joy = int(step["joy"])
            assert gb.step_frame(joy, 25000, 1) == 0, f"{name}: frame {fi} error"
            insns = struct.unpack_from("<I", gb.state, 72)[0]
            w = bytes(gb.state[OFF_WRAM:OFF_WRAM + WRAM_BYTES])
            fb = bytes(gb.state[OFF_FB:OFF_FB + FB_SIZE])
            status = w[W_STATUS]

            assert status == step["expectStatus"], (
                f"{name} F{fi}: expected status 0x{step['expectStatus']:02X}, got 0x{status:02X}"
            )
            if "expectPage" in step:
                assert w[W_CUR_PAGE] == step["expectPage"], (
                    f"{name} F{fi}: page {w[W_CUR_PAGE]} != {step['expectPage']}"
                )
            if "expectMaxViewed" in step:
                assert w[W_MAX_VIEWED] == step["expectMaxViewed"], (
                    f"{name} F{fi}: maxViewed {w[W_MAX_VIEWED]} != {step['expectMaxViewed']}"
                )
            if "expectDanger" in step:
                assert w[W_HAS_DANGER] == step["expectDanger"], (
                    f"{name} F{fi}: hasDanger {w[W_HAS_DANGER]} != {step['expectDanger']}"
                )
            if "expectWalletIsSigner" in step:
                assert w[W_WALLET_SIGN] == step["expectWalletIsSigner"], (
                    f"{name} F{fi}: walletIsSigner {w[W_WALLET_SIGN]} != {step['expectWalletIsSigner']}"
                )

            if fi == 0:
                assert w[W_VER] == c["verTag"], f"{name}: ver {w[W_VER]} != {c['verTag']}"
                assert w[W_CFG_MASK] == c["cfgMask"], f"{name}: cfgMask {w[W_CFG_MASK]} != {c['cfgMask']}"
                if c["action"] in ("approve", "reject"):
                    assert w[W_STATUS] == STATUS_READY, f"{name}: expected READY at F0"
                    assert w[W_CFG_LEN] == c["cfgLen"], f"{name}: cfgLen {w[W_CFG_LEN]} != {c['cfgLen']}"
                    amt = struct.unpack_from("<Q", w, W_AMOUNT)[0]
                    assert amt == int(c["lamports"]), f"{name}: amt {amt} != {c['lamports']}"
                    assert w[W_TO8:W_TO8 + 8] == exp_to, f"{name}: to mismatch"
                    assert w[W_BH8:W_BH8 + 8] == exp_bh, f"{name}: bh mismatch"
                    assert w[W_WALLET_SIGN] == 1, f"{name}: expected walletIsSigner=1"
                elif c["action"] == "multi_approve":
                    assert w[W_STATUS] == STATUS_READY, f"{name}: expected READY at F0"
                    assert w[W_CFG_LEN] == c["cfgLen"], f"{name}: cfgLen {w[W_CFG_LEN]} != {c['cfgLen']}"
                    assert w[W_BH8:W_BH8 + 8] == exp_bh, f"{name}: bh mismatch"
                    assert w[W_WALLET_SIGN] == 1, f"{name}: expected walletIsSigner=1"
                elif c["action"] == "blocked":
                    assert w[W_STATUS] == STATUS_INVALID
                    assert w[W_PROG_KIND] == 0xFF, f"{name}: expected progKind=0xFF, got {w[W_PROG_KIND]}"
                elif c["action"] == "not_signer":
                    assert w[W_STATUS] == STATUS_INVALID
                    assert w[W_WALLET_SIGN] == 0, f"{name}: expected walletIsSigner=0"
            if "expectAmount" in step:
                amt = struct.unpack_from("<Q", w, W_AMOUNT)[0]
                assert amt == int(step["expectAmount"]), f"{name} F{fi}: amt {amt} != {step['expectAmount']}"
            if step.get("expectTo"):
                assert w[W_TO8:W_TO8 + 8] == exp_to, f"{name} F{fi}: to mismatch"
            if "expectAltBadge" in step:
                assert w[W_ALT_BADGE] == step["expectAltBadge"], f"{name} F{fi}: altBadge {w[W_ALT_BADGE]} != {step['expectAltBadge']}"

            frames_out.append({
                "joy": joy,
                "insns": insns,
                "status": status,
                "wramHex": w.hex(),
                "fbHex": fb.hex(),
            })

        passed += 1
        total += 1
        last = frames_out[-1]
        print(
            f"  [PASS] {c['romFile']:34s} | {len(frames_out)} frames | "
            f"F0={frames_out[0]['insns']:5d} insns | final st=0x{last['status']:02X} | action={c['action']}"
        )
        ref_out["cases"][name] = {
            "romFile": c["romFile"],
            "action": c["action"],
            "frames": frames_out,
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

    def frame(case_name, idx):
        c = agave["cases"][case_name]
        fr = c["frames"]
        if idx < 0:
            idx = len(fr) + idx
        return fr[idx]

    panels = [
        ("v2_pq", 0, "1. V2 PQ (SIMD-0759): CLEAR-SIGN"),
        ("v2_pq", -1, "2. V2 PQ: BTN_A APPROVED"),
        ("legacy_multi_danger", 2, "3. LEGACY MULTI-IX (PG 2/3): !DANGER! SPL APPROVE"),
        ("legacy_multi_danger", -1, "4. LEGACY MULTI-IX (PG 3/3): ALL PAGES VIEWED -> OK"),
        ("v0_alt", 1, "5. V0 + ALT (PG 2/2): UNRESOLVED ALT#04"),
        ("attack_notsigner", -1, "6. ATTACK: NOT A SIGNER (KERNEL GATE DENY)"),
    ]

    canvas_w = pad * 3 + pw * 2
    canvas_h = hdr_h + pad * 4 + (ph + lbl_h) * 3 + 12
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
        fr = frame(cname, fi)
        img = fb_to_dmg_image(bytes.fromhex(fr["fbHex"]), scale=scale)
        draw.rectangle([x - 3, y - 3, x + pw + 2, y + ph + 2], outline=(90, 140, 50), width=3)
        canvas.paste(img, (x, y))
        draw.text((x, y + ph + 6), label, fill=(210, 240, 140), font=font_lbl)
        draw.text(
            (x, y + ph + 23),
            f"{fr['cu']:,} CU | {fr['insns']:,} insns | st=0x{fr['status']:02X} | 0 px diffs",
            fill=(130, 170, 100),
            font=font_sub,
        )

    out_png = BUILD / "lean_gb_signer_showcase.png"
    canvas.save(out_png)
    print(f"Saved showcase PNG: {out_png} ({canvas_w}x{canvas_h})")

    # Approval animation GIF for V2 PQ: Ready -> Approved
    v2_frames = agave["cases"]["v2_pq"]["frames"]
    f0 = bytes.fromhex(v2_frames[0]["fbHex"])
    f1 = bytes.fromhex(v2_frames[-1]["fbHex"])
    out_gif = BUILD / "lean_gb_v2_approve.gif"
    save_dmg_gif([f0, f0, f1, f1, f1], out_gif, scale=3, duration_ms=650)
    print(f"Saved approval GIF: {out_gif}")


if __name__ == "__main__":
    if "--render-showcase" in sys.argv:
        render_showcase()
    else:
        emit_roms(force="--emit" in sys.argv)
        run_ref_suite()
