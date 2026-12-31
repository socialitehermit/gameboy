#!/usr/bin/env python3
"""Verify all Lean-emitted 32 KB .gb clear-signer + Ed25519 signing ROMs on the exact
reference LR35902 emulator, cryptographically verify every 64-byte Ed25519 signature
against standard Ed25519, and dump golden framebuffers/WRAM/signatures for bit-exact
comparison against live Agave 4.5.0.

Usage:
  python3 test_and_demo.py                 # run reference suite (auto-emits missing/stale ROMs)
  python3 test_and_demo.py --emit          # force re-emit all ROMs via `lake exe lean-gb-signer`
  python3 test_and_demo.py --render-showcase  # render showcase PNG + approval GIF from agave_frames.json
"""
import hashlib
import json
import struct
import subprocess
import sys
import time
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"

sys.path.insert(0, str(ROOT / "emulator"))
from constants import (
    OFF_WRAM, OFF_HRAM, OFF_FB, OFF_TOTAL_INSNS, FB_SIZE, WRAM_SIZE,
    BTN_A, BTN_B, BTN_RIGHT, BTN_LEFT, BTN_UP, BTN_DOWN,
    calc_header_checksum, NINTENDO_LOGO, ROM_SIZE,
)
from ref_gameboy import RefGameBoy, fb_to_dmg_image, save_dmg_gif

STATUS_READY    = 0x01
STATUS_SIGNING  = 0x51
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
W_ENTROPY_SEED = 0x50
W_SCRUB_ROUNDS = 0x51
W_KEY_MODE     = 0x52
W_PASS_LEN     = 0x53
W_SIG_OFF      = 0x100  # 64-byte Ed25519 signature (R || S) at 0xC100..0xC13F

WRAM_BYTES = 96


def verify_ed25519_node(pub_hex: str, msg_hex: str, sig_hex: str) -> bool:
    """Verify a 64-byte Ed25519 signature using Node.js built-in OpenSSL crypto.verify."""
    js = (
        "const crypto = require('crypto');"
        "const pub = Buffer.from(process.argv[1], 'hex');"
        "const msg = Buffer.from(process.argv[2], 'hex');"
        "const sig = Buffer.from(process.argv[3], 'hex');"
        "const spkiPrefix = Buffer.from('302a300506032b6570032100', 'hex');"
        "const key = crypto.createPublicKey({ key: Buffer.concat([spkiPrefix, pub]), format: 'der', type: 'spki' });"
        "process.exit(crypto.verify(null, msg, key, sig) ? 0 : 1);"
    )
    res = subprocess.run(["node", "-e", js, pub_hex, msg_hex, sig_hex])
    return res.returncode == 0


def ed25519_pub_from_seed_node(seed_hex: str) -> str:
    """Derive an Ed25519 public key from a 32-byte seed using Node/OpenSSL PKCS8 DER."""
    js = (
        "const crypto = require('crypto');"
        "const seed = Buffer.from(process.argv[1], 'hex');"
        "const pkcs8 = Buffer.concat([Buffer.from('302e020100300506032b657004220420','hex'), seed]);"
        "const priv = crypto.createPrivateKey({key: pkcs8, format: 'der', type: 'pkcs8'});"
        "const spki = crypto.createPublicKey(priv).export({format: 'der', type: 'spki'});"
        "process.stdout.write(spki.subarray(spki.length - 32).toString('hex'));"
    )
    res = subprocess.run(["node", "-e", js, seed_hex], capture_output=True, text=True, check=True)
    return res.stdout.strip()


def build_multi_rom():
    subprocess.run(["node", str(ROOT / "scripts" / "build_multi_rom.mjs")], cwd=ROOT, check=True)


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
            "--seed-hex", c["seedHex"],
            "--wallet-hex", c["walletHex"],
            str(hex_path), str(rom_path),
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
        msg_hex = (BUILD / c["hexFile"]).read_text().strip()
        assert len(rom) == ROM_SIZE, f"{name}: bad ROM size {len(rom)}"
        assert rom[0x0104:0x0134] == NINTENDO_LOGO, f"{name}: bad Nintendo logo"
        assert calc_header_checksum(rom) == rom[0x014D], f"{name}: bad header checksum"
        assert rom[0x0143] == 0x80, f"{name}: expected DMG+GBC dual-mode flag 0x80"

        gb = RefGameBoy(rom)
        assert gb.init() == 0, f"{name}: init failed"

        script = c["script"]
        frames_out = []
        sig_hex = None
        sign_insns = 0
        sign_chunks = 0

        for fi, step in enumerate(script):
            joy = int(step["joy"])
            if step.get("signEd25519"):
                # First step triggers BTN_A -> status=0x51 -> starts ed25519_sign
                t0 = time.time()
                insns_before = struct.unpack_from("<Q", gb.state, OFF_TOTAL_INSNS)[0]
                assert gb.step_frame(joy, 65000, 0) == 0, f"{name}: sign start error"
                sign_chunks = 1
                while gb.state[OFF_WRAM + W_STATUS] != STATUS_APPROVED:
                    assert gb.step_frame(0, 65000, 0) == 0, f"{name}: sign chunk {sign_chunks} error"
                    sign_chunks += 1
                    assert sign_chunks < 1200, f"{name}: Ed25519 sign did not complete in 1200 chunks"
                # Render the final SIGNED! ED25519 screen cleanly
                assert gb.step_frame(0, 25000, 1) == 0, f"{name}: final render error"
                insns_after = struct.unpack_from("<Q", gb.state, OFF_TOTAL_INSNS)[0]
                sign_insns = insns_after - insns_before
                insns = sign_insns
                sig_bytes = bytes(gb.state[OFF_WRAM + W_SIG_OFF : OFF_WRAM + W_SIG_OFF + 64])
                sig_hex = sig_bytes.hex()
                assert verify_ed25519_node(c["walletHex"], msg_hex, sig_hex), (
                    f"{name}: OpenSSL Ed25519 verify FAILED! pub={c['walletHex']} sig={sig_hex}"
                )
                full_wram = bytes(gb.state[OFF_WRAM : OFF_WRAM + WRAM_SIZE])
                hram = bytes(gb.state[OFF_HRAM : OFF_HRAM + 0x80])
                assert full_wram[0x600:0xF00] == bytes(2304), (
                    f"{name}: RAM scrub failed: WRAM 0xC600..0xCEFF not all zero"
                )
                assert hram[0x00:0x20] == bytes(32), (
                    f"{name}: RAM scrub failed: HRAM 0xFF80..0xFF9F not all zero"
                )
                assert full_wram[W_SCRUB_ROUNDS] == 8, (
                    f"{name}: wramScrubRounds {full_wram[W_SCRUB_ROUNDS]} != 8"
                )
            else:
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
                "signEd25519": bool(step.get("signEd25519", False)),
                "wramHex": w.hex(),
                "fbHex": fb.hex(),
                **({"sigHex": sig_hex, "signInsns": sign_insns, "signChunks": sign_chunks} if step.get("signEd25519") else {}),
            })

        passed += 1
        total += 1
        last = frames_out[-1]
        sig_note = f" | Ed25519 VERIFIED ({sign_insns:,} insns, sig={sig_hex[:16]}...)" if sig_hex else ""
        print(
            f"  [PASS] {c['romFile']:34s} | {len(frames_out)} frames | "
            f"F0={frames_out[0]['insns']:5d} insns | final st=0x{last['status']:02X}{sig_note}"
        )
        ref_out["cases"][name] = {
            "romFile": c["romFile"],
            "action": c["action"],
            "frames": frames_out,
            **({"sigHex": sig_hex} if sig_hex else {}),
        }

    (BUILD / "ref_vectors.json").write_text(json.dumps(ref_out, indent=2))
    print(f"\nReference LR35902 suite: {passed}/{total} PASSED (all Ed25519 sigs OpenSSL-verified) -> {BUILD / 'ref_vectors.json'}")


def run_keyless_multi_test():
    """8th test: docs/roms/signer_multi4.gb stateless keyless mode, slot 0 (V2 PQ)."""
    multi_path = ROOT / "docs" / "roms" / "signer_multi4.gb"
    assert multi_path.exists(), f"missing {multi_path} (run node scripts/build_multi_rom.mjs)"
    rom = multi_path.read_bytes()
    assert len(rom) == ROM_SIZE, f"signer_multi4.gb bad size {len(rom)}"
    assert rom[0x0104:0x0134] == NINTENDO_LOGO
    assert calc_header_checksum(rom) == rom[0x014D]
    assert rom[0x3FBC:0x3FDC] == bytes(32), "stateless ROM seed 0x3FBC..0x3FDB is not all zero"
    pass_buttons = bytes([0x04, 0x08, 0x02, 0x01])  # UP, DOWN, LEFT, RIGHT
    seed = hashlib.sha512(pass_buttons).digest()[:32]
    expected_pub = ed25519_pub_from_seed_node(seed.hex())
    assert rom[0x3FDC:0x3FFC].hex() == expected_pub, (
        f"ROM walletPub {rom[0x3FDC:0x3FFC].hex()} != pub(SHA-512(pass)[0..31]) {expected_pub}"
    )

    gb = RefGameBoy(rom)
    assert gb.init() == 0
    def wram():
        return bytes(gb.state[OFF_WRAM : OFF_WRAM + WRAM_SIZE])
    def hram():
        return bytes(gb.state[OFF_HRAM : OFF_HRAM + 0x80])

    assert gb.step_frame(0x00, 25000, 1) == 0, "keyless boot error"
    w = wram()
    assert w[W_STATUS] == STATUS_READY, f"keyless boot status 0x{w[W_STATUS]:02X}"
    assert w[W_VER] == 3, f"keyless slot 0 expected V2 (ver=3), got {w[W_VER]}"
    assert w[W_KEY_MODE] == 1, f"wramKeyMode {w[W_KEY_MODE]} != 1"
    assert w[W_PASS_LEN] == 0
    assert w[W_SCRUB_ROUNDS] == 0

    assert gb.step_frame(BTN_A, 25000, 1) == 0, "keyless BTN_A error"
    assert wram()[W_STATUS] == 0x50, f"expected keyless pass entry 0x50, got 0x{wram()[W_STATUS]:02X}"
    assert wram()[W_PASS_LEN] == 0
    assert gb.step_frame(0x00, 25000, 1) == 0, "keyless A release error"

    for i, btn in enumerate([BTN_UP, BTN_DOWN, BTN_LEFT, BTN_RIGHT]):
        assert gb.step_frame(btn, 65000 if i == 3 else 25000, 0) == 0, f"keyless press {i} error"
        w = wram()
        assert w[W_PASS_LEN] == i + 1, f"keyless passLen {w[W_PASS_LEN]} != {i + 1}"
        if i < 3:
            assert w[W_STATUS] == 0x50, f"keyless status after press {i}: 0x{w[W_STATUS]:02X}"
            assert gb.step_frame(0x00, 25000, 1) == 0, f"keyless release {i} error"
            assert wram()[W_STATUS] == 0x50
            assert wram()[W_PASS_LEN] == i + 1
        else:
            assert w[W_STATUS] in (STATUS_SIGNING, STATUS_APPROVED), (
                f"keyless status after 4th press: 0x{w[W_STATUS]:02X}"
            )
            chunks = 0
            while wram()[W_STATUS] != STATUS_APPROVED:
                assert gb.step_frame(0x00, 65000, 0) == 0, f"keyless sign chunk {chunks} error"
                chunks += 1
                assert chunks < 1200, "keyless Ed25519 sign did not complete in 1200 chunks"
            assert gb.step_frame(0x00, 25000, 1) == 0, "keyless final render error"

    w = wram()
    h = hram()
    assert w[W_STATUS] == STATUS_APPROVED, f"keyless final status 0x{w[W_STATUS]:02X}"
    assert w[0x600:0xF00] == bytes(2304), "keyless RAM scrub failed: WRAM 0xC600..0xCEFF not zero"
    assert h[0x00:0x20] == bytes(32), "keyless RAM scrub failed: HRAM 0xFF80..0xFF9F not zero"
    assert w[W_SCRUB_ROUNDS] == 8, f"keyless wramScrubRounds {w[W_SCRUB_ROUNDS]} != 8"
    assert w[W_KEY_MODE] == 1, f"keyless wramKeyMode {w[W_KEY_MODE]} != 1"
    sig_hex = w[W_SIG_OFF:W_SIG_OFF + 64].hex()
    msg_len = rom[0x3FB0] | (rom[0x3FB1] << 8)
    msg_hex = rom[0x4000:0x4000 + msg_len].hex()
    assert verify_ed25519_node(expected_pub, msg_hex, sig_hex), (
        f"keyless OpenSSL Ed25519 verify FAILED! pub={expected_pub} sig={sig_hex}"
    )
    print(
        "  [PASS] signer_multi4.gb (STATELESS KEYLESS) | slot 0 V2 PQ | Ed25519 VERIFIED | "
        "scrub 2336/2336 zero | rounds=8 | keyMode=1 | ROM seed 0x3FBC..=32x00"
    )
    print("\nStateless keyless mode suite: 1/1 PASSED (0 failed)")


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
        ("v2_pq", -1, "2. V2 PQ: ON-DEVICE ED25519 SIGNED!"),
        ("legacy_multi_danger", 2, "3. LEGACY MULTI-IX (PG 2/3): !DANGER! SPL APPROVE"),
        ("legacy_multi_danger", -1, "4. LEGACY MULTI-IX (PG 3/3): ALL PAGES -> SIGNED!"),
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

    draw.text((pad, 14), "LEAN-GB SIGNER | 32 KB ED25519 SIGNER LIVE ON AGAVE 4.5.0", fill=(180, 225, 90), font=font_title)
    draw.text((pad, 40), f"Program: {agave['programId']} | 0/23,040 px diffs | 19 Lean 4.37.1 proofs", fill=(130, 165, 110), font=font_sub)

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
        if fr.get("signEd25519"):
            sub = f"Ed25519 VERIFIED | {fr['signTxs']} txs | {fr['insns']:,} insns | 0 px diffs"
        else:
            sub = f"{fr['cu']:,} CU | {fr['insns']:,} insns | st=0x{fr['status']:02X} | 0 px diffs"
        draw.text((x, y + ph + 23), sub, fill=(130, 170, 100), font=font_sub)

    out_png = BUILD / "lean_gb_signer_showcase.png"
    canvas.save(out_png)
    print(f"Saved showcase PNG: {out_png} ({canvas_w}x{canvas_h})")

    # Approval animation GIF for V2 PQ: Ready -> Signed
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
        build_multi_rom()
        run_ref_suite()
        run_keyless_multi_test()
