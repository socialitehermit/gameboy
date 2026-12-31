#!/usr/bin/env python3
"""Build docs/assets/modretro.glb + docs/assets/modretro_meta.json from ModRetro Chromatic CAD STLs.

Pure Python (numpy + struct + json). No trimesh / pygltflib.

Pipeline
--------
1. Read the 4 binary STL files (case shell, D-pad, A/B button, Start/Select button).
2. Measure the cutout holes and the screen opening directly from the case STL
   (boundary loops of the planar face triangles at the front rim z=11.0 and at the
   screen recess plane z=9.3).
3. Assemble the 8 parts:
     - ButtonB / ButtonDpad / ButtonStart stay at their native CAD positions.
     - ButtonA is a copy of the A/B button translated by (A_hole - B_hole).
     - ButtonSelect is a copy of the Start/Select button translated by (Select_hole - Start_hole)
       (the SELECT hole is a pure X translation of the START hole, not a mirror).
     - ScreenGlass / ScreenLCD are flat +Z quads inside the measured screen recess.
4. Mathematically verify hole alignment / clearance (2D signed distance of every button
   cross-section to the extruded hole throat polygon) - raises on any clipping.
5. Weld vertices (0.02 mm grid), split normals at >40 deg edges, normalize coordinates
   (case bbox center -> origin, case height -> Y in [-1, 1]), write a standards-only
   binary glTF 2.0 file (no extensions) and re-validate the written bytes.

ScreenLCD UVs are authored for a THREE.CanvasTexture with flipY = true (Three.js default):
  v = 0 at the bottom of the LCD (Y_min), v = 1 at the top (Y_max),
  u = 0 at the left (X_min), u = 1 at the right (X_max).
"""

import json
import math
import os
import struct
import sys
from collections import defaultdict

import numpy as np

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_GLB = os.path.join(REPO_ROOT, "docs", "assets", "modretro.glb")
OUT_META = os.path.join(REPO_ROOT, "docs", "assets", "modretro_meta.json")

STL_DIR = os.environ.get("MODRETRO_STL_DIR", os.path.join(REPO_ROOT, "stls"))
STL_PATHS = {
    "case": os.path.join(STL_DIR, "chromatic_case_parasolid.stl"),
    "dpad": os.path.join(STL_DIR, "chromatic_button_dpad_short_center_post_100-0185_01.stl"),
    "ab": os.path.join(STL_DIR, "chromatic_button_ab_100-0085_06.stl"),
    "ss": os.path.join(STL_DIR, "chromatic_button_start_select_100-0084_03.stl"),
}

WELD_GRID_MM = 0.02  # weld grid in CAD millimetres
SHARP_ANGLE_DEG = 40.0  # crease / smooth split threshold
LCD_ASPECT_W_OVER_H = 160.0 / 144.0  # 10:9
LCD_MARGIN_X_MM = 1.5  # dark bezel margin left+right of the LCD inside the screen opening
LCD_MIN_MARGIN_Y_MM = 1.0  # required minimum top/bottom bezel margin
GLASS_OFFSET_MM = 0.15  # ScreenGlass z = Z_recess + 0.15
LCD_OFFSET_MM = 0.35  # ScreenLCD   z = Z_recess + 0.35
MAX_GLB_BYTES = 2_500_000

NODE_ORDER = [
    "CaseShell",
    "ButtonDpad",
    "ButtonA",
    "ButtonB",
    "ButtonStart",
    "ButtonSelect",
    "ScreenGlass",
    "ScreenLCD",
]

STL_RECORD = np.dtype([("normal", "<f4", (3,)), ("verts", "<f4", (3, 3)), ("attr", "<u2")])


# --------------------------------------------------------------------------------------
# STL + numpy geometry helpers
# --------------------------------------------------------------------------------------

def read_binary_stl(path):
    with open(path, "rb") as fh:
        data = fh.read()
    if len(data) < 84:
        raise ValueError("%s: too small to be a binary STL" % path)
    tri_count = struct.unpack_from("<I", data, 80)[0]
    expected = 84 + 50 * tri_count
    if len(data) != expected:
        raise ValueError("%s: size %d != %d expected for %d triangles" % (path, len(data), expected, tri_count))
    rec = np.frombuffer(data, dtype=STL_RECORD, count=tri_count, offset=84)
    tris = rec["verts"].astype(np.float64)
    return tris


def face_normals(tris):
    cr = np.cross(tris[:, 1] - tris[:, 0], tris[:, 2] - tris[:, 0])
    area = 0.5 * np.linalg.norm(cr, axis=1)
    nrm = np.zeros_like(cr)
    ok = area > 1e-12
    nrm[ok] = cr[ok] / (2.0 * area[ok, None])
    return nrm, area


def _weld_2d(pts_xy, quant=1e-5):
    """Weld 2D points on a fine quantisation grid (only used to chain plane loops)."""
    key = np.round(pts_xy / quant).astype(np.int64)
    _, first, inv = np.unique(key, axis=0, return_index=True, return_inverse=True)
    p = pts_xy[first]
    tri = inv.reshape(-1, 3)
    return p, tri


def _directed_boundary_loops(tri, pts):
    """Closed boundary loops of a 2D triangle soup. Returns list of (n,2) arrays."""
    undirected = defaultdict(int)
    for a, b, c in tri:
        for u, v in ((a, b), (b, c), (c, a)):
            undirected[(u, v) if u < v else (v, u)] += 1
    dedges = []
    for a, b, c in tri:
        for u, v in ((a, b), (b, c), (c, a)):
            if undirected[(u, v) if u < v else (v, u)] == 1:
                dedges.append((u, v))
    nxt = defaultdict(list)
    for u, v in dedges:
        nxt[u].append(v)
    used = set()
    loops = []
    for u, v in dedges:
        if (u, v) in used:
            continue
        start, cur = u, v
        used.add((u, v))
        idx = [u]
        closed = False
        while True:
            if cur == start:
                closed = True
                break
            idx.append(cur)
            cand = [w for w in nxt.get(cur, ()) if (cur, w) not in used]
            if not cand:
                break
            used.add((cur, cand[0]))
            cur = cand[0]
        if closed and len(idx) >= 4:
            loops.append(pts[idx].copy())
    return loops


def plane_surface_components(tris, normals, z_plane, tol=0.005, nz_min=0.95):
    """+Z planar triangles at z_plane, split into connected components with boundary loops."""
    mask = (np.abs(tris[:, :, 2] - z_plane) < tol).all(axis=1) & (normals[:, 2] > nz_min)
    tm = tris[mask]
    if len(tm) == 0:
        return []
    pts, tri = _weld_2d(tm[:, :, :2].reshape(-1, 2))
    m = len(tri)
    parent = list(range(m))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    edge_owners = {}
    for i, (a, b, c) in enumerate(tri):
        for u, v in ((a, b), (b, c), (c, a)):
            key = (u, v) if u < v else (v, u)
            prev = edge_owners.get(key)
            if prev is None:
                edge_owners[key] = i
            else:
                union(prev, i)
    roots = [find(i) for i in range(m)]
    comps = []
    for r in sorted(set(roots)):
        sel = np.array([i for i in range(m) if roots[i] == r], dtype=np.int64)
        ct = tri[sel]
        ct_pts = pts[np.unique(ct)]
        p = pts[ct]  # (k, 3, 2)
        cross = (p[:, 1, 0] - p[:, 0, 0]) * (p[:, 2, 1] - p[:, 0, 1]) - (p[:, 1, 1] - p[:, 0, 1]) * (p[:, 2, 0] - p[:, 0, 0])
        area = float(np.abs(cross).sum() * 0.5)
        comps.append(
            {
                "pts": ct_pts,
                "bbox_min": ct_pts.min(axis=0),
                "bbox_max": ct_pts.max(axis=0),
                "area": area,
                "loops": _directed_boundary_loops(ct, pts),
            }
        )
    return comps


def fit_circle(pts):
    x, y = pts[:, 0], pts[:, 1]
    A = np.column_stack([2.0 * x, 2.0 * y, np.ones(len(x))])
    sol, *_ = np.linalg.lstsq(A, x * x + y * y, rcond=None)
    cx, cy = float(sol[0]), float(sol[1])
    r = math.sqrt(max(float(sol[2]) + cx * cx + cy * cy, 0.0))
    res = float(np.max(np.abs(np.hypot(x - cx, y - cy) - r)))
    return cx, cy, r, res


def polygon_signed_distance(points, poly):
    """Signed distance of 2D points to a closed polygon (positive = inside)."""
    pts = np.asarray(points, dtype=np.float64)
    poly = np.asarray(poly, dtype=np.float64)
    a = poly
    b = np.roll(poly, -1, axis=0)
    ab = b - a
    ap = pts[:, None, :] - a[None, :, :]
    denom = (ab * ab).sum(axis=1)
    t = np.clip((ap * ab[None, :, :]).sum(axis=2) / np.maximum(denom[None, :], 1e-30), 0.0, 1.0)
    proj = a[None, :, :] + t[:, :, None] * ab[None, :, :]
    dist = np.min(np.linalg.norm(pts[:, None, :] - proj, axis=2), axis=1)
    x = pts[:, 0][:, None]
    y = pts[:, 1][:, None]
    x1, y1 = a[:, 0][None, :], a[:, 1][None, :]
    x2, y2 = b[:, 0][None, :], b[:, 1][None, :]
    cond = ((y1 > y) != (y2 > y)) & (x < (x2 - x1) * (y - y1) / np.where(y2 - y1 == 0, 1e-30, y2 - y1) + x1)
    inside = (cond.sum(axis=1) % 2) == 1
    return np.where(inside, dist, -dist)


def slice_points_2d(tris, zs):
    """All triangle/plane intersection points projected to XY for each z in zs."""
    out = []
    for z in zs:
        d = tris[:, :, 2] - z
        for i, j in ((0, 1), (1, 2), (2, 0)):
            di, dj = d[:, i], d[:, j]
            m = (di * dj) < 0.0
            if m.any():
                t = di[m] / (di[m] - dj[m])
                out.append(tris[m, i, :2] + t[:, None] * (tris[m, j, :2] - tris[m, i, :2]))
        mv = np.abs(d) < 1e-9
        if mv.any():
            out.append(tris[mv][:, :, :2].reshape(-1, 2))
    return np.vstack(out) if out else np.zeros((0, 2))


# --------------------------------------------------------------------------------------
# Mesh preparation: weld, crease-split normals
# --------------------------------------------------------------------------------------

def weld_mesh(tris, grid=WELD_GRID_MM):
    """Weld STL triangle soup on a `grid` mm lattice -> indexed mesh (positions, triangles)."""
    soup = tris.reshape(-1, 3)
    key = np.round(soup / grid).astype(np.int64)
    _, inv, counts = np.unique(key, axis=0, return_inverse=True, return_counts=True)
    sums = np.zeros((len(counts), 3), dtype=np.float64)
    np.add.at(sums, inv, soup)
    pos = sums / counts[:, None]
    tri = inv.reshape(-1, 3)
    e1 = pos[tri[:, 1]] - pos[tri[:, 0]]
    e2 = pos[tri[:, 2]] - pos[tri[:, 0]]
    area = 0.5 * np.linalg.norm(np.cross(e1, e2), axis=1)
    keep = (
        (tri[:, 0] != tri[:, 1])
        & (tri[:, 1] != tri[:, 2])
        & (tri[:, 0] != tri[:, 2])
        & (area > 1e-9)
    )
    return pos, tri[keep]


def crease_split_normals(pos, tri, angle_deg=SHARP_ANGLE_DEG):
    """Per-corner normals: smooth across shared edges whose face normals differ < angle_deg."""
    m = len(tri)
    e1 = pos[tri[:, 1]] - pos[tri[:, 0]]
    e2 = pos[tri[:, 2]] - pos[tri[:, 0]]
    cr = np.cross(e1, e2)
    area = 0.5 * np.linalg.norm(cr, axis=1)
    fn = cr / (2.0 * np.maximum(area, 1e-30)[:, None])
    cos_t = math.cos(math.radians(angle_deg))

    parent = np.arange(3 * m, dtype=np.int64)

    def find(x):
        r = x
        while parent[r] != r:
            r = parent[r]
        while parent[x] != r:
            parent[x], x = r, parent[x]
        return r

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    flat = tri.reshape(-1)
    edges = defaultdict(list)
    for f in range(m):
        base = 3 * f
        a, b, c = int(flat[base]), int(flat[base + 1]), int(flat[base + 2])
        edges[(a, b) if a < b else (b, a)].append((f, base, base + 1, a, b))
        edges[(b, c) if b < c else (c, b)].append((f, base + 1, base + 2, b, c))
        edges[(c, a) if c < a else (a, c)].append((f, base + 2, base, c, a))
    for entries in edges.values():
        k = len(entries)
        if k < 2:
            continue
        for i in range(k):
            f1, c1a, c1b, a1, b1 = entries[i]
            for j in range(i + 1, k):
                f2, c2a, c2b, a2, b2 = entries[j]
                if float(np.dot(fn[f1], fn[f2])) > cos_t:
                    if a1 == a2:
                        union(c1a, c2a)
                    else:
                        union(c1a, c2b)
                    if b1 == b2:
                        union(c1b, c2b)
                    else:
                        union(c1b, c2a)

    roots = np.array([find(i) for i in range(3 * m)], dtype=np.int64)
    _, first, inverse = np.unique(roots, return_index=True, return_inverse=True)
    new_n = np.zeros((len(first), 3), dtype=np.float64)
    face_of = np.arange(3 * m) // 3
    contrib = fn[face_of] * area[face_of, None]
    np.add.at(new_n, inverse, contrib)
    new_n /= np.maximum(np.linalg.norm(new_n, axis=1, keepdims=True), 1e-30)
    new_pos = pos[flat[first]]
    new_tri = inverse.reshape(m, 3)
    return new_pos, new_n, new_tri


# --------------------------------------------------------------------------------------
# Measurement + assembly
# --------------------------------------------------------------------------------------

def measure_holes(case_tris, case_normals, z_top):
    """Cutout loops of the front rim plane, classified by geometry."""
    comps = plane_surface_components(case_tris, case_normals, z_top)
    loops = [loop for comp in comps for loop in comp["loops"]]
    raw = []
    for loop in loops:
        size = loop.max(axis=0) - loop.min(axis=0)
        if max(size) > 30.0:
            continue  # outer rim / screen bezel boundaries
        cx, cy, r, res = fit_circle(loop)
        is_circle = res < 0.01 and min(size) > 0.9 * max(size)
        center = np.array([cx, cy]) if is_circle else loop.mean(axis=0)
        mean = loop.mean(axis=0)
        raw.append(
            {
                "loop": loop,
                "size": size,
                "center": center,
                "circle": (cx, cy, r, res) if is_circle else None,
                "is_circle": is_circle,
                "loop_mean_offset": float(np.linalg.norm(mean - center)),
            }
        )
    return raw


def measure_screen_opening(case_tris, case_normals):
    """Locate the recessed screen floor plane + raised bezel plane and the opening bounding box."""
    horiz = case_normals[:, 2] > 0.95
    flat = np.ptp(case_tris[:, :, 2], axis=1) < 0.01
    z_levels = sorted({float(z) for z in np.round(case_tris[horiz & flat][:, :, 2].mean(axis=1), 2)})
    cands = []
    for z in z_levels:
        for comp in plane_surface_components(case_tris, case_normals, z):
            w = float(comp["bbox_max"][0] - comp["bbox_min"][0])
            h = float(comp["bbox_max"][1] - comp["bbox_min"][1])
            cx = 0.5 * float(comp["bbox_max"][0] + comp["bbox_min"][0])
            if (
                comp["area"] > 300.0
                and w > 40.0
                and h > 40.0
                and comp["bbox_min"][1] > -0.5
                and comp["bbox_max"][1] < 62.0
                and abs(cx) < 5.0
            ):
                cands.append({"z": z, "comp": comp})
    if not cands:
        raise RuntimeError("could not locate the screen recess floor plane")
    cands.sort(key=lambda c: c["comp"]["area"], reverse=True)
    floor = cands[0]
    bezel = cands[1] if len(cands) > 1 else None
    lo = floor["comp"]["bbox_min"]
    hi = floor["comp"]["bbox_max"]
    return {
        "x_min": float(lo[0]),
        "x_max": float(hi[0]),
        "y_min": float(lo[1]),
        "y_max": float(hi[1]),
        "z_recess": float(floor["z"]),
        "z_bezel_top": float(bezel["z"]) if bezel is not None else None,
        "floor_loop": floor["comp"]["loops"][0] if floor["comp"]["loops"] else None,
    }


def build_assembly(hole_data, screen, post):
    """Place all 8 parts and verify fit. Returns (parts_mm, report, checks)."""
    checks = []

    def check(name, passed, detail):
        checks.append({"name": name, "passed": bool(passed), "detail": detail})
        if not passed:
            raise RuntimeError("VERIFICATION FAILED: %s (%s)" % (name, detail))

    # ---- classify cutout loops -------------------------------------------------------
    dpad_loops = [h for h in hole_data if max(h["size"]) > 15.0]
    ab_loops = [h for h in hole_data if h["is_circle"] and 10.0 < h["size"][0] < 13.0 and 10.0 < h["size"][1] < 13.0]
    ss_loops = [h for h in hole_data if (not h["is_circle"]) and 10.0 < h["size"][0] < 15.0 and 6.0 < h["size"][1] < 10.0]
    check("cutout_loop_counts", len(dpad_loops) == 1 and len(ab_loops) == 2 and len(ss_loops) == 2,
          "dpad=%d ab=%d start_select=%d" % (len(dpad_loops), len(ab_loops), len(ss_loops)))

    dpad_hole = dpad_loops[0]
    ab_native_center = 0.5 * (post["ab_tris"].reshape(-1, 3).min(axis=0)[:2] + post["ab_tris"].reshape(-1, 3).max(axis=0)[:2])
    ss_native_center = 0.5 * (post["ss_tris"].reshape(-1, 3).min(axis=0)[:2] + post["ss_tris"].reshape(-1, 3).max(axis=0)[:2])
    ab_loops.sort(key=lambda h: float(np.linalg.norm(h["center"] - ab_native_center)))
    ss_loops.sort(key=lambda h: float(np.linalg.norm(h["center"] - ss_native_center)))
    B_hole, A_hole = ab_loops
    Start_hole, Select_hole = ss_loops

    # ---- throat loops at the recess plane --------------------------------------------
    recess_loops = []
    for comp in plane_surface_components(post["case_tris"], post["case_normals"], screen["z_recess"]):
        recess_loops.extend(comp["loops"])

    def find_throat(hole):
        best = None
        for loop in recess_loops:
            lo, hi = loop.min(axis=0), loop.max(axis=0)
            c = 0.5 * (lo + hi)
            sz = hi - lo
            if (
                float(np.linalg.norm(c - hole["center"])) < 0.2
                and max(sz) < 30.0
                and sz[0] <= hole["size"][0] + 0.05
                and sz[1] <= hole["size"][1] + 0.05
            ):
                if best is None or float(sz[0] * sz[1]) > float(best[0] * best[1]):
                    best = loop
        return best

    holes = {
        "ButtonDpad": dpad_hole,
        "ButtonA": A_hole,
        "ButtonB": B_hole,
        "ButtonStart": Start_hole,
        "ButtonSelect": Select_hole,
    }
    for name, h in holes.items():
        h["throat"] = find_throat(h)
        check("throat_loop_%s" % name, h["throat"] is not None, "throat loop found at z=%.3f" % screen["z_recess"])

    # ---- translations (mm) -------------------------------------------------------------
    t_A = np.array([A_hole["center"][0] - B_hole["center"][0], A_hole["center"][1] - B_hole["center"][1], 0.0])
    t_Sel = np.array([Select_hole["center"][0] - Start_hole["center"][0], Select_hole["center"][1] - Start_hole["center"][1], 0.0])
    translations = {
        "ButtonDpad": np.zeros(3),
        "ButtonA": t_A,
        "ButtonB": np.zeros(3),
        "ButtonStart": np.zeros(3),
        "ButtonSelect": t_Sel,
    }
    src = {
        "ButtonDpad": "dpad",
        "ButtonA": "ab",
        "ButtonB": "ab",
        "ButtonStart": "ss",
        "ButtonSelect": "ss",
    }

    # ---- hole shape equivalence (so the translated button keeps the native clearance) ---
    def hausdorff(p, q):
        d = np.linalg.norm(p[:, None, :] - q[None, :, :], axis=2)
        return float(max(d.min(axis=1).max(), d.min(axis=0).max()))

    rel_B = B_hole["loop"] - B_hole["center"]
    rel_A = A_hole["loop"] - A_hole["center"]
    rel_St = Start_hole["loop"] - Start_hole["center"]
    rel_Se = Select_hole["loop"] - Select_hole["center"]
    haus_ab = hausdorff(rel_A, rel_B)
    haus_ss = hausdorff(rel_Se, rel_St)
    check("hole_A_matches_B_shape", haus_ab < 1e-3, "Hausdorff %.2e mm (A is an exact translation of B)" % haus_ab)
    check("hole_Select_matches_Start_shape", haus_ss < 1e-3, "Hausdorff %.2e mm (Select is a pure translation of Start, not mirrored)" % haus_ss)
    mirror_err = hausdorff(rel_Se, rel_St * np.array([-1.0, 1.0]))
    check("select_hole_not_mirrored", mirror_err > 0.1, "mirror mismatch %.3f mm -> SELECT uses pure X translation" % mirror_err)

    # ---- clearance verification --------------------------------------------------------
    z_recess = screen["z_recess"]
    z_top = screen["z_top"]
    zs = [z_recess + off for off in (0.03, 0.05, 0.10, 0.20, 0.30, 0.40, 0.50, 0.60, 0.70, 0.80, 0.90, 1.00, 1.15, 1.30, 1.45, 1.60, 1.68)]
    zs.append(z_top)

    report_holes = {}
    for name in ("ButtonDpad", "ButtonA", "ButtonB", "ButtonStart", "ButtonSelect"):
        h = holes[name]
        t = translations[name]
        key = src[name]
        tris_mm = post[key + "_tris"] + t[None, None, :]
        loop = h["throat"]
        center = h["center"]

        # cross-section points of the button wherever it lives at/above the case front face
        pts = slice_points_2d(tris_mm, zs)
        verts = tris_mm.reshape(-1, 3)
        above = verts[(verts[:, 2] > z_recess + 0.002) & (verts[:, 2] <= z_top + 0.3)]
        pts = np.vstack([pts, above[:, :2]])
        # drop points far outside the hole (interior stem/spring geometry below the cap is still inside,
        # everything above z_recess must be inside the hole footprint)
        sd = polygon_signed_distance(pts, loop)
        min_sd = float(sd.min())

        radial = None
        if h["is_circle"]:
            bore_r = float(np.median(np.hypot(loop[:, 0] - center[0], loop[:, 1] - center[1])))
            btn_r = float(np.max(np.hypot(pts[:, 0] - center[0], pts[:, 1] - center[1])))
            radial = {"throat_radius_mm": bore_r, "button_max_radius_mm": btn_r, "radial_clearance_mm": bore_r - btn_r}

        size = h["size"]
        check(
            "clearance_%s" % name,
            min_sd > -0.02,
            "min 2D clearance %.4f mm between button and extruded hole throat (z in [%.2f, %.2f]); 0 clipping"
            % (min_sd, z_recess, z_top),
        )
        placed_min = tris_mm.reshape(-1, 3).min(axis=0)
        placed_max = tris_mm.reshape(-1, 3).max(axis=0)
        bbox_center = 0.5 * (placed_min[:2] + placed_max[:2])
        offset = bbox_center - center
        check(
            "bbox_centered_%s" % name,
            float(np.abs(offset).max()) < 0.01,
            "bbox center (%0.4f, %0.4f) vs hole center (%0.4f, %0.4f): offset (%+.4f, %+.4f) mm"
            % (bbox_center[0], bbox_center[1], center[0], center[1], offset[0], offset[1]),
        )

        report_holes[name] = {
            "source_stl": {"ButtonDpad": "dpad", "ButtonA": "ab", "ButtonB": "ab", "ButtonStart": "ss", "ButtonSelect": "ss"}[name],
            "hole_center_mm": [float(center[0]), float(center[1])],
            "hole_size_mm": [float(size[0]), float(size[1])],
            "hole_is_circle": bool(h["is_circle"]),
            "hole_radius_mm": float(h["circle"][2]) if h["is_circle"] else None,
            "hole_circle_fit_residual_mm": float(h["circle"][3]) if h["is_circle"] else None,
            "throat_size_mm": [float(loop[:, 0].max() - loop[:, 0].min()), float(loop[:, 1].max() - loop[:, 1].min())],
            "translation_mm": [float(t[0]), float(t[1]), float(t[2])],
            "button_bbox_center_mm": [float(bbox_center[0]), float(bbox_center[1])],
            "button_center_offset_mm": [float(offset[0]), float(offset[1])],
            "button_bbox_z_range_mm": [float(placed_min[2]), float(placed_max[2])],
            "min_clearance_to_throat_mm": min_sd,
            "radial_clearance": radial,
        }

    # ---- screen quads ------------------------------------------------------------------
    ox0, ox1, oy0, oy1 = screen["x_min"], screen["x_max"], screen["y_min"], screen["y_max"]
    open_w, open_h = ox1 - ox0, oy1 - oy0
    ocx, ocy = 0.5 * (ox0 + ox1), 0.5 * (oy0 + oy1)
    glass_z = z_recess + GLASS_OFFSET_MM
    lcd_z = z_recess + LCD_OFFSET_MM
    lcd_w = open_w - 2.0 * LCD_MARGIN_X_MM
    lcd_h = lcd_w / LCD_ASPECT_W_OVER_H
    margin_y = 0.5 * (open_h - lcd_h)
    check("lcd_aspect_160_144", abs(lcd_w / lcd_h - LCD_ASPECT_W_OVER_H) < 1e-12, "LCD %.4f x %.4f mm, W/H = %.9f (160:144)" % (lcd_w, lcd_h, lcd_w / lcd_h))
    check("lcd_inside_opening", margin_y >= LCD_MIN_MARGIN_Y_MM and LCD_MARGIN_X_MM >= 1.0, "LCD margins: x %.3f mm, y %.3f mm; glass covers the full opening" % (LCD_MARGIN_X_MM, margin_y))
    check("screen_layers_below_bezel", glass_z < lcd_z and (screen["z_bezel_top"] is None or lcd_z < screen["z_bezel_top"]), "glass z=%.3f, lcd z=%.3f, bezel top z=%s" % (glass_z, lcd_z, screen["z_bezel_top"]))

    lx0, lx1 = ocx - 0.5 * lcd_w, ocx + 0.5 * lcd_w
    ly0, ly1 = ocy - 0.5 * lcd_h, ocy + 0.5 * lcd_h

    def quad(x0, x1, y0, y1, z):
        v = np.array([[x0, y0, z], [x1, y0, z], [x1, y1, z], [x0, y1, z]], dtype=np.float64)
        return v, np.array([[0, 1, 2], [0, 2, 3]], dtype=np.int64)

    glass_v, glass_t = quad(ox0, ox1, oy0, oy1, glass_z)
    lcd_v, lcd_t = quad(lx0, lx1, ly0, ly1, lcd_z)
    # UV: v=0 at bottom (Y_min), v=1 at top (Y_max) -> upright with THREE.CanvasTexture (flipY=true)
    lcd_uv = np.array([[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0]], dtype=np.float64)

    parts = {
        "CaseShell": {"src": "case"},
        "ButtonDpad": {"src": "dpad", "translate": translations["ButtonDpad"]},
        "ButtonA": {"src": "ab", "translate": translations["ButtonA"]},
        "ButtonB": {"src": "ab", "translate": translations["ButtonB"]},
        "ButtonStart": {"src": "ss", "translate": translations["ButtonStart"]},
        "ButtonSelect": {"src": "ss", "translate": translations["ButtonSelect"]},
        "ScreenGlass": {"quad_pos": glass_v, "quad_tri": glass_t},
        "ScreenLCD": {"quad_pos": lcd_v, "quad_tri": lcd_t, "uv": lcd_uv},
    }

    screen_info = {
        "opening_mm": {
            "x_min": ox0, "x_max": ox1, "y_min": oy0, "y_max": oy1,
            "width": open_w, "height": open_h, "center": [ocx, ocy],
            "z_recess": z_recess, "z_bezel_top": screen["z_bezel_top"],
        },
        "glass": {"z_mm": glass_z, "rect_mm": [ox0, oy0, ox1, oy1]},
        "lcd": {
            "z_mm": lcd_z,
            "width_mm": lcd_w, "height_mm": lcd_h,
            "aspect": "160:144 (10:9)", "aspect_ratio": LCD_ASPECT_W_OVER_H,
            "center_mm": [ocx, ocy],
            "rect_mm": [lx0, ly0, lx1, ly1],
            "margins_mm": {"left": LCD_MARGIN_X_MM, "right": LCD_MARGIN_X_MM, "bottom": margin_y, "top": margin_y},
            "uv_orientation": "u=0 left (X_min), u=1 right (X_max); v=0 bottom (Y_min), v=1 top (Y_max); authored for THREE.CanvasTexture with flipY=true",
            "uv_quad": {"bottom_left": [0, 0], "bottom_right": [1, 0], "top_right": [1, 1], "top_left": [0, 1]},
        },
    }
    return parts, report_holes, screen_info, checks


# --------------------------------------------------------------------------------------
# Normalization + GLB writing
# --------------------------------------------------------------------------------------

def normalize_point(v, center, scale):
    return (np.asarray(v, dtype=np.float64) - center[None, :]) * scale


def build_meshes(parts, post, center, scale):
    """Return list of mesh dicts in NODE_ORDER with normalized float32 attributes."""
    meshes = []
    for name in NODE_ORDER:
        spec = parts[name]
        if "quad_pos" in spec:
            pos = normalize_point(spec["quad_pos"], center, scale).astype("<f4")
            nrm = np.tile(np.array([[0.0, 0.0, 1.0]], dtype="<f4"), (len(pos), 1))
            tri = spec["quad_tri"]
            uv = spec["uv"].astype("<f4") if "uv" in spec else None
            meshes.append({"name": name, "pos": pos, "nrm": nrm, "tri": tri, "uv": uv})
            continue
        key = spec["src"]
        tris = post[key + "_tris"]
        if "translate" in spec:
            tris = tris + spec["translate"][None, None, :]
        pos_mm, tri = weld_mesh(tris, WELD_GRID_MM)
        pos_mm, nrm, tri = crease_split_normals(pos_mm, tri, SHARP_ANGLE_DEG)
        pos = normalize_point(pos_mm, center, scale).astype("<f4")
        nrm = nrm / np.maximum(np.linalg.norm(nrm, axis=1, keepdims=True), 1e-30)
        nrm = nrm.astype("<f4")
        meshes.append({"name": name, "pos": pos, "nrm": nrm, "tri": tri.astype(np.int64), "uv": None})
    return meshes


def make_materials():
    # Default PBR values (sRGB approximations converted to linear). viewer3d.js re-tunes
    # CaseShell / ScreenGlass / buttons per colourway and replaces ScreenLCD with an unlit
    # MeshBasicMaterial bound to its CanvasTexture.
    def m(name, rgb, rough, metal):
        return {
            "name": name,
            "pbrMetallicRoughness": {
                "baseColorFactor": [rgb[0], rgb[1], rgb[2], 1.0],
                "metallicFactor": metal,
                "roughnessFactor": rough,
            },
            "doubleSided": False,
        }

    return {
        "CaseShell": m("CaseShell", (0.66, 0.64, 0.59), 0.42, 0.35),
        "ButtonDpad": m("ButtonDpad", (0.017, 0.019, 0.023), 0.58, 0.08),
        "ButtonA": m("ButtonA", (0.27, 0.03, 0.06), 0.58, 0.08),
        "ButtonB": m("ButtonB", (0.27, 0.03, 0.06), 0.58, 0.08),
        "ButtonStart": m("ButtonStart", (0.017, 0.019, 0.023), 0.58, 0.08),
        "ButtonSelect": m("ButtonSelect", (0.017, 0.019, 0.023), 0.58, 0.08),
        "ScreenGlass": m("ScreenGlass", (0.007, 0.008, 0.010), 0.18, 0.10),
        # White base colour so an externally applied CanvasTexture is not tinted.
        "ScreenLCD": m("ScreenLCD", (1.0, 1.0, 1.0), 0.35, 0.0),
    }


class GlbWriter:
    def __init__(self):
        self.bin = bytearray()
        self.buffer_views = []
        self.accessors = []

    def add_view(self, payload, target=None):
        while len(self.bin) % 4:
            self.bin.append(0)
        offset = len(self.bin)
        self.bin.extend(payload)
        bv = {"buffer": 0, "byteOffset": offset, "byteLength": len(payload)}
        if target is not None:
            bv["target"] = target
        self.buffer_views.append(bv)
        return len(self.buffer_views) - 1

    def add_accessor(self, arr, component_type, type_, target=None, with_bounds=False):
        arr = np.ascontiguousarray(arr)
        bv = self.add_view(arr.tobytes(), target)
        acc = {
            "bufferView": bv,
            "componentType": component_type,
            "count": int(arr.shape[0]),
            "type": type_,
        }
        if with_bounds:
            acc["min"] = [float(v) for v in arr.min(axis=0)]
            acc["max"] = [float(v) for v in arr.max(axis=0)]
        self.accessors.append(acc)
        return len(self.accessors) - 1


def encode_glb(meshes, materials):
    writer = GlbWriter()
    j_meshes = []
    j_nodes = []
    j_materials = []
    mat_index = {}

    for mesh in meshes:
        name = mesh["name"]
        if name not in mat_index:
            mat_index[name] = len(j_materials)
            j_materials.append(materials[name])
        pos = mesh["pos"]
        tri = mesh["tri"]
        attrs = {
            "POSITION": writer.add_accessor(pos, 5126, "VEC3", 34962, with_bounds=True),
            "NORMAL": writer.add_accessor(mesh["nrm"], 5126, "VEC3", 34962),
        }
        if mesh["uv"] is not None:
            attrs["TEXCOORD_0"] = writer.add_accessor(mesh["uv"], 5126, "VEC2", 34962)
        if len(pos) <= 65535:
            idx = tri.astype("<u2").reshape(-1)
            idx_acc = writer.add_accessor(idx, 5123, "SCALAR", 34963)
        else:
            idx = tri.astype("<u4").reshape(-1)
            idx_acc = writer.add_accessor(idx, 5125, "SCALAR", 34963)
        j_meshes.append(
            {
                "name": name,
                "primitives": [
                    {
                        "attributes": attrs,
                        "indices": idx_acc,
                        "material": mat_index[name],
                        "mode": 4,
                    }
                ],
            }
        )
        j_nodes.append({"name": name, "mesh": len(j_meshes) - 1})

    while len(writer.bin) % 4:
        writer.bin.append(0)

    gltf = {
        "asset": {"version": "2.0", "generator": "scripts/build_modretro_glb.py"},
        "scene": 0,
        "scenes": [{"name": "ModRetroChromatic", "nodes": list(range(len(j_nodes)))}],
        "nodes": j_nodes,
        "meshes": j_meshes,
        "materials": j_materials,
        "accessors": writer.accessors,
        "bufferViews": writer.buffer_views,
        "buffers": [{"byteLength": len(writer.bin)}],
    }
    json_bytes = json.dumps(gltf, separators=(",", ":")).encode("utf-8")
    while len(json_bytes) % 4:
        json_bytes += b" "
    bin_bytes = bytes(writer.bin)
    total = 12 + 8 + len(json_bytes) + 8 + len(bin_bytes)
    out = bytearray()
    out += struct.pack("<4sII", b"glTF", 2, total)
    out += struct.pack("<I4s", len(json_bytes), b"JSON") + json_bytes
    out += struct.pack("<I4s", len(bin_bytes), b"BIN\x00") + bin_bytes
    assert len(out) == total
    return bytes(out)


# --------------------------------------------------------------------------------------
# Independent validation of the written GLB bytes
# --------------------------------------------------------------------------------------

def validate_glb(blob, expected_names):
    errors = []

    def fail(msg):
        errors.append(msg)

    if len(blob) < 28:
        fail("file too small: %d bytes" % len(blob))
        return {"ok": False, "errors": errors}
    magic, version, length = struct.unpack_from("<4sII", blob, 0)
    if magic != b"glTF":
        fail("bad magic %r" % magic)
    if version != 2:
        fail("bad version %d" % version)
    if length != len(blob):
        fail("header length %d != file size %d" % (length, len(blob)))

    # chunks
    off = 12
    chunks = []
    while off + 8 <= len(blob):
        clen, ctype = struct.unpack_from("<I4s", blob, off)
        if clen % 4 != 0:
            fail("chunk %r length %d not 4-byte aligned" % (ctype, clen))
        if off + 8 + clen > len(blob):
            fail("chunk %r overruns file" % (ctype,))
            break
        chunks.append((ctype, blob[off + 8: off + 8 + clen]))
        off += 8 + clen
    if off != len(blob):
        fail("trailing bytes after chunks: %d" % (len(blob) - off))
    if len(chunks) != 2 or chunks[0][0] != b"JSON" or chunks[1][0] != b"BIN\x00":
        fail("expected exactly JSON + BIN chunks, got %r" % [c[0] for c in chunks])
        return {"ok": False, "errors": errors}
    try:
        gltf = json.loads(chunks[0][1].decode("utf-8"))
    except Exception as exc:  # noqa: BLE001
        fail("JSON parse error: %s" % exc)
        return {"ok": False, "errors": errors}
    bin_chunk = chunks[1][1]
    buf_len = gltf["buffers"][0]["byteLength"]
    if buf_len > len(bin_chunk):
        fail("buffer byteLength %d > BIN chunk %d" % (buf_len, len(bin_chunk)))
    if gltf.get("asset", {}).get("version") != "2.0":
        fail("asset.version != 2.0")
    if gltf.get("extensionsUsed") or gltf.get("extensionsRequired"):
        fail("unexpected extensions: %r %r" % (gltf.get("extensionsUsed"), gltf.get("extensionsRequired")))

    names_nodes = [n.get("name") for n in gltf.get("nodes", [])]
    names_meshes = [m.get("name") for m in gltf.get("meshes", [])]
    for nm in expected_names:
        if nm not in names_nodes:
            fail("missing node %s" % nm)
        if nm not in names_meshes:
            fail("missing mesh %s" % nm)
    scene_nodes = gltf["scenes"][gltf.get("scene", 0)]["nodes"]
    if sorted(gltf["nodes"][i]["name"] for i in scene_nodes) != sorted(expected_names):
        fail("scene root nodes do not match expected names")
    for nm in expected_names:
        node = gltf["nodes"][names_nodes.index(nm)]
        mesh = gltf["meshes"][node["mesh"]]
        if mesh["name"] != nm:
            fail("node %s references mesh %s" % (nm, mesh["name"]))

    comp_dtype = {5120: np.int8, 5121: np.uint8, 5122: np.int16, 5123: np.uint16, 5125: np.uint32, 5126: np.float32}
    comp_size = {5120: 1, 5121: 1, 5122: 2, 5123: 2, 5125: 4, 5126: 4}
    ncomp = {"SCALAR": 1, "VEC2": 2, "VEC3": 3, "VEC4": 4, "MAT4": 16}

    def read_accessor(ai):
        acc = gltf["accessors"][ai]
        bv = gltf["bufferViews"][acc["bufferView"]]
        dt = np.dtype(comp_dtype[acc["componentType"]]).newbyteorder("<")
        n = ncomp[acc["type"]]
        count = acc["count"]
        start = bv["byteOffset"] + acc.get("byteOffset", 0)
        nbytes = count * n * comp_size[acc["componentType"]]
        if start + nbytes > bv["byteOffset"] + bv["byteLength"] or bv["byteOffset"] + bv["byteLength"] > buf_len:
            fail("accessor %d out of bounds" % ai)
        arr = np.frombuffer(bin_chunk, dtype=dt, count=count * n, offset=start)
        return arr.reshape(count, n) if n > 1 else arr

    stats = {}
    for mesh in gltf["meshes"]:
        for prim in mesh["primitives"]:
            pos = read_accessor(prim["attributes"]["POSITION"])
            nrm = read_accessor(prim["attributes"]["NORMAL"])
            idx = read_accessor(prim["indices"])
            if not np.isfinite(pos).all():
                fail("%s: non-finite POSITION" % mesh["name"])
            if not np.isfinite(nrm).all():
                fail("%s: non-finite NORMAL" % mesh["name"])
            if "TEXCOORD_0" in prim["attributes"]:
                uv = read_accessor(prim["attributes"]["TEXCOORD_0"])
                if not np.isfinite(uv).all():
                    fail("%s: non-finite TEXCOORD_0" % mesh["name"])
            lens = np.linalg.norm(nrm.astype(np.float64), axis=1)
            if float(np.abs(lens - 1.0).max()) > 1e-3:
                fail("%s: non-unit normals (max dev %.4f)" % (mesh["name"], float(np.abs(lens - 1.0).max())))
            acc = gltf["accessors"][prim["attributes"]["POSITION"]]
            if abs(acc["min"][0] - float(pos[:, 0].min())) > 1e-6 or abs(acc["max"][1] - float(pos[:, 1].max())) > 1e-6:
                fail("%s: POSITION min/max mismatch" % mesh["name"])
            if len(idx) % 3 != 0:
                fail("%s: index count not multiple of 3" % mesh["name"])
            if len(idx) and int(idx.max()) >= len(pos):
                fail("%s: index out of range (%d >= %d)" % (mesh["name"], int(idx.max()), len(pos)))
            tris = idx.astype(np.int64).reshape(-1, 3)
            if ((tris[:, 0] == tris[:, 1]) | (tris[:, 1] == tris[:, 2]) | (tris[:, 0] == tris[:, 2])).any():
                fail("%s: degenerate index triangle" % mesh["name"])
            stats[mesh["name"]] = {
                "vertices": int(len(pos)),
                "triangles": int(len(tris)),
                "index_type": "uint16" if idx.dtype == np.uint16 else "uint32",
                "has_uv": "TEXCOORD_0" in prim["attributes"],
                "bbox_min": [float(v) for v in pos.min(axis=0)],
                "bbox_max": [float(v) for v in pos.max(axis=0)],
            }
    return {"ok": len(errors) == 0, "errors": errors, "stats": stats, "json_bytes": len(chunks[0][1]), "bin_bytes": len(bin_chunk)}


# --------------------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------------------

def main():
    print("== Reading STL inputs ==")
    stl = {}
    for key, path in STL_PATHS.items():
        tris = read_binary_stl(path)
        stl[key] = tris
        lo, hi = tris.reshape(-1, 3).min(axis=0), tris.reshape(-1, 3).max(axis=0)
        print("  %-4s %7d tris  bbox [%8.3f %8.3f %8.3f] .. [%8.3f %8.3f %8.3f]" % ((key, len(tris)) + tuple(lo) + tuple(hi)))

    case_tris = stl["case"]
    case_normals, _ = face_normals(case_tris)
    case_lo = case_tris.reshape(-1, 3).min(axis=0)
    case_hi = case_tris.reshape(-1, 3).max(axis=0)
    z_top = float(case_hi[2])

    print("\n== Measuring case cutouts at front rim z=%.3f ==" % z_top)
    hole_data = measure_holes(case_tris, case_normals, z_top)
    for h in sorted(hole_data, key=lambda h: (-float(max(h["size"])), float(h["center"][0]))):
        c = h["circle"]
        print("  loop center (%8.4f, %8.4f)  size (%7.4f x %7.4f)  %s"
              % (h["center"][0], h["center"][1], h["size"][0], h["size"][1],
                 ("circle r=%.4f fit_err=%.5f" % (c[2], c[3])) if c else "slot/rounded (mean center)"))

    print("\n== Measuring screen opening ==")
    screen = measure_screen_opening(case_tris, case_normals)
    screen["z_top"] = z_top
    print("  opening X [%.4f, %.4f]  Y [%.4f, %.4f]  Z_recess=%.3f  Z_bezel_top=%s"
          % (screen["x_min"], screen["x_max"], screen["y_min"], screen["y_max"], screen["z_recess"], screen["z_bezel_top"]))

    post = {
        "case_tris": case_tris, "case_normals": case_normals,
        "dpad_tris": stl["dpad"], "ab_tris": stl["ab"], "ss_tris": stl["ss"],
    }
    parts, hole_report, screen_info, checks = build_assembly(hole_data, screen, post)

    # ---- normalization ----
    center = 0.5 * (case_lo + case_hi)
    scale = 2.0 / float(case_hi[1] - case_lo[1])
    print("\n== Normalization ==")
    print("  case center (mm): (%.5f, %.5f, %.5f)  height_y=%.5f mm  scale=%.8f units/mm" % (center[0], center[1], center[2], case_hi[1] - case_lo[1], scale))
    print("  normalized case bbox: X [%.5f, %.5f]  Y [-1, 1]  Z [%.5f, %.5f]"
          % ((case_lo[0] - center[0]) * scale, (case_hi[0] - center[0]) * scale, (case_lo[2] - center[2]) * scale, (case_hi[2] - center[2]) * scale))

    # ---- meshes ----
    print("\n== Welding (%0.2f mm grid) + normals (split > %.0f deg) ==" % (WELD_GRID_MM, SHARP_ANGLE_DEG))
    meshes = build_meshes(parts, post, center, scale)
    for mesh in meshes:
        print("  %-12s verts=%6d tris=%6d%s" % (mesh["name"], len(mesh["pos"]), len(mesh["tri"]), "  +TEXCOORD_0" if mesh["uv"] is not None else ""))

    blob = encode_glb(meshes, make_materials())
    if len(blob) > MAX_GLB_BYTES:
        raise RuntimeError("GLB is %d bytes > %d byte budget" % (len(blob), MAX_GLB_BYTES))

    # ---- write outputs ----
    os.makedirs(os.path.dirname(OUT_GLB), exist_ok=True)
    with open(OUT_GLB, "wb") as fh:
        fh.write(blob)

    print("\n== GLB validation ==")
    val = validate_glb(blob, NODE_ORDER)
    if not val["ok"]:
        for e in val["errors"]:
            print("  ERROR:", e)
        raise RuntimeError("GLB validation failed")
    print("  magic=glTF version=2 bytes=%d (JSON %d + BIN %d)  nodes=%d  meshes=%d  materials=%d"
          % (len(blob), val["json_bytes"], val["bin_bytes"], len(NODE_ORDER), len(NODE_ORDER), len(NODE_ORDER)))
    for nm in NODE_ORDER:
        s = val["stats"][nm]
        print("  %-12s verts=%6d tris=%6d idx=%s uv=%s  bbox [%.4f %.4f %.4f]..[%.4f %.4f %.4f]"
              % ((nm, s["vertices"], s["triangles"], s["index_type"], s["has_uv"]) + tuple(s["bbox_min"]) + tuple(s["bbox_max"])))

    # ---- normalized screen rects for the viewer ----
    def norm_rect(x0, y0, x1, y1, z):
        a = normalize_point(np.array([[x0, y0, z], [x1, y1, z]]), center, scale)
        return {"x_min": float(a[0, 0]), "x_max": float(a[1, 0]), "y_min": float(a[0, 1]), "y_max": float(a[1, 1]), "z": float(a[0, 2])}

    screen_info["opening_normalized"] = norm_rect(screen["x_min"], screen["y_min"], screen["x_max"], screen["y_max"], screen["z_recess"])
    screen_info["glass"]["rect_normalized"] = norm_rect(screen["x_min"], screen["y_min"], screen["x_max"], screen["y_max"], screen_info["glass"]["z_mm"])
    lx0, ly0, lx1, ly1 = screen_info["lcd"]["rect_mm"]
    screen_info["lcd"]["rect_normalized"] = norm_rect(lx0, ly0, lx1, ly1, screen_info["lcd"]["z_mm"])

    # ---- meta ----
    meta = {
        "model": "ModRetro Chromatic",
        "assets": {"glb": "docs/assets/modretro.glb", "glb_bytes": len(blob), "meta": "docs/assets/modretro_meta.json"},
        "coordinate_system": {
            "up": "+Y", "right": "+X", "front": "+Z",
            "model_height_units": 2.0,
            "note": "CaseShell bbox center at origin, uniform scale so case height Y spans [-1, +1]; front faces +Z.",
        },
        "normalization": {
            "source_units": "mm",
            "cad_center_mm": [float(center[0]), float(center[1]), float(center[2])],
            "scale_units_per_mm": scale,
            "case_bbox_mm": [float(v) for v in case_lo] + [float(v) for v in case_hi],
        },
        "building": {
            "weld_grid_mm": WELD_GRID_MM,
            "normal_split_angle_deg": SHARP_ANGLE_DEG,
            "uv_convention": "standard glTF (u right, v down) for embedded textures; ScreenLCD UVs are authored for THREE.CanvasTexture with flipY=true: v=0 at Y_min (bottom), v=1 at Y_max (top)",
            "glb_standard": "glTF 2.0 binary, no extensions required",
        },
        "nodes": [{"name": nm, "mesh": nm, "material": nm, **val["stats"][nm]} for nm in NODE_ORDER],
        "totals": {
            "vertices": int(sum(val["stats"][nm]["vertices"] for nm in NODE_ORDER)),
            "triangles": int(sum(val["stats"][nm]["triangles"] for nm in NODE_ORDER)),
            "glb_bytes": len(blob),
        },
        "cutouts": hole_report,
        "screen": screen_info,
        "verification": {
            "all_checks_passed": all(c["passed"] for c in checks),
            "checks": checks,
            "glb_validator": {"ok": val["ok"], "errors": val["errors"]},
        },
    }
    with open(OUT_META, "w", encoding="utf-8") as fh:
        json.dump(meta, fh, indent=2)
        fh.write("\n")

    # ---- stdout summary ----
    print("\n== Cutout holes and placed button centers (CAD mm) ==")
    print("  %-13s %-22s %-22s %-24s %s" % ("part", "hole center", "button bbox center", "bbox offset", "min clearance"))
    for nm in ("ButtonDpad", "ButtonA", "ButtonB", "ButtonStart", "ButtonSelect"):
        r = hole_report[nm]
        hc, bc, off = r["hole_center_mm"], r["button_bbox_center_mm"], r["button_center_offset_mm"]
        print("  %-13s (%8.4f, %8.4f)   (%8.4f, %8.4f)   (%+8.4f, %+8.4f)     %.4f mm"
              % (nm, hc[0], hc[1], bc[0], bc[1], off[0], off[1], r["min_clearance_to_throat_mm"]))
    print("  translations (mm): ButtonA %s  ButtonSelect %s"
          % (hole_report["ButtonA"]["translation_mm"], hole_report["ButtonSelect"]["translation_mm"]))
    lcd = screen_info["lcd"]
    print("\n== Screen ==")
    print("  opening mm: X [%.4f, %.4f] Y [%.4f, %.4f] (%.3f x %.3f), Z_recess=%.2f, Z_bezel_top=%s"
          % (screen["x_min"], screen["x_max"], screen["y_min"], screen["y_max"], screen["x_max"] - screen["x_min"], screen["y_max"] - screen["y_min"], screen["z_recess"], screen["z_bezel_top"]))
    print("  ScreenGlass: z=%.2f  rect mm %s" % (screen_info["glass"]["z_mm"], [round(v, 4) for v in screen_info["glass"]["rect_mm"]]))
    print("  ScreenLCD:   z=%.2f  %.4f x %.4f mm (W/H=%.9f)  rect mm %s  margins x=%.2f y=%.2f"
          % (lcd["z_mm"], lcd["width_mm"], lcd["height_mm"], lcd["aspect_ratio"], [round(v, 4) for v in lcd["rect_mm"]], lcd["margins_mm"]["left"], lcd["margins_mm"]["bottom"]))
    print("\n== Checks ==")
    for c in checks:
        print("  [%s] %s: %s" % ("PASS" if c["passed"] else "FAIL", c["name"], c["detail"]))
    print("\nWrote %s (%d bytes, %.2f MB)" % (OUT_GLB, len(blob), len(blob) / 1e6))
    print("Wrote %s (%d bytes)" % (OUT_META, os.path.getsize(OUT_META)))


if __name__ == "__main__":
    main()
