import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';
import { preloadCartridgeModel, createCartridgeObject, CARTRIDGE_IDS } from './cartridge_art.js?v=10';

// Single official ModRetro Chromatic "Cloud" colorway (satin white magnesium + lavender-violet A/B + charcoal controls)
const SHELL_WHITE = '#F5F6F9';
const HARDWARE_BLACK = '#16181E';
const BTN_VIOLET = '#8662C0';
const BTN_CHARCOAL = '#34373D';
const FONT_SANS = '"Inter", "Helvetica Neue", Arial, sans-serif';
const VALID_CART_IDS = new Set(CARTRIDGE_IDS);

const NODE = {
  shell: 'CaseShell',
  dpad: 'ButtonDpad',
  a: 'ButtonA',
  b: 'ButtonB',
  start: 'ButtonStart',
  select: 'ButtonSelect',
  glass: 'ScreenGlass',
  lcd: 'ScreenLCD',
};

const REQUIRED_NODES = Object.values(NODE);
const CLICKABLE_ROOTS = [NODE.dpad, NODE.a, NODE.b, NODE.start, NODE.select];
const NODE_TO_BUTTON = {
  [NODE.a]: 'a',
  [NODE.b]: 'b',
  [NODE.start]: 'start',
  [NODE.select]: 'select',
};
const BUTTON_NAMES = new Set(['up', 'down', 'left', 'right', 'a', 'b', 'start', 'select']);

const HERO_CAMERA = new THREE.Vector3(0.0, 0.03, 3.36);
const HERO_TARGET = new THREE.Vector3(0, -0.05, 0);
const CAMERA_FOV = 39;
const MIN_DISTANCE = 1.95;
const MAX_DISTANCE = 4.6;
const MIN_POLAR = 0.25;
const MAX_POLAR = Math.PI - 0.35;
const BUTTON_TRAVEL = 0.022;
const DPAD_TILT = 0.17;
const DPAD_TRAVEL = 0.008;
// Natural cursor follow with smooth tanh response; stiffens upright when in active use.
const MAX_CURSOR_YAW = 0.30;
const MAX_CURSOR_PITCH = 0.21;
const CURSOR_STIFFNESS = 0.95;
const IDLE_DAMPING = 0.09;
const STIFF_DAMPING = 0.22;
const DEFAULT_INPUT_HOLD_MS = 1800;

const AXIS_X = new THREE.Vector3(1, 0, 0);
const AXIS_Y = new THREE.Vector3(0, 1, 0);
const AXIS_Z = new THREE.Vector3(0, 0, 1);
const AXIS_NEG_Z = new THREE.Vector3(0, 0, -1);

const PRESS_TINT = 0.78;
const DPAD_PRESS_TINT = 0.84;

// Cartridge seating & insertion timeline.
// Normalized cartridge.glb group spans [0.78594, 1.0, 0.09779]; non-uniform scale matches
// real ModRetro Chromatic rear bay proportions [X: -0.4205..+0.4205, Y: 0.042..1.000, Z: -0.102..+0.033]
// inside the dark-lined [X: -0.431..+0.431, Y: 0.475..1.000, Z: -0.118..+0.040] bay.
const CART_SCALE_X = 1.070;
const CART_SCALE_Y = 0.958;
const CART_SCALE_Z = 1.380;
const SLOT_Z = -0.0345;
const DESCENT_START_Y = 2.75;
const MOUTH_Y = 1.48;
const SEATED_Y = 0.521;
const CARD_ART_FILL = 0.725;
// Subtle headroom for the nearly-flush cartridge lip (Y = 1.012) & top power switch (Y = 1.018).
const STAGE_HEADROOM_PX = 16;
const FLY_GROWTH = 1.6;
const INSERT_FLY_END = 0.70;
const INSERT_WHIP_END = 0.72;
const INSERT_SEAT_START = 1.50;
const INSERT_SEAT_END = 1.78;
const INSERT_TOTAL = 2.10;
const FLY_START_DIST = 3.4;
const CARD_VIEW_OFFSET = new THREE.Quaternion().setFromEuler(new THREE.Euler(0.10, 0.30, 0));

function clamp01(v) {
  return v < 0 ? 0 : (v > 1 ? 1 : v);
}

function easeOutCubic(t) {
  const u = 1 - t;
  return 1 - u * u * u;
}

function easeOutBack(t, s = 1.70158) {
  const c3 = s + 1;
  const u = t - 1;
  return 1 + c3 * u * u * u + s * u * u;
}

function modelUrl() {
  return new URL('./assets/modretro.glb?v=4', import.meta.url).href;
}

function registerBaseColors(map, materials, color) {
  for (const mat of materials) map.set(mat, new THREE.Color(color));
}

function standardParams(color, roughness, metalness, envMapIntensity) {
  return { color, roughness, metalness, envMapIntensity };
}

function tuneNodeMaterials(node, params) {
  const result = [];
  node.traverse((obj) => {
    if (!obj.isMesh || !obj.material) return;
    const wasArray = Array.isArray(obj.material);
    const source = wasArray ? obj.material : [obj.material];
    const tuned = source.map((mat) => {
      if (mat && mat.isMeshStandardMaterial) {
        mat.color.set(params.color);
        mat.roughness = params.roughness;
        mat.metalness = params.metalness;
        if (params.envMapIntensity !== undefined) mat.envMapIntensity = params.envMapIntensity;
        mat.needsUpdate = true;
        return mat;
      }
      return new THREE.MeshStandardMaterial({
        color: params.color,
        roughness: params.roughness,
        metalness: params.metalness,
        envMapIntensity: params.envMapIntensity ?? 1,
      });
    });
    obj.material = wasArray ? tuned : tuned[0];
    result.push(...tuned);
  });
  return result;
}

function localBoundingBox(node) {
  node.updateWorldMatrix(true, true);
  const inverseWorld = new THREE.Matrix4().copy(node.matrixWorld).invert();
  const relative = new THREE.Matrix4();
  const box = new THREE.Box3();
  node.traverse((child) => {
    if (!child.isMesh || !child.geometry) return;
    if (!child.geometry.boundingBox) child.geometry.computeBoundingBox();
    const local = child.geometry.boundingBox;
    if (!local) return;
    relative.multiplyMatrices(inverseWorld, child.matrixWorld);
    box.union(local.clone().applyMatrix4(relative));
  });
  return box;
}

function localBoundingBoxCenter(node) {
  const box = localBoundingBox(node);
  return box.isEmpty() ? new THREE.Vector3() : box.getCenter(new THREE.Vector3());
}

/** Build a smooth rounded-corner ModRetro sapphire glass lens with MODRETRO wordmark & glass sheen. */
function buildSapphireLensMesh() {
  // Fills the full outer recessed sapphire-lens ledge cleanly above the internal CAD screen tabs
  const x0 = -0.456;
  const x1 = 0.456;
  const y0 = 0.006;
  const y1 = 0.892;
  const rTL = 0.030;
  const rTR = 0.030;
  const rBL = 0.030;
  const rBR = 0.108; // signature ModRetro bottom-right curve matching the faceplate swoop

  const shape = new THREE.Shape();
  shape.moveTo(x0 + rBL, y0);
  shape.lineTo(x1 - rBR, y0);
  shape.quadraticCurveTo(x1, y0, x1, y0 + rBR);
  shape.lineTo(x1, y1 - rTR);
  shape.quadraticCurveTo(x1, y1, x1 - rTR, y1);
  shape.lineTo(x0 + rTL, y1);
  shape.quadraticCurveTo(x0, y1, x0, y1 - rTL);
  shape.lineTo(x0, y0 + rBL);
  shape.quadraticCurveTo(x0, y0, x0 + rBL, y0);

  const geo = new THREE.ShapeGeometry(shape, 28);
  const pos = geo.attributes.position;
  const uvs = new Float32Array(pos.count * 2);
  for (let i = 0; i < pos.count; i++) {
    uvs[i * 2] = (pos.getX(i) - x0) / (x1 - x0);
    uvs[i * 2 + 1] = (pos.getY(i) - y0) / (y1 - y0);
  }
  geo.setAttribute('uv', new THREE.BufferAttribute(uvs, 2));

  const c = document.createElement('canvas');
  c.width = 1024;
  c.height = 1024;
  const g = c.getContext('2d');

  // Deep jet-black sapphire glass base
  g.fillStyle = '#0F1015';
  g.fillRect(0, 0, 1024, 1024);

  // Subtle diagonal sapphire crystal reflection sheen matching ModRetro product shots
  const sheen = g.createLinearGradient(140, 0, 920, 880);
  sheen.addColorStop(0.0, 'rgba(255,255,255,0.025)');
  sheen.addColorStop(0.46, 'rgba(255,255,255,0.065)');
  sheen.addColorStop(0.47, 'rgba(255,255,255,0.0)');
  sheen.addColorStop(1.0, 'rgba(255,255,255,0.01)');
  g.fillStyle = sheen;
  g.fillRect(0, 0, 1024, 1024);

  // Crisp "MODRETRO" wordmark centered in the upper sapphire glass border
  g.save();
  g.fillStyle = 'rgba(238, 240, 248, 0.9)';
  g.font = `700 28px ${FONT_SANS}`;
  g.textAlign = 'center';
  g.textBaseline = 'middle';
  const word = 'MODRETRO';
  const spacing = 5.0;
  let totalW = 0;
  for (const ch of word) totalW += g.measureText(ch).width + spacing;
  totalW -= spacing;
  let cx = 512 - totalW / 2;
  for (const ch of word) {
    const w = g.measureText(ch).width;
    g.fillText(ch, cx + w / 2, 56);
    cx += w + spacing;
  }
  g.restore();

  const tex = new THREE.CanvasTexture(c);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = 8;
  tex.needsUpdate = true;

  const mat = new THREE.MeshStandardMaterial({
    map: tex,
    roughness: 0.14,
    metalness: 0.08,
    envMapIntensity: 1.15,
  });

  const mesh = new THREE.Mesh(geo, mat);
  mesh.name = 'ModRetroSapphireLens';
  mesh.position.z = 0.2130;
  return mesh;
}

/** Build the authentic white+lavender ModRetro Chromatic faceplate graphics decal. */
function buildFaceplateDecalMesh() {
  // Exact flat front face of CaseShell from modretro_meta.json:
  // X in [-0.57895, +0.57895] (w=1.1579), Y in [-1.0, +1.0] (h=2.0), front Z = 0.21565
  const W = 1.1579;
  const H = 2.0;
  const pxW = 1158;
  const pxH = 2000;

  const c = document.createElement('canvas');
  c.width = pxW;
  c.height = pxH;
  const g = c.getContext('2d');
  g.clearRect(0, 0, pxW, pxH);

  // Helper: convert normalized model (x, y) to canvas pixels
  const mx = (x) => (x + W / 2) * (pxW / W);
  const my = (y) => (H / 2 - y) * (pxH / H);

  // Clip strictly inside the flat front face (inset inside the curved outer shell bevels)
  g.save();
  const pad = 34;
  const rCorner = 52;
  const rBottomRight = 115;
  g.beginPath();
  g.moveTo(pad + rCorner, pad);
  g.lineTo(pxW - pad - rCorner, pad);
  g.quadraticCurveTo(pxW - pad, pad, pxW - pad, pad + rCorner);
  g.lineTo(pxW - pad, pxH - pad - rBottomRight);
  g.quadraticCurveTo(pxW - pad, pxH - pad, pxW - pad - rBottomRight, pxH - pad);
  g.lineTo(pad + rCorner, pxH - pad);
  g.quadraticCurveTo(pad, pxH - pad, pad, pxH - pad - rCorner);
  g.lineTo(pad, pad + rCorner);
  g.quadraticCurveTo(pad, pad, pad + rCorner, pad);
  g.closePath();
  g.clip();

  // 1. "CHROMATIC" wordmark + 11 lavender stepped squares + right swoop (aligned to outer sapphire lens width)
  const barY = my(-0.062);
  const leftX = mx(-0.452);
  g.fillStyle = '#A9A3BE';
  g.font = `700 35px ${FONT_SANS}`;
  g.textAlign = 'left';
  g.textBaseline = 'middle';
  const title = 'CHROMATIC';
  let tx = leftX;
  for (const ch of title) {
    g.fillText(ch, tx, barY);
    tx += g.measureText(ch).width + 2.8;
  }
  g.font = `600 13px ${FONT_SANS}`;
  g.fillText('®', tx + 2, barY - 10);

  g.fillStyle = '#9270CC';
  const sqStart = tx + 26;
  const sqEnd = mx(0.386);
  const count = 11;
  const step = (sqEnd - sqStart) / count;
  const sqH = 26;
  const sqY = barY - sqH / 2;
  for (let i = 0; i < count; i++) {
    const x = sqStart + i * step;
    const w = Math.max(10, step * (i === 0 ? 0.38 : 0.62));
    g.fillRect(x, sqY, w, sqH);
  }
  const wedgeX0 = sqEnd + 6;
  const wedgeX1 = mx(0.454);
  g.beginPath();
  g.moveTo(wedgeX0, sqY + sqH);
  g.lineTo(wedgeX1, sqY + sqH);
  g.lineTo(wedgeX1, sqY - 56);
  g.quadraticCurveTo(wedgeX1 - 28, sqY - 6, wedgeX0, sqY);
  g.closePath();
  g.fill();

  // 2. Subtle lavender "B" and "A" legends below ButtonB (0.198, -0.394) and ButtonA (0.403, -0.298)
  g.fillStyle = '#9E88C4';
  g.font = `700 24px ${FONT_SANS}`;
  g.textAlign = 'center';
  g.textBaseline = 'middle';
  g.save();
  g.translate(mx(0.242), my(-0.514));
  g.rotate(-0.42);
  g.fillText('B', 0, 0);
  g.restore();

  g.save();
  g.translate(mx(0.448), my(-0.419));
  g.rotate(-0.42);
  g.fillText('A', 0, 0);
  g.restore();

  // 3. Subtle tilted "SELECT" and "START" legends under the pill buttons
  g.fillStyle = '#A49FB8';
  g.font = `700 18px ${FONT_SANS}`;
  g.save();
  g.translate(mx(-0.095), my(-0.772));
  g.rotate(-0.44);
  g.fillText('SELECT', 0, 0);
  g.restore();

  g.save();
  g.translate(mx(0.130), my(-0.772));
  g.rotate(-0.44);
  g.fillText('START', 0, 0);
  g.restore();

  // 4. Bottom-left signature two diagonal lavender/lilac racing stripes
  g.fillStyle = '#9270CC';
  g.beginPath();
  g.moveTo(mx(-0.56), my(-0.67));
  g.lineTo(mx(-0.56), my(-0.755));
  g.lineTo(mx(-0.34), my(-0.975));
  g.lineTo(mx(-0.255), my(-0.975));
  g.closePath();
  g.fill();

  g.fillStyle = '#C4B5E3';
  g.beginPath();
  g.moveTo(mx(-0.56), my(-0.825));
  g.lineTo(mx(-0.56), my(-0.975));
  g.lineTo(mx(-0.41), my(-0.975));
  g.closePath();
  g.fill();

  g.restore();

  const tex = new THREE.CanvasTexture(c);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = 8;
  tex.needsUpdate = true;

  const geo = new THREE.PlaneGeometry(W, H);
  const mat = new THREE.MeshStandardMaterial({
    map: tex,
    transparent: true,
    depthWrite: false,
    roughness: 0.42,
    metalness: 0.04,
    polygonOffset: true,
    polygonOffsetFactor: -1,
  });

  const mesh = new THREE.Mesh(geo, mat);
  mesh.name = 'ModRetroFaceplateDecal';
  mesh.position.set(0, 0, 0.2165);
  return mesh;
}

function rr(g, x, y, w, h, r) {
  g.beginPath();
  g.moveTo(x + r, y);
  g.arcTo(x + w, y, x + w, y + h, r);
  g.arcTo(x + w, y + h, x, y + h, r);
  g.arcTo(x, y + h, x, y, r);
  g.arcTo(x, y, x + w, y, r);
  g.closePath();
}

/** Build the back-shell detail decal: battery cover seam, screw wells, cartridge bay shadow, ports. */
function buildBackDecalMesh() {
  const W = 1.1579;
  const H = 2.0;
  const pxW = 1158;
  const pxH = 2000;
  const c = document.createElement('canvas');
  c.width = pxW;
  c.height = pxH;
  const g = c.getContext('2d');
  g.clearRect(0, 0, pxW, pxH);
  const mx = (x) => (x + W / 2) * (pxW / W);
  const my = (y) => (H / 2 - y) * (pxH / H);
  // Canvas units are 1000 px per model unit vertically; scale stroke widths accordingly.
  const u = (v) => v * 1000;

  // Battery cover panel seam — actual flat back bounds from modretro.glb: x ±0.497, y -0.912..-0.144.
  const bx0 = -0.488, bx1 = 0.488, by0 = -0.906, by1 = -0.152;
  const coverPath = () => {
    const r = 0.055;
    g.beginPath();
    g.moveTo(mx(bx0 + r), my(by1));
    g.arcTo(mx(bx1), my(by1), mx(bx1), my(by1 - r), u(r));
    g.lineTo(mx(bx1), my(by0 + r));
    g.arcTo(mx(bx1), my(by0), mx(bx1 - r), my(by0), u(r));
    g.lineTo(mx(bx0 + r), my(by0));
    g.arcTo(mx(bx0), my(by0), mx(bx0), my(by0 + r), u(r));
    g.lineTo(mx(bx0), my(by1 - r));
    g.arcTo(mx(bx0), my(by1), mx(bx0 + r), my(by1), u(r));
    g.closePath();
  };
  g.fillStyle = 'rgba(28,32,42,0.045)';
  coverPath(); g.fill();
  g.strokeStyle = 'rgba(26,30,40,0.42)';
  g.lineWidth = u(0.0045);
  coverPath(); g.stroke();
  g.strokeStyle = 'rgba(255,255,255,0.55)';
  g.lineWidth = u(0.002);
  const inner = () => {
    const r = 0.05, d = 0.01;
    g.beginPath();
    g.moveTo(mx(bx0 + r), my(by1 - d));
    g.arcTo(mx(bx1 - d), my(by1 - d), mx(bx1 - d), my(by1 - r), u(r));
    g.lineTo(mx(bx1 - d), my(by0 + r));
    g.arcTo(mx(bx1 - d), my(by0 + d), mx(bx1 - r), my(by0 + d), u(r));
    g.lineTo(mx(bx0 + r), my(by0 + d));
    g.arcTo(mx(bx0 + d), my(by0 + d), mx(bx0 + d), my(by0 + r), u(r));
    g.lineTo(mx(bx0 + d), my(by1 - r));
    g.arcTo(mx(bx0 + d), my(by1 - d), mx(bx0 + r), my(by1 - d), u(r));
    g.closePath();
  };
  inner(); g.stroke();

  // Cover pull notch along the actual bottom edge.
  g.strokeStyle = 'rgba(26,30,40,0.40)';
  g.lineWidth = u(0.0035);
  g.beginPath();
  g.arc(mx(0), my(by0 + 0.035), u(0.048), 0.15 * Math.PI, 0.85 * Math.PI);
  g.stroke();

  // Subtle embossed wordmark on the battery door.
  g.fillStyle = 'rgba(28,32,42,0.20)';
  g.font = `700 28px ${FONT_SANS}`;
  g.textAlign = 'center';
  g.textBaseline = 'middle';
  g.fillText('M O D R E T R O', mx(0), my(-0.53));

  const tex = new THREE.CanvasTexture(c);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = 8;
  tex.needsUpdate = true;

  const geo = new THREE.PlaneGeometry(W, H);
  const mat = new THREE.MeshStandardMaterial({
    map: tex,
    transparent: true,
    depthWrite: false,
    roughness: 0.55,
    metalness: 0.02,
    polygonOffset: true,
    polygonOffsetFactor: -2,
  });
  const mesh = new THREE.Mesh(geo, mat);
  mesh.name = 'ModRetroBackDecal';
  mesh.rotation.y = Math.PI;
  mesh.position.set(0, 0, -0.2146);
  return mesh;
}

/**
 * Partition CaseShell's indexed BufferGeometry into [shellWhiteMat, hardwareDarkMat]
 * along exact sculpted CAD pocket boundaries so all 4 screw wells, upper rear rectangular
 * clip slots, upper side strap slots, bottom battery latch, bottom ports, top switch/IR
 * pockets, side port slots, and inner cartridge bay cavity render crisp matte-black with
 * zero floating planes or Z-fighting.
 */
function partitionCaseShellMaterials(shellNode) {
  const whiteMat = new THREE.MeshStandardMaterial(standardParams(SHELL_WHITE, 0.34, 0.05, 0.95));
  const darkMat = new THREE.MeshStandardMaterial(standardParams(HARDWARE_BLACK, 0.60, 0.06, 0.62));

  shellNode.traverse((obj) => {
    if (!obj.isMesh || !obj.geometry || !obj.geometry.index) return;
    const geo = obj.geometry;
    const pos = geo.attributes.position;
    const idx = geo.index;
    const triCount = Math.floor(idx.count / 3);
    if (!pos || triCount <= 0) {
      obj.material = whiteMat;
      return;
    }

    const oldMats = Array.isArray(obj.material) ? obj.material : [obj.material];
    for (const m of oldMats) if (m && typeof m.dispose === 'function') m.dispose();

    const whiteTris = [];
    const darkTris = [];

    for (let t = 0; t < triCount; t++) {
      const i0 = idx.getX(t * 3);
      const i1 = idx.getX(t * 3 + 1);
      const i2 = idx.getX(t * 3 + 2);

      const x0 = pos.getX(i0), y0 = pos.getY(i0), z0 = pos.getZ(i0);
      const x1 = pos.getX(i1), y1 = pos.getY(i1), z1 = pos.getZ(i1);
      const x2 = pos.getX(i2), y2 = pos.getY(i2), z2 = pos.getZ(i2);

      const cx = (x0 + x1 + x2) / 3;
      const cy = (y0 + y1 + y2) / 3;
      const cz = (z0 + z1 + z2) / 3;
      const ax = Math.abs(cx);
      const sx = cx >= 0 ? 1 : -1;

      const ux = x1 - x0, uy = y1 - y0, uz = z1 - z0;
      const vx = x2 - x0, vy = y2 - y0, vz = z2 - z0;
      let nx = uy * vz - uz * vy;
      let ny = uz * vx - ux * vz;
      let nz = ux * vy - uy * vx;
      const nLen = Math.hypot(nx, ny, nz) || 1;
      nx /= nLen;
      ny /= nLen;
      nz /= nLen;

      let isDark = false;

      // 1. Upper-left & upper-right rear circular screw counterbores (±0.4975, +0.9272)
      const dux = ax - 0.4975;
      const duy = cy - 0.9272;
      const ru = Math.hypot(dux, duy);
      const zSkinUpper = -0.1163 + Math.max(0, ax - 0.465) * 0.40;
      if (ru < 0.0325 && cz < -0.075) {
        if (ru < 0.0285 || (dux * nx * sx + duy * ny) < -0.02 || cz > zSkinUpper + 0.0020) {
          isDark = true;
        }
      }

      // 2. Upper-left & upper-right rear rectangular clip slots (|X| in 0.470..0.531, Y in 0.786..0.894)
      if (!isDark && ax > 0.470 && ax < 0.531 && cy > 0.786 && cy < 0.894 && cz < -0.060) {
        const drx = ax - 0.5005;
        const dry = cy - 0.8400;
        if ((drx * nx * sx + dry * ny) < -0.02 || cz > zSkinUpper + 0.0020) {
          isDark = true;
        }
      }

      // 3. Upper-left & upper-right side-seam strap slots (|X| > 0.544, Y in 0.780..0.891)
      if (!isDark && ax > 0.544 && cy > 0.780 && cy < 0.891 && cz > -0.038 && cz < 0.054) {
        if (((cy - 0.835) * ny + (cz - 0.008) * nz) < -0.03 || ax < 0.5735) {
          isDark = true;
        }
      }

      // 4. Lower-left & lower-right rear circular screw counterbores (±0.5008, -0.5744)
      if (!isDark && cy > -0.614 && cy < -0.535 && ax > 0.464 && ax < 0.537 && cz < -0.160) {
        const dlx = ax - 0.5008;
        const dly = cy + 0.5744;
        const rl = Math.hypot(dlx, dly);
        const zSkinLower = -0.2148 + Math.max(0, ax - 0.470) * 0.36;
        if (rl < 0.0355 && (rl < 0.0320 || (dlx * nx * sx + dly * ny) < -0.015 || cz > zSkinLower + 0.0020)) {
          isDark = true;
        }
      }

      // 5. Bottom battery-door release latch button (|X| < 0.064, Y in -0.992..-0.948, Z in -0.194..-0.150)
      if (!isDark && ax < 0.064 && cy < -0.948 && cy > -0.992 && cz > -0.194 && cz < -0.150) {
        isDark = true;
      }

      // 6. Bottom recessed ports (3.5mm jack, LED pinhole, USB-C, 10 speaker grille holes)
      if (!isDark && cy > -0.9980 && cy < -0.930 && cz > 0.078 && cz < 0.182 && ax < 0.410) {
        isDark = true;
      }

      // 7. Top pockets (Power switch channel on -X, IR transceiver window on +X)
      if (!isDark && cy > 0.940 && cy < 0.9965 && cz > 0.043 && cz < 0.148) {
        if ((cx > -0.452 && cx < -0.211) || (cx > -0.004 && cx < 0.452)) {
          isDark = true;
        }
      }

      // 8. Side seam slots (+X volume wheel slot, -X link port slot)
      if (!isDark && ax > 0.540 && ax < 0.5755 && cy > 0.010 && cy < 0.261 && cz > 0.015 && cz < 0.086) {
        isDark = true;
      }

      // 9. Inner rear cartridge bay cavity (|X| < 0.4335, Y > 0.462, Z in -0.1165..+0.054)
      if (!isDark && ax < 0.4335 && cy > 0.462 && cz > -0.1165 && cz < 0.054) {
        const isOuterRearBelowBay = cy < 0.484 && cz < -0.1150 && nz < -0.75;
        const isTopOuterSkin = cy > 0.9975 && ny > 0.85;
        if (!isOuterRearBelowBay && !isTopOuterSkin) {
          isDark = true;
        }
      }

      // 10. Interior shell wall behind open screw & slot through-holes
      if (!isDark && cz > 0.032 && cz < 0.056 && nz < -0.80 && ax < 0.550) {
        if (cy > 0.460 || (cy > -0.630 && cy < -0.520 && ax > 0.450)) {
          isDark = true;
        }
      }
      if (!isDark && ax > 0.510 && ax < 0.568 && cy > 0.760 && cy < 0.900 && cz > -0.050 && cz < 0.055 && (nx * sx) < -0.70) {
        isDark = true;
      }

      if (isDark) darkTris.push(i0, i1, i2);
      else whiteTris.push(i0, i1, i2);
    }

    const totalIdx = whiteTris.length + darkTris.length;
    const ArrayCtor = pos.count > 65535 ? Uint32Array : Uint16Array;
    const merged = new ArrayCtor(totalIdx);
    merged.set(whiteTris, 0);
    merged.set(darkTris, whiteTris.length);

    geo.setIndex(new THREE.BufferAttribute(merged, 1));
    geo.clearGroups();
    if (whiteTris.length > 0) geo.addGroup(0, whiteTris.length, 0);
    if (darkTris.length > 0) geo.addGroup(whiteTris.length, darkTris.length, 1);
    obj.material = [whiteMat, darkMat];
  });
}

/**
 * Build 3D Cartridge Bay Liner & Connector Housing + Spring-Loaded Slot Dust-Cover Flap.
 * Seals the entire rear cartridge bay [X: -0.431..+0.431, Y: 0.470..0.998, Z: -0.116..+0.039]
 * in matte charcoal/black hardware and exposes setDustCoverOpen(amount01).
 */
function buildCartridgeBayAssembly() {
  const group = new THREE.Group();
  group.name = 'ModRetroCartridgeBay';

  const linerMat = new THREE.MeshStandardMaterial(standardParams('#181B22', 0.66, 0.06, 0.58));
  const deepMat = new THREE.MeshStandardMaterial(standardParams('#0F1116', 0.80, 0.04, 0.35));
  const flapMat = new THREE.MeshStandardMaterial(standardParams('#1D2028', 0.54, 0.07, 0.65));
  const pinMat = new THREE.MeshStandardMaterial(standardParams('#8E7438', 0.38, 0.72, 0.85));

  // Front inner bay floor wall (ahead of CaseShell's Z = +0.0402 wall, tucked below Y = 0.990)
  const frontWall = new THREE.Mesh(new THREE.BoxGeometry(0.860, 0.520, 0.0042), linerMat);
  frontWall.position.set(0, 0.730, 0.0376);
  group.add(frontWall);

  // Subtle vertical molded guide ribs on the bay inner wall (visible when bay is empty;
  // behind Z = +0.0330 when a cartridge is seated)
  const ribGeo = new THREE.BoxGeometry(0.012, 0.456, 0.0022);
  for (const rx of [-0.30, -0.11, 0.11, 0.30]) {
    const rib = new THREE.Mesh(ribGeo, deepMat);
    rib.position.set(rx, 0.716, 0.0352);
    group.add(rib);
  }

  // Left & right inner bay side liners + guide cheeks (X in ±[0.4222..0.4308], Y in [0.472..0.974]
  // so the rear top corner never pokes above CaseShell's rounded rear shoulder bevel)
  const sideGeo = new THREE.BoxGeometry(0.0086, 0.502, 0.1510);
  const leftSide = new THREE.Mesh(sideGeo, linerMat);
  leftSide.position.set(-0.4265, 0.723, -0.0375);
  group.add(leftSide);

  const rightSide = new THREE.Mesh(sideGeo, linerMat);
  rightSide.position.set(0.4265, 0.723, -0.0375);
  group.add(rightSide);

  // Upper-front side cheeks (Z in [-0.045..+0.038], Y in [0.974..0.990]) where the top shell is full height
  const upperCheekGeo = new THREE.BoxGeometry(0.0086, 0.016, 0.083);
  const leftUpperCheek = new THREE.Mesh(upperCheekGeo, linerMat);
  leftUpperCheek.position.set(-0.4265, 0.982, -0.0035);
  group.add(leftUpperCheek);

  const rightUpperCheek = new THREE.Mesh(upperCheekGeo, linerMat);
  rightUpperCheek.position.set(0.4265, 0.982, -0.0035);
  group.add(rightUpperCheek);

  // Bottom bay throat seal & connector housing sill (Y in [0.466..0.483])
  const bottomSill = new THREE.Mesh(new THREE.BoxGeometry(0.860, 0.017, 0.1535), linerMat);
  bottomSill.position.set(0, 0.4745, -0.0385);
  group.add(bottomSill);

  // Deep recessed 32-pin edge-connector slot throat (visible only when peering down into empty slot)
  const slotWell = new THREE.Mesh(new THREE.BoxGeometry(0.710, 0.006, 0.056), deepMat);
  slotWell.position.set(0, 0.4835, -0.0392);
  group.add(slotWell);

  const pinStrip = new THREE.Mesh(new THREE.BoxGeometry(0.640, 0.003, 0.012), pinMat);
  pinStrip.position.set(0, 0.4852, -0.0392);
  group.add(pinStrip);

  // Spring-loaded upper dust-cover flap hinged along the front-upper edge (Y = 0.974, Z = +0.0355)
  const dustCoverPivot = new THREE.Group();
  dustCoverPivot.name = 'CartridgeDustCoverPivot';
  dustCoverPivot.position.set(0, 0.974, 0.0355);
  group.add(dustCoverPivot);

  // Flap spans X in [-0.421..+0.421] (0.842 wide) and local Z in [-0.1455..0] (world Z: -0.110..+0.0355 when closed)
  const flapPlate = new THREE.Mesh(new THREE.BoxGeometry(0.842, 0.0055, 0.1455), flapMat);
  flapPlate.position.set(0, 0, -0.07275);
  dustCoverPivot.add(flapPlate);

  // Subtle molded seam ridge & rear lip across the dust cover so it reads as real hinged hardware
  const flapSeam = new THREE.Mesh(new THREE.BoxGeometry(0.836, 0.0022, 0.006), deepMat);
  flapSeam.position.set(0, 0.0032, -0.074);
  dustCoverPivot.add(flapSeam);

  const flapRearLip = new THREE.Mesh(new THREE.BoxGeometry(0.840, 0.0075, 0.008), linerMat);
  flapRearLip.position.set(0, -0.001, -0.1415);
  dustCoverPivot.add(flapRearLip);

  function setDustCoverOpen(amount01) {
    const t = clamp01(amount01);
    // Closed: slight 1.5 deg upward spring preload; Open: folds -88.5 deg downward flat against Z = +0.0355
    dustCoverPivot.rotation.x = 0.026 * (1 - t) - Math.PI * 0.492 * t;
  }
  setDustCoverOpen(0);

  return { group, setDustCoverOpen };
}

/**
 * Build 3D dark hardware accents seated inside CaseShell's sculpted CAD pockets:
 * - 4x black-oxide cross-head screws + backing plugs (upper & lower rear screw wells)
 * - 2x upper rear rectangular clip-slot backing plugs + 2x upper side-seam slot plugs
 * - Top sliding matte-black Power Switch (-X) + flush dark-smoked IR window (+X)
 * - Side serrated matte-black Volume Wheel & Menu Button (+X) + recessed Link Port (-X)
 */
function buildHardwareAccents() {
  const group = new THREE.Group();
  group.name = 'ModRetroHardwareAccents';

  const plugMat = new THREE.MeshStandardMaterial(standardParams('#0E1015', 0.82, 0.04, 0.30));
  const hwMat = new THREE.MeshStandardMaterial(standardParams('#1C1F27', 0.48, 0.08, 0.72));
  const screwHeadMat = new THREE.MeshStandardMaterial(standardParams('#20242E', 0.40, 0.34, 0.80));
  const slotDarkMat = new THREE.MeshStandardMaterial(standardParams('#090A0E', 0.88, 0.05, 0.20));
  const irGlassMat = new THREE.MeshStandardMaterial(standardParams('#0D0F15', 0.16, 0.08, 1.15));

  function makeScrewUnit(x, y, z, tiltY, wellRadius, headRadius) {
    const unit = new THREE.Group();
    unit.position.set(x, y, z);
    unit.rotation.y = tiltY;

    const wellPlug = new THREE.Mesh(new THREE.CylinderGeometry(wellRadius, wellRadius, 0.012, 24), plugMat);
    wellPlug.rotation.x = Math.PI / 2;
    wellPlug.position.z = 0.004;
    unit.add(wellPlug);

    const head = new THREE.Mesh(new THREE.CylinderGeometry(headRadius, headRadius, 0.0055, 24), screwHeadMat);
    head.rotation.x = Math.PI / 2;
    head.position.z = -0.001;
    unit.add(head);

    const crossW = headRadius * 1.22;
    const crossT = headRadius * 0.22;
    const barA = new THREE.Mesh(new THREE.BoxGeometry(crossW, crossT, 0.0022), slotDarkMat);
    barA.position.z = -0.0034;
    unit.add(barA);

    const barB = new THREE.Mesh(new THREE.BoxGeometry(crossT, crossW, 0.0022), slotDarkMat);
    barB.position.z = -0.0034;
    unit.add(barB);

    return unit;
  }

  // Upper-left & upper-right rear screws (±0.4975, +0.9272)
  group.add(makeScrewUnit(0.4975, 0.9272, -0.1020, -0.37, 0.025, 0.0150));
  group.add(makeScrewUnit(-0.4975, 0.9272, -0.1020, 0.37, 0.025, 0.0150));

  // Lower-left & lower-right rear screws (±0.5008, -0.5744)
  group.add(makeScrewUnit(0.5008, -0.5744, -0.2025, -0.34, 0.028, 0.0162));
  group.add(makeScrewUnit(-0.5008, -0.5744, -0.2025, 0.34, 0.028, 0.0162));

  // Upper-left & upper-right rear rectangular clip-slot deep backing plugs (±0.5005, +0.8400)
  const rectPlugGeo = new THREE.BoxGeometry(0.052, 0.100, 0.014);
  for (const sx of [1, -1]) {
    const rp = new THREE.Mesh(rectPlugGeo, plugMat);
    rp.position.set(sx * 0.5005, 0.8400, -0.0915);
    rp.rotation.y = -sx * 0.38;
    group.add(rp);
  }

  // Upper-left & upper-right side-seam strap slot backing plugs (±0.556, +0.835, +0.008)
  const sideStrapPlugGeo = new THREE.BoxGeometry(0.014, 0.102, 0.078);
  for (const sx of [1, -1]) {
    const sp = new THREE.Mesh(sideStrapPlugGeo, plugMat);
    sp.position.set(sx * 0.556, 0.835, 0.008);
    group.add(sp);
  }

  // Top Power Switch (-X pocket: X in [-0.450..-0.213], Y_floor = 0.985, Z in [0.045..0.146])
  const pwrBase = new THREE.Mesh(new THREE.BoxGeometry(0.228, 0.012, 0.094), plugMat);
  pwrBase.position.set(-0.331, 0.988, 0.0955);
  group.add(pwrBase);

  const pwrKnob = new THREE.Mesh(new THREE.BoxGeometry(0.086, 0.025, 0.066), hwMat);
  pwrKnob.position.set(-0.354, 1.002, 0.0955);
  group.add(pwrKnob);

  const pwrRidgeGeo = new THREE.BoxGeometry(0.0065, 0.0055, 0.054);
  for (const rx of [-0.370, -0.354, -0.338]) {
    const ridge = new THREE.Mesh(pwrRidgeGeo, hwMat);
    ridge.position.set(rx, 1.0165, 0.0955);
    group.add(ridge);
  }

  // Top smoked IR transceiver window (+X pocket: X in [-0.002..+0.450], Z in [0.045..0.146])
  const irWin = new THREE.Mesh(new THREE.BoxGeometry(0.442, 0.013, 0.095), irGlassMat);
  irWin.position.set(0.224, 0.989, 0.0955);
  group.add(irWin);

  // +X Side (left edge in rear view): serrated matte-black Volume Wheel + Menu Button
  const wheelGroup = new THREE.Group();
  wheelGroup.position.set(0.506, 0.158, 0.048);
  const wheelDisc = new THREE.Mesh(new THREE.CylinderGeometry(0.085, 0.085, 0.032, 36), hwMat);
  wheelDisc.rotation.x = Math.PI / 2;
  wheelGroup.add(wheelDisc);

  const toothGeo = new THREE.BoxGeometry(0.0055, 0.0045, 0.030);
  const toothCount = 24;
  for (let i = 0; i < toothCount; i++) {
    const a = (i / toothCount) * Math.PI * 2;
    const tooth = new THREE.Mesh(toothGeo, plugMat);
    tooth.position.set(Math.cos(a) * 0.0855, Math.sin(a) * 0.0855, 0);
    tooth.rotation.z = a;
    wheelGroup.add(tooth);
  }
  group.add(wheelGroup);

  const menuBtn = new THREE.Mesh(new THREE.CapsuleGeometry(0.010, 0.044, 6, 12), hwMat);
  menuBtn.position.set(0.5735, -0.078, 0.046);
  group.add(menuBtn);

  // -X Side (right edge in rear view): dark recessed EXT Link Cable port insert
  const extHousing = new THREE.Mesh(new THREE.BoxGeometry(0.022, 0.178, 0.046), plugMat);
  extHousing.position.set(-0.562, 0.109, 0.046);
  group.add(extHousing);

  const extTongue = new THREE.Mesh(new THREE.BoxGeometry(0.010, 0.118, 0.009), hwMat);
  extTongue.position.set(-0.565, 0.109, 0.046);
  group.add(extTongue);

  return group;
}

function disposeObjectTree(root) {
  const geometries = new Set();
  const materials = new Set();
  const textures = new Set();
  root.traverse((obj) => {
    if (obj.geometry) geometries.add(obj.geometry);
    if (!obj.material) return;
    const list = Array.isArray(obj.material) ? obj.material : [obj.material];
    for (const mat of list) if (mat) materials.add(mat);
  });
  for (const mat of materials) {
    for (const key of Object.keys(mat)) {
      const value = mat[key];
      if (value && value.isTexture) textures.add(value);
    }
    if (typeof mat.dispose === 'function') mat.dispose();
  }
  for (const tex of textures) tex.dispose();
  for (const geo of geometries) geo.dispose();
}

export async function createModRetroViewer(containerEl, lcdCanvas, callbacks = {}) {
  if (!containerEl) throw new Error('createModRetroViewer requires a container element');
  if (!lcdCanvas) throw new Error('createModRetroViewer requires an LCD canvas');
  const cb = callbacks || {};

  // Start fetching the GLB in parallel with WebGL + PMREM setup
  const loader = new GLTFLoader();
  const gltfPromise = loader.loadAsync(modelUrl());
  gltfPromise.catch(() => {}); // handled when awaited below

  let renderer;
  try {
    renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true, powerPreference: 'high-performance' });
  } catch (err) {
    throw new Error(`WebGL unavailable: ${err && err.message ? err.message : err}`);
  }

  let cleanedUp = false;
  let tiltGroup = null;
  let modelRoot = null;
  let resizeObserver = null;
  let activePointer = null;
  let orbitDragging = false;
  let pointerNormX = 0;
  let pointerNormY = 0;
  let targetYaw = 0;
  let targetPitch = 0;
  let curYaw = 0;
  let curPitch = 0;
  let activeUse = false;
  let activeUseUntil = 0;
  let signing = false;
  let seatedCartId = null;
  let pendingInsertCartId = null;
  let bayAssembly = null;
  let scene = null;
  let camera = null;
  let controls = null;
  let pmrem = null;
  let envTarget = null;
  let canvasTexture = null;
  let signingLight = null;
  let nodes = {};
  let aMats = [];
  let bMats = [];
  let dpadMats = [];
  let startMats = [];
  let selectMats = [];
  const baseColors = new Map();
  const rigs = new Map();
  const pressed = new Set();
  let onPointerDown = null;
  let onPointerMove = null;
  let onPointerLeave = null;
  let onLostPointerCapture = null;
  let onPointerRelease = null;
  let onGlobalPointerMove = null;
  let onGlobalPointerLeave = null;
  let onControlsStart = null;
  let onControlsEnd = null;
  let insert = null;
  let insertToken = 0;
  let cartHolder = null;
  let cartPivot = null;
  const cartCache = new Map();
  const cartPending = new Map();

  const domEl = renderer.domElement;
  domEl.style.display = 'block';
  domEl.style.width = '100%';
  domEl.style.height = '100%';
  domEl.style.touchAction = 'none';
  domEl.style.cursor = 'grab';
  domEl.setAttribute('aria-label', '3D ModRetro Chromatic. Drag to orbit, scroll to zoom, click the buttons.');
  containerEl.appendChild(domEl);

  function cleanup() {
    if (cleanedUp) return;
    cleanedUp = true;
    activePointer = null;
    pendingInsertCartId = null;
    seatedCartId = null;
    insertToken++;
    insert = null;
    if (renderer) renderer.setAnimationLoop(null);
    if (resizeObserver) resizeObserver.disconnect();
    if (onPointerDown) domEl.removeEventListener('pointerdown', onPointerDown, true);
    if (onPointerMove) domEl.removeEventListener('pointermove', onPointerMove);
    if (onPointerLeave) domEl.removeEventListener('pointerleave', onPointerLeave);
    if (onLostPointerCapture) domEl.removeEventListener('lostpointercapture', onLostPointerCapture);
    if (onPointerRelease) {
      window.removeEventListener('pointerup', onPointerRelease, true);
      window.removeEventListener('pointercancel', onPointerRelease, true);
    }
    if (onGlobalPointerMove) window.removeEventListener('pointermove', onGlobalPointerMove);
    if (onGlobalPointerLeave) {
      document.removeEventListener('mouseleave', onGlobalPointerLeave);
      window.removeEventListener('blur', onGlobalPointerLeave);
    }
    if (controls && onControlsStart) controls.removeEventListener('start', onControlsStart);
    if (controls && onControlsEnd) controls.removeEventListener('end', onControlsEnd);
    if (controls) controls.dispose();
    if (cartHolder) {
      if (cartHolder.parent) cartHolder.parent.remove(cartHolder);
      cartHolder = null;
      cartPivot = null;
    }
    for (const entry of cartCache.values()) {
      try { entry.dispose(); } catch { /* ignore */ }
    }
    cartCache.clear();
    cartPending.clear();
    if (tiltGroup) {
      if (scene) scene.remove(tiltGroup);
      disposeObjectTree(tiltGroup);
      tiltGroup = null;
      modelRoot = null;
    } else if (modelRoot) {
      if (scene) scene.remove(modelRoot);
      disposeObjectTree(modelRoot);
      modelRoot = null;
    }
    if (canvasTexture) canvasTexture.dispose();
    if (envTarget) envTarget.dispose();
    if (pmrem) pmrem.dispose();
    if (renderer) {
      renderer.dispose();
      try { renderer.forceContextLoss(); } catch { /* already gone */ }
    }
    if (domEl.parentNode) domEl.parentNode.removeChild(domEl);
  }

  try {
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setClearColor(0x000000, 0);
    renderer.outputColorSpace = THREE.SRGBColorSpace;
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.08;

    scene = new THREE.Scene();
    camera = new THREE.PerspectiveCamera(CAMERA_FOV, 420 / 540, 0.1, 40);
    camera.position.copy(HERO_CAMERA);
    camera.lookAt(HERO_TARGET);

    pmrem = new THREE.PMREMGenerator(renderer);
    const room = new RoomEnvironment();
    envTarget = pmrem.fromScene(room, 0.04);
    scene.environment = envTarget.texture;
    scene.environmentIntensity = 0.62;
    if (typeof room.dispose === 'function') room.dispose();
    pmrem.dispose();
    pmrem = null;

    // Bright, crisp neutral-white studio lighting matching ModRetro product photography
    const hemi = new THREE.HemisphereLight(0xffffff, 0xe4e5ec, 0.8);
    scene.add(hemi);

    const keyLight = new THREE.DirectionalLight(0xffffff, 1.05);
    keyLight.position.set(2.0, 2.8, 3.6);
    scene.add(keyLight);

    const fillLight = new THREE.DirectionalLight(0xeef1ff, 0.45);
    fillLight.position.set(-2.8, 0.8, 2.6);
    scene.add(fillLight);

    const rimLight = new THREE.DirectionalLight(0xffffff, 0.75);
    rimLight.position.set(-1.2, 2.4, -2.8);
    scene.add(rimLight);

    signingLight = new THREE.PointLight(0x9b7ae0, 0, 3.6, 2);
    signingLight.position.set(0.0, 0.42, 0.75);
    scene.add(signingLight);

    canvasTexture = new THREE.CanvasTexture(lcdCanvas);
    canvasTexture.flipY = true;
    canvasTexture.magFilter = THREE.NearestFilter;
    canvasTexture.minFilter = THREE.LinearFilter;
    canvasTexture.generateMipmaps = false;
    canvasTexture.colorSpace = THREE.SRGBColorSpace;
    canvasTexture.needsUpdate = true;

    controls = new OrbitControls(camera, domEl);
    controls.enableDamping = true;
    controls.dampingFactor = 0.08;
    controls.enablePan = false;
    controls.enableZoom = false;
    controls.minDistance = MIN_DISTANCE;
    controls.maxDistance = MAX_DISTANCE;
    controls.minPolarAngle = MIN_POLAR;
    controls.maxPolarAngle = MAX_POLAR;
    controls.rotateSpeed = 0.85;
    controls.zoomSpeed = 0.8;
    controls.target.copy(HERO_TARGET);
    controls.update();

    const gltf = await gltfPromise;
    if (cleanedUp) throw new Error('Viewer was destroyed while loading');

    modelRoot = gltf.scene;
    tiltGroup = new THREE.Group();
    tiltGroup.add(modelRoot);
    scene.add(tiltGroup);
    tiltGroup.updateMatrixWorld(true);

    const requiredSet = new Set(REQUIRED_NODES);
    nodes = {};
    modelRoot.traverse((obj) => {
      if (obj.name && requiredSet.has(obj.name) && !nodes[obj.name]) nodes[obj.name] = obj;
    });
    const missing = REQUIRED_NODES.filter((name) => !nodes[name]);
    if (missing.length) throw new Error(`modretro.glb missing nodes: ${missing.join(', ')}`);

    // Clone shared materials before tuning
    const semanticNodes = [
      NODE.shell, NODE.glass, NODE.dpad, NODE.a, NODE.b, NODE.start, NODE.select, NODE.lcd,
    ].map((name) => [name, nodes[name]]);
    const owners = new Map();
    for (const [key, node] of semanticNodes) {
      node.traverse((obj) => {
        if (!obj.isMesh || !obj.material) return;
        const list = Array.isArray(obj.material) ? obj.material : [obj.material];
        for (const mat of list) {
          if (!mat) continue;
          if (!owners.has(mat)) owners.set(mat, new Set());
          owners.get(mat).add(key);
        }
      });
    }
    for (const [, node] of semanticNodes) {
      node.traverse((obj) => {
        if (!obj.isMesh || !obj.material) return;
        const detach = (mat) => {
          if (!mat) return mat;
          const shared = owners.get(mat);
          return shared && shared.size > 1 ? mat.clone() : mat;
        };
        obj.material = Array.isArray(obj.material) ? obj.material.map(detach) : detach(obj.material);
      });
    }

    // Apply single official ModRetro Chromatic Cloud (White + Violet) colorway + dark CAD recesses
    partitionCaseShellMaterials(nodes[NODE.shell]);
    dpadMats = tuneNodeMaterials(nodes[NODE.dpad], standardParams(BTN_CHARCOAL, 0.54, 0.06, 0.85));
    startMats = tuneNodeMaterials(nodes[NODE.start], standardParams(BTN_CHARCOAL, 0.54, 0.06, 0.85));
    selectMats = tuneNodeMaterials(nodes[NODE.select], standardParams(BTN_CHARCOAL, 0.54, 0.06, 0.85));
    aMats = tuneNodeMaterials(nodes[NODE.a], standardParams(BTN_VIOLET, 0.38, 0.05, 0.9));
    bMats = tuneNodeMaterials(nodes[NODE.b], standardParams(BTN_VIOLET, 0.38, 0.05, 0.9));

    registerBaseColors(baseColors, dpadMats, BTN_CHARCOAL);
    registerBaseColors(baseColors, startMats, BTN_CHARCOAL);
    registerBaseColors(baseColors, selectMats, BTN_CHARCOAL);
    registerBaseColors(baseColors, aMats, BTN_VIOLET);
    registerBaseColors(baseColors, bMats, BTN_VIOLET);

    // Replace raw square ScreenGlass with smooth rounded-corner sapphire lens + MODRETRO logo
    nodes[NODE.glass].visible = false;
    modelRoot.add(buildSapphireLensMesh());

    // Add crisp front faceplate decal (CHROMATIC + lavender bars + A/B/SELECT/START + corner stripes)
    modelRoot.add(buildFaceplateDecalMesh());
    // Back battery door seam & subtle wordmark
    modelRoot.add(buildBackDecalMesh());
    // 3D dark-lined cartridge bay + spring-loaded dust-cover flap
    bayAssembly = buildCartridgeBayAssembly();
    modelRoot.add(bayAssembly.group);
    // 3D black hardware screws, slot plugs, top power switch & IR window, side volume wheel & menu button
    modelRoot.add(buildHardwareAccents());

    // Unlit, untonemapped IPS LCD texture seated cleanly inside the sapphire lens
    const lcdMaterial = new THREE.MeshBasicMaterial({ map: canvasTexture, toneMapped: false });
    nodes[NODE.lcd].traverse((obj) => {
      if (!obj.isMesh) return;
      const old = Array.isArray(obj.material) ? obj.material : [obj.material];
      for (const mat of old) if (mat) mat.dispose();
      obj.material = lcdMaterial;
    });
    nodes[NODE.lcd].position.z += 0.0190;
    nodes[NODE.lcd].position.y += 0.008;

    // Button press rigs
    modelRoot.updateMatrixWorld(true);
    for (const name of [NODE.a, NODE.b, NODE.start, NODE.select, NODE.dpad]) {
      const node = nodes[name];
      const parentQuat = new THREE.Quaternion();
      if (node.parent) node.parent.getWorldQuaternion(parentQuat);
      const rig = {
        node,
        basePos: node.position.clone(),
        baseQuat: node.quaternion.clone(),
        pressDir: AXIS_NEG_Z.clone().applyQuaternion(parentQuat),
        parentQuat,
        parentQuatInv: parentQuat.clone().invert(),
        centerLocal: null,
      };
      if (name === NODE.dpad) {
        rig.centerLocal = localBoundingBoxCenter(node);
      }
      rigs.set(name, rig);
    }

    function tintMaterials(materials, active, factor) {
      for (const mat of materials) {
        const base = baseColors.get(mat);
        if (!base) continue;
        mat.color.copy(base);
        if (active) mat.color.multiplyScalar(factor);
      }
    }

    function refreshPressVisual() {
      for (const nodeName of [NODE.a, NODE.b, NODE.start, NODE.select]) {
        const rig = rigs.get(nodeName);
        if (!rig) continue;
        rig.node.position.copy(rig.basePos);
        if (pressed.has(NODE_TO_BUTTON[nodeName])) {
          rig.node.position.addScaledVector(rig.pressDir, BUTTON_TRAVEL);
        }
      }
      const dpadRig = rigs.get(NODE.dpad);
      if (dpadRig) {
        const up = pressed.has('up') ? 1 : 0;
        const down = pressed.has('down') ? 1 : 0;
        const left = pressed.has('left') ? 1 : 0;
        const right = pressed.has('right') ? 1 : 0;
        const any = up + down + left + right > 0;
        const rx = (down - up) * DPAD_TILT;
        const ry = (right - left) * DPAD_TILT;
        const deltaWorld = new THREE.Quaternion()
          .setFromAxisAngle(AXIS_X, rx)
          .multiply(new THREE.Quaternion().setFromAxisAngle(AXIS_Y, ry));
        const deltaLocal = deltaWorld
          .premultiply(dpadRig.parentQuatInv)
          .multiply(dpadRig.parentQuat);
        dpadRig.node.quaternion.copy(deltaLocal).multiply(dpadRig.baseQuat);
        dpadRig.node.position.copy(dpadRig.basePos);
        if (any) dpadRig.node.position.addScaledVector(dpadRig.pressDir, DPAD_TRAVEL);
      }
      tintMaterials(aMats, pressed.has('a'), PRESS_TINT);
      tintMaterials(bMats, pressed.has('b'), PRESS_TINT);
      tintMaterials(startMats, pressed.has('start'), PRESS_TINT);
      tintMaterials(selectMats, pressed.has('select'), PRESS_TINT);
      tintMaterials(dpadMats, pressed.has('up') || pressed.has('down') || pressed.has('left') || pressed.has('right'), DPAD_PRESS_TINT);
      modelRoot.updateMatrixWorld(true);
    }

    function setActiveUse(isActive) {
      activeUse = Boolean(isActive);
    }

    function notifyUserInput(holdMs = DEFAULT_INPUT_HOLD_MS) {
      const ms = Number.isFinite(holdMs) ? Math.max(0, holdMs) : DEFAULT_INPUT_HOLD_MS;
      activeUseUntil = Math.max(activeUseUntil, performance.now() + ms);
    }

    function pressVisual(name, down) {
      const key = String(name || '').toLowerCase();
      if (!BUTTON_NAMES.has(key)) return false;
      const want = Boolean(down);
      if (want) notifyUserInput(DEFAULT_INPUT_HOLD_MS);
      if (pressed.has(key) === want) return false;
      if (want) pressed.add(key);
      else pressed.delete(key);
      refreshPressVisual();
      return true;
    }

    const raycaster = new THREE.Raycaster();
    const pointerNdc = new THREE.Vector2();
    const clickTargets = CLICKABLE_ROOTS.map((name) => nodes[name]);

    function hitButtonName(clientX, clientY) {
      const rect = domEl.getBoundingClientRect();
      if (!rect.width || !rect.height) return null;
      pointerNdc.x = ((clientX - rect.left) / rect.width) * 2 - 1;
      pointerNdc.y = -((clientY - rect.top) / rect.height) * 2 + 1;
      raycaster.setFromCamera(pointerNdc, camera);
      const hits = raycaster.intersectObjects(clickTargets, true);
      if (!hits.length) return null;
      const hit = hits[0];
      let obj = hit.object;
      while (obj && !NODE_TO_BUTTON[obj.name] && obj.name !== NODE.dpad) obj = obj.parent;
      if (!obj) return null;
      if (obj.name !== NODE.dpad) return NODE_TO_BUTTON[obj.name];
      const dpadRig = rigs.get(NODE.dpad);
      tiltGroup.updateMatrixWorld(true);
      const center = dpadRig.node.localToWorld(dpadRig.centerLocal.clone());
      const dx = hit.point.x - center.x;
      const dy = hit.point.y - center.y;
      if (Math.abs(dx) >= Math.abs(dy)) return dx >= 0 ? 'right' : 'left';
      return dy >= 0 ? 'up' : 'down';
    }

    onPointerDown = (e) => {
      if (insert) return;
      if (e.pointerType === 'mouse' && e.button !== 0) return;
      if (activePointer) return;
      const name = hitButtonName(e.clientX, e.clientY);
      if (!name) return;
      activePointer = { pointerId: e.pointerId, name };
      controls.enabled = false;
      e.stopImmediatePropagation();
      e.preventDefault();
      try { domEl.setPointerCapture(e.pointerId); } catch { /* ignore */ }
      domEl.style.cursor = 'pointer';
      notifyUserInput(DEFAULT_INPUT_HOLD_MS);
      pressVisual(name, true);
      if (typeof cb.onButtonDown === 'function') cb.onButtonDown(name);
    };

    function releaseActive(e) {
      if (!activePointer) return;
      if (e && e.pointerId !== undefined && e.pointerId !== activePointer.pointerId) return;
      const { pointerId, name } = activePointer;
      activePointer = null;
      controls.enabled = !insert;
      try { if (domEl.hasPointerCapture(pointerId)) domEl.releasePointerCapture(pointerId); } catch { /* ignore */ }
      pressVisual(name, false);
      if (typeof cb.onButtonUp === 'function') cb.onButtonUp(name);
    }

    onPointerRelease = (e) => releaseActive(e);
    onLostPointerCapture = (e) => releaseActive(e);

    onPointerMove = (e) => {
      if (activePointer || e.pointerType === 'touch') return;
      if (e.buttons !== 0) {
        domEl.style.cursor = 'grabbing';
        return;
      }
      domEl.style.cursor = hitButtonName(e.clientX, e.clientY) ? 'pointer' : 'grab';
    };

    onPointerLeave = () => {
      if (!activePointer && domEl.style.cursor !== 'grab') domEl.style.cursor = 'grab';
    };

    domEl.addEventListener('pointerdown', onPointerDown, true);
    domEl.addEventListener('pointermove', onPointerMove);
    domEl.addEventListener('pointerleave', onPointerLeave);
    domEl.addEventListener('lostpointercapture', onLostPointerCapture);
    window.addEventListener('pointerup', onPointerRelease, true);
    window.addEventListener('pointercancel', onPointerRelease, true);

    // Natural window-wide cursor tracking; attenuates as camera orbits away from front (+Z)
    // and stiffens smoothly upright whenever the user is actively interacting with the handheld.
    const canHover = window.matchMedia && window.matchMedia('(hover: hover)').matches;
    onControlsStart = () => { orbitDragging = true; };
    onControlsEnd = () => { orbitDragging = false; };
    controls.addEventListener('start', onControlsStart);
    controls.addEventListener('end', onControlsEnd);

    onGlobalPointerMove = (e) => {
      if (!canHover || e.pointerType === 'touch') return;
      const rect = domEl.getBoundingClientRect();
      const cx = rect.width > 0 ? rect.left + rect.width * 0.5 : window.innerWidth * 0.5;
      const cy = rect.height > 0 ? rect.top + rect.height * 0.5 : window.innerHeight * 0.5;
      pointerNormX = (e.clientX - cx) / Math.max(window.innerWidth * 0.5, 1);
      pointerNormY = (e.clientY - cy) / Math.max(window.innerHeight * 0.5, 1);
    };
    onGlobalPointerLeave = () => {
      pointerNormX = 0;
      pointerNormY = 0;
    };
    window.addEventListener('pointermove', onGlobalPointerMove, { passive: true });
    document.addEventListener('mouseleave', onGlobalPointerLeave);
    window.addEventListener('blur', onGlobalPointerLeave);

    function applyStageProjection(width, height) {
      if (!camera) return;
      const headroom = Math.min(STAGE_HEADROOM_PX, Math.max(0, height - 80));
      const viewHeight = Math.max(height - headroom, 1);
      const fovRad = 2 * Math.atan(Math.tan(THREE.MathUtils.degToRad(CAMERA_FOV) / 2) * (height / viewHeight));
      camera.fov = THREE.MathUtils.radToDeg(fovRad);
      camera.aspect = width / height;
      camera.setViewOffset(width, height, 0, -headroom / 2, width, height);
      camera.updateProjectionMatrix();
    }

    function resize() {
      if (cleanedUp || insert) return;
      const width = containerEl.clientWidth;
      const height = containerEl.clientHeight;
      if (!width || !height) return;
      renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
      renderer.setSize(width, height, false);
      applyStageProjection(width, height);
    }

    resizeObserver = new ResizeObserver(resize);
    resizeObserver.observe(containerEl);
    resize();

    function updateScreen() {
      if (cleanedUp || !canvasTexture) return;
      canvasTexture.needsUpdate = true;
    }

    // -----------------------------------------------------------------------
    // Cartridge insertion timeline (card launch -> console whip -> drop into slot)
    // -----------------------------------------------------------------------
    const tmpVecA = new THREE.Vector3();
    const tmpTarget = new THREE.Vector3();
    const tmpQuat = new THREE.Quaternion();
    const AXIS_Y = new THREE.Vector3(0, 1, 0);
    const LABEL_TO_FRONT = new THREE.Quaternion().setFromAxisAngle(AXIS_Y, Math.PI);

    function snapControlsToHero() {
      if (!controls || !camera) return;
      const damping = controls.enableDamping;
      controls.enableDamping = false;
      // First update flushes any residual OrbitControls damping delta.
      controls.target.copy(HERO_TARGET);
      camera.position.copy(HERO_CAMERA);
      controls.update();
      controls.target.copy(HERO_TARGET);
      camera.position.copy(HERO_CAMERA);
      controls.update();
      controls.enableDamping = damping;
      controls.update();
    }

    function getCartObject(cartId) {
      const cached = cartCache.get(cartId);
      if (cached) return Promise.resolve(cached);
      let pending = cartPending.get(cartId);
      if (!pending) {
        pending = createCartridgeObject(cartId)
          .then((obj) => {
            cartPending.delete(cartId);
            if (cleanedUp) {
              try { obj.dispose(); } catch { /* ignore */ }
            } else {
              cartCache.set(cartId, obj);
            }
            return obj;
          })
          .catch((err) => {
            cartPending.delete(cartId);
            throw err;
          });
        cartPending.set(cartId, pending);
      }
      return pending;
    }

    async function preloadCartridges(ids) {
      if (!Array.isArray(ids) || !ids.length) return;
      try { await preloadCartridgeModel(); } catch { return; }
      for (const id of ids) {
        if (cleanedUp) return;
        if (cartCache.has(id) || cartPending.has(id)) continue;
        try { await getCartObject(id); } catch { /* ignore */ }
        await new Promise((resolve) => setTimeout(resolve, 0));
      }
    }

    function restoreAfterInsert(a) {
      if (!a) return;
      const s = a.savedStyle;
      domEl.style.position = s.position;
      domEl.style.left = s.left;
      domEl.style.top = s.top;
      domEl.style.width = s.width;
      domEl.style.height = s.height;
      domEl.style.zIndex = s.zIndex;
      domEl.style.pointerEvents = s.pointerEvents;
      domEl.style.filter = s.filter;
      domEl.style.cursor = 'grab';
      if (camera) {
        camera.clearViewOffset();
        camera.fov = CAMERA_FOV;
        camera.zoom = 1;
      }
      if (tiltGroup) {
        tiltGroup.rotation.set(0, 0, 0);
        tiltGroup.position.y = 0;
      }
      curYaw = 0;
      curPitch = 0;
      targetYaw = 0;
      targetPitch = 0;
      orbitDragging = false;
      resize();
      snapControlsToHero();
      if (controls) controls.enabled = !activePointer;
    }

    function ensureCartHolder() {
      if (!cartHolder) {
        cartHolder = new THREE.Group();
        cartHolder.name = 'CartridgeFly';
        scene.add(cartHolder);
      }
      return cartHolder;
    }

    function detachInsertedCart() {
      if (!cartHolder) return;
      if (cartHolder.parent && cartHolder.parent !== scene) cartHolder.parent.remove(cartHolder);
      if (cartHolder.parent !== scene) scene.add(cartHolder);
    }

    function mountSeatedCartObject(cartId, cartObj) {
      if (cleanedUp || !tiltGroup || !cartObj) return;
      ensureCartHolder();
      if (cartPivot && cartPivot !== cartObj.group) cartHolder.remove(cartPivot);
      cartPivot = cartObj.group;
      if (cartObj.group.parent !== cartHolder) cartHolder.add(cartObj.group);
      if (cartHolder.parent && cartHolder.parent !== tiltGroup) cartHolder.parent.remove(cartHolder);
      if (cartHolder.parent !== tiltGroup) tiltGroup.add(cartHolder);
      cartHolder.visible = true;
      cartHolder.position.set(0, SEATED_Y, SLOT_Z);
      cartHolder.quaternion.identity();
      cartHolder.scale.set(CART_SCALE_X, CART_SCALE_Y, CART_SCALE_Z);
      seatedCartId = cartId;
      if (bayAssembly) bayAssembly.setDustCoverOpen(1);
    }

    function finishInsert(a) {
      if (insert === a) insert = null;
      pendingInsertCartId = null;
      restoreAfterInsert(a);
      if (cartHolder) {
        cartHolder.visible = true;
        cartHolder.position.set(0, SEATED_Y, SLOT_Z);
        cartHolder.quaternion.identity();
        cartHolder.scale.set(CART_SCALE_X, CART_SCALE_Y, CART_SCALE_Z);
        if (tiltGroup && cartHolder.parent !== tiltGroup) {
          if (cartHolder.parent) cartHolder.parent.remove(cartHolder);
          tiltGroup.add(cartHolder);
        }
      }
      if (a && a.cartId) seatedCartId = a.cartId;
      if (bayAssembly) bayAssembly.setDustCoverOpen(1);
    }

    function cancelInsert() {
      insertToken++;
      pendingInsertCartId = null;
      if (!insert) return;
      const a = insert;
      insert = null;
      if (cartHolder) cartHolder.visible = false;
      restoreAfterInsert(a);
      if (bayAssembly) bayAssembly.setDustCoverOpen(seatedCartId ? 1 : 0);
    }

    function setSeatedCartridge(cartId) {
      if (cleanedUp || !scene || !tiltGroup) return Promise.resolve(false);
      if (!cartId) {
        cancelInsert();
        seatedCartId = null;
        if (cartHolder) cartHolder.visible = false;
        if (bayAssembly) bayAssembly.setDustCoverOpen(0);
        return Promise.resolve(true);
      }
      const id = String(cartId);
      if (!VALID_CART_IDS.has(id)) {
        console.warn(`[modretro] unknown cartridge id: ${id}`);
        return Promise.resolve(false);
      }
      // If this exact cartridge is already mid-insert animation (or loading for insert), let it finish!
      if ((insert && insert.cartId === id) || pendingInsertCartId === id) {
        seatedCartId = id;
        return Promise.resolve(true);
      }
      // Cancel any in-flight insert animation for a different cartridge.
      if (insert || pendingInsertCartId) {
        cancelInsert();
      }
      const token = ++insertToken;
      seatedCartId = id;
      const cached = cartCache.get(id);
      if (cached) {
        mountSeatedCartObject(id, cached);
        return Promise.resolve(true);
      }
      if (cartHolder) cartHolder.visible = false;
      if (bayAssembly) bayAssembly.setDustCoverOpen(0);
      return getCartObject(id)
        .then((cartObj) => {
          if (token !== insertToken || cleanedUp) return false;
          mountSeatedCartObject(id, cartObj);
          return true;
        })
        .catch((err) => {
          if (token === insertToken) {
            seatedCartId = null;
            if (bayAssembly) bayAssembly.setDustCoverOpen(0);
          }
          console.warn('[modretro] failed to seat cartridge:', err && err.message ? err.message : err);
          return false;
        });
    }

    function getSeatedCartridge() {
      return seatedCartId;
    }

    function beginInsert(token, cartId, cartObj, options) {
      if (cleanedUp || !scene || !camera || !controls) return;
      if (insert) {
        const prev = insert;
        insert = null;
        if (cartHolder) cartHolder.visible = false;
        restoreAfterInsert(prev);
      }
      const W = Math.max(window.innerWidth || 0, 1);
      const H = Math.max(window.innerHeight || 0, 1);
      const stageRect = containerEl.getBoundingClientRect();
      if (!stageRect.width || !stageRect.height) return;

      ensureCartHolder();
      detachInsertedCart();
      if (cartPivot && cartPivot !== cartObj.group) cartHolder.remove(cartPivot);
      cartPivot = cartObj.group;
      if (cartObj.group.parent !== cartHolder) cartHolder.add(cartObj.group);
      cartHolder.visible = false;
      cartHolder.position.set(0, 0, 0);
      cartHolder.quaternion.identity();
      cartHolder.scale.setScalar(1);
      seatedCartId = cartId;
      if (bayAssembly) bayAssembly.setDustCoverOpen(0);

      if (activePointer) releaseActive();
      orbitDragging = false;
      controls.enabled = false;

      const savedStyle = {
        position: domEl.style.position,
        left: domEl.style.left,
        top: domEl.style.top,
        width: domEl.style.width,
        height: domEl.style.height,
        zIndex: domEl.style.zIndex,
        pointerEvents: domEl.style.pointerEvents,
        filter: domEl.style.filter,
      };
      domEl.style.position = 'fixed';
      domEl.style.left = '0px';
      domEl.style.top = '0px';
      domEl.style.width = `${W}px`;
      domEl.style.height = `${H}px`;
      domEl.style.zIndex = '60';
      domEl.style.pointerEvents = 'none';
      domEl.style.filter = 'none';

      // Render the full viewport while keeping the Chromatic exactly where the
      // stage-sized canvas normally draws it (same pixel scale, same screen rect).
      const stageCx = stageRect.left + stageRect.width / 2;
      const stageCy = stageRect.top + stageRect.height / 2;
      const headroom = Math.min(STAGE_HEADROOM_PX, Math.max(0, stageRect.height - 80));
      const viewHeight = Math.max(stageRect.height - headroom, 1);
      const fovFullRad = 2 * Math.atan(Math.tan(THREE.MathUtils.degToRad(CAMERA_FOV) / 2) * (H / viewHeight));
      camera.fov = THREE.MathUtils.radToDeg(fovFullRad);
      camera.aspect = W / H;
      camera.setViewOffset(W, H, W / 2 - stageCx, H / 2 - stageCy - headroom / 2, W, H);
      camera.updateProjectionMatrix();
      renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
      renderer.setSize(W, H, false);

      let rect = options && options.fromRect;
      if (!rect || !(rect.width > 0) || !(rect.height > 0)) {
        rect = { left: stageRect.left - 60, top: stageCy - 80, width: 140, height: 170 };
      }

      insert = {
        token,
        cartId,
        start: performance.now(),
        W,
        H,
        stageCx,
        stageCy,
        tanHalf: Math.tan(fovFullRad / 2),
        savedStyle,
        startCamPos: camera.position.clone(),
        startTarget: controls.target.clone(),
        startYaw: curYaw,
        startPitch: curPitch,
        rect: { left: rect.left, top: rect.top, width: rect.width, height: rect.height },
      };
    }

    async function playCartridgeInsert(cartId, options = {}) {
      if (cleanedUp || !scene || !camera || !controls) return;
      const id = String(cartId || '');
      if (!VALID_CART_IDS.has(id)) return;
      const token = ++insertToken;
      pendingInsertCartId = id;
      seatedCartId = id;
      if (insert) {
        const prev = insert;
        insert = null;
        if (cartHolder) cartHolder.visible = false;
        restoreAfterInsert(prev);
      }
      if (cartHolder) cartHolder.visible = false;
      if (bayAssembly) bayAssembly.setDustCoverOpen(0);
      let cartObj = cartCache.get(id);
      if (!cartObj) {
        try {
          cartObj = await getCartObject(id);
        } catch (err) {
          if (token === insertToken) {
            pendingInsertCartId = null;
            seatedCartId = null;
          }
          console.warn('[modretro] cartridge art unavailable:', err && err.message ? err.message : err);
          return;
        }
        if (token !== insertToken || cleanedUp) return;
      }
      if (token !== insertToken || cleanedUp) return;
      pendingInsertCartId = null;
      try {
        beginInsert(token, id, cartObj, options);
      } catch (err) {
        console.warn('[modretro] cartridge animation skipped:', err && err.message ? err.message : err);
        cancelInsert();
      }
    }

    function updateInsert(now) {
      const a = insert;
      if (!a) return;
      const t = (now - a.start) / 1000;

      // Console whip: camera + cursor tilt return to the hero front view.
      const tW = clamp01(t / INSERT_WHIP_END);
      const eW = easeOutCubic(tW);
      tmpTarget.lerpVectors(a.startTarget, HERO_TARGET, eW);
      camera.position.lerpVectors(a.startCamPos, HERO_CAMERA, eW);
      if (tW < 1) {
        const punch = Math.sin(Math.PI * tW) * (1 - tW) * 0.12;
        tmpVecA.copy(camera.position).sub(tmpTarget);
        const len = tmpVecA.length();
        if (len > 1e-4) camera.position.addScaledVector(tmpVecA.multiplyScalar(1 / len), -punch);
      }
      camera.lookAt(tmpTarget);
      camera.updateMatrixWorld(true);

      if (tiltGroup) {
        if (tW < 1) {
          const residual = 1 - easeOutBack(tW, 1.5);
          const pulse = Math.sin(Math.PI * Math.min(1, tW * 1.12)) * (1 - tW);
          const yaw = a.startYaw * residual + 0.16 * pulse;
          const pitch = a.startPitch * residual + 0.05 * pulse;
          curYaw = yaw;
          curPitch = pitch;
          tiltGroup.rotation.set(pitch, yaw, 0);
        } else {
          curYaw = 0;
          curPitch = 0;
          tiltGroup.rotation.set(0, 0, 0);
        }
        const tSeat = clamp01((t - INSERT_SEAT_START) / 0.5);
        const thunk = tSeat > 0 && tSeat < 1 ? Math.sin(Math.PI * tSeat) * (1 - 0.55 * tSeat) : 0;
        tiltGroup.position.y = -0.022 * thunk;
      }

      if (cartHolder) {
        if (t < INSERT_FLY_END) {
          // Phase 1: launch from the clicked card's screen rect, enlarge moderately and exit out the top.
          cartHolder.visible = true;
          const tA = clamp01(t / INSERT_FLY_END);
          const cardCx = a.rect.left + a.rect.width / 2;
          const cardCy = a.rect.top + a.rect.height / 2;
          const rise = Math.pow(tA, 2.2);
          const anchorX = cardCx + (a.stageCx - cardCx) * 0.10 * rise;
          const anchorY = cardCy + (-0.28 * a.H - cardCy) * rise;
          const ndcX = (anchorX / a.W) * 2 - 1;
          const ndcY = -(anchorY / a.H) * 2 + 1;
          tmpVecA.set(ndcX, ndcY, 0.5).unproject(camera);
          tmpVecA.sub(camera.position).normalize();
          const d = FLY_START_DIST;
          cartHolder.position.copy(camera.position).addScaledVector(tmpVecA, d);
          const growth = 1 + FLY_GROWTH * tA;
          const worldH = (a.rect.height * CARD_ART_FILL / a.H) * growth * 2 * d * a.tanHalf;
          cartHolder.scale.setScalar(worldH);
          const roll = 0.12 * Math.sin(tA * Math.PI * 1.1);
          cartHolder.quaternion.copy(camera.quaternion).multiply(CARD_VIEW_OFFSET).multiply(LABEL_TO_FRONT).multiply(tmpQuat.setFromAxisAngle(AXIS_Z, roll));
          if (bayAssembly) bayAssembly.setDustCoverOpen(0);
        } else if (t < INSERT_SEAT_END) {
          // Phase 2/3: drop straight down from off-screen above, vertically aligned with the
          // top-back slot (x=0, yaw/roll=0, label facing rear), pushing open the dust-cover flap.
          cartHolder.visible = true;
          let y;
          if (t < INSERT_SEAT_START) {
            const tB = clamp01((t - INSERT_FLY_END) / (INSERT_SEAT_START - INSERT_FLY_END));
            const eB = 1 - Math.pow(1 - tB, 3);
            y = DESCENT_START_Y + (MOUTH_Y - DESCENT_START_Y) * eB;
            const bounce = clamp01((tB - 0.84) / 0.16);
            y -= 0.055 * Math.sin(bounce * Math.PI);
          } else {
            const tC = clamp01((t - INSERT_SEAT_START) / (INSERT_SEAT_END - INSERT_SEAT_START));
            const eC = easeOutBack(tC, 1.45);
            y = MOUTH_Y + (SEATED_Y - MOUTH_Y) * eC;
          }
          cartHolder.position.set(0, y, SLOT_Z);
          cartHolder.quaternion.identity();
          cartHolder.scale.set(CART_SCALE_X, CART_SCALE_Y, CART_SCALE_Z);
          if (bayAssembly) {
            const cartBottomY = y - 0.5 * CART_SCALE_Y;
            bayAssembly.setDustCoverOpen(clamp01((0.995 - cartBottomY) / 0.165));
          }
        } else {
          // Phase 4: the cartridge stays visibly seated in the slot.
          cartHolder.visible = true;
          cartHolder.position.set(0, SEATED_Y, SLOT_Z);
          cartHolder.quaternion.identity();
          cartHolder.scale.set(CART_SCALE_X, CART_SCALE_Y, CART_SCALE_Z);
          if (bayAssembly) bayAssembly.setDustCoverOpen(1);
        }
      }

      if (t >= INSERT_TOTAL) finishInsert(a);
    }

    function resetCamera() {
      if (cleanedUp) return;
      if (insert) finishInsert(insert);
      targetYaw = 0;
      targetPitch = 0;
      curYaw = 0;
      curPitch = 0;
      if (tiltGroup) {
        tiltGroup.rotation.set(0, 0, 0);
        tiltGroup.position.y = 0;
      }
      snapControlsToHero();
      if (controls) controls.enabled = !activePointer;
    }

    function setSigning(isSigning) {
      signing = Boolean(isSigning);
      if (!signing && signingLight) signingLight.intensity = 0;
    }

    const camDirTmp = new THREE.Vector3();
    renderer.setAnimationLoop(() => {
      if (cleanedUp) return;
      const now = performance.now();
      if (insert) {
        updateInsert(now);
      } else {
        controls.update();
      }
      if (tiltGroup && !insert) {
        const inUse = activeUse || now < activeUseUntil || pressed.size > 0 || activePointer !== null || signing || orbitDragging;
        let damping = IDLE_DAMPING;
        if (inUse) {
          targetYaw = 0;
          targetPitch = 0;
          damping = STIFF_DAMPING;
        } else {
          camDirTmp.copy(camera.position).sub(controls.target);
          const dist = camDirTmp.length();
          const frontAlign = dist > 1e-5 ? Math.max(0, camDirTmp.z / dist) : 1;
          targetYaw = frontAlign * MAX_CURSOR_YAW * Math.tanh(pointerNormX * CURSOR_STIFFNESS);
          targetPitch = frontAlign * MAX_CURSOR_PITCH * Math.tanh(pointerNormY * CURSOR_STIFFNESS);
        }
        curYaw += (targetYaw - curYaw) * damping;
        curPitch += (targetPitch - curPitch) * damping;
        tiltGroup.rotation.y = curYaw;
        tiltGroup.rotation.x = curPitch;
      }
      if (signingLight) {
        const target = signing ? 0.65 + 0.35 * Math.sin(now * 0.009) : 0;
        signingLight.intensity += (target - signingLight.intensity) * 0.25;
      }
      renderer.render(scene, camera);
    });

    // Warm the cartridge GLB in the background so the first click animates instantly.
    preloadCartridgeModel().catch(() => {});

    return {
      updateScreen,
      resetCamera,
      setSigning,
      pressVisual,
      playCartridgeInsert,
      preloadCartridges,
      isInsertAnimating: () => Boolean(insert),
      setSeatedCartridge,
      getSeatedCartridge,
      setActiveUse,
      notifyUserInput,
      destroy: cleanup,
    };
  } catch (err) {
    cleanup();
    throw err;
  }
}
