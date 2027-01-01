import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';
import { preloadCartridgeModel, createCartridgeObject } from './cartridge_art.js?v=5';

// Single official ModRetro Chromatic "Cloud" colorway (satin white magnesium + lavender-violet A/B + charcoal controls)
const SHELL_WHITE = '#F5F6F9';
const BTN_VIOLET = '#8662C0';
const BTN_CHARCOAL = '#34373D';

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
// Cursor follow: smooth tanh saturation approaches +/-45 deg without a hard stop
const MAX_CURSOR_TILT = Math.PI / 4;
const CURSOR_STIFFNESS = 0.85;
const CURSOR_DAMPING = 0.08;

const AXIS_X = new THREE.Vector3(1, 0, 0);
const AXIS_Y = new THREE.Vector3(0, 1, 0);
const AXIS_Z = new THREE.Vector3(0, 0, 1);
const AXIS_NEG_Z = new THREE.Vector3(0, 0, -1);

const PRESS_TINT = 0.78;
const DPAD_PRESS_TINT = 0.84;

// Cartridge-insertion timeline (seconds). The 3D cartridge is normalized to height 1 by
// cartridge_art.js; these values place it at the Chromatic's top-back slot.
const CART_HEIGHT = 0.94;
const SLOT_Z = -0.12;
const DESCENT_START_Y = 2.85;
const MOUTH_Y = 1.56;
const SEATED_Y = 0.55;
const CARD_ART_FILL = 0.725;
// Extra canvas space above the normal Chromatic view so the inserted cartridge can protrude
// above the console's top edge without being clipped by the stage box.
const STAGE_HEADROOM_PX = 80;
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
  g.font = '700 28px "Space Grotesk", sans-serif';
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
  g.font = '700 35px "Space Grotesk", sans-serif';
  g.textAlign = 'left';
  g.textBaseline = 'middle';
  const title = 'CHROMATIC';
  let tx = leftX;
  for (const ch of title) {
    g.fillText(ch, tx, barY);
    tx += g.measureText(ch).width + 2.8;
  }
  g.font = '600 13px "Space Grotesk", sans-serif';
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
  g.font = '700 24px "Space Grotesk", sans-serif';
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
  g.font = '700 18px "Space Grotesk", sans-serif';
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

  // Cartridge slot cover housing: dark seams around the white bezel and the window opening,
  // plus a contact shadow cast by the slot lip onto the visible cartridge edge.
  const slotOuter = { x0: -0.475, x1: 0.475, y0: 0.055, y1: 1.05, r: 0.05 };
  const slotHole = { x0: -0.371, x1: 0.371, y0: 0.785, y1: 1.005, r: 0.02 };
  const roundRect = (r, inset = 0) => {
    const x0 = r.x0 + inset, x1 = r.x1 - inset, y0 = r.y0 + inset, y1 = r.y1 - inset, rr = Math.max(0.005, r.r - inset);
    g.beginPath();
    g.moveTo(mx(x0 + rr), my(y1));
    g.arcTo(mx(x1), my(y1), mx(x1), my(y1 - rr), u(rr));
    g.lineTo(mx(x1), my(y0 + rr));
    g.arcTo(mx(x1), my(y0), mx(x1 - rr), my(y0), u(rr));
    g.lineTo(mx(x0 + rr), my(y0));
    g.arcTo(mx(x0), my(y0), mx(x0), my(y0 + rr), u(rr));
    g.lineTo(mx(x0), my(y1 - rr));
    g.arcTo(mx(x0), my(y1), mx(x0 + rr), my(y1), u(rr));
    g.closePath();
  };
  // Window opening rim shadow (the cover itself blends into the white shell; only the slot bezel
  // and its inner reveal are dark).
  g.strokeStyle = 'rgba(14,16,22,0.72)';
  g.lineWidth = u(0.008);
  roundRect(slotHole, 0); g.stroke();
  g.strokeStyle = 'rgba(255,255,255,0.35)';
  g.lineWidth = u(0.002);
  roundRect(slotHole, -0.007); g.stroke();
  // Contact shadow from the slot lip onto the cartridge's visible bottom edge.
  const lipShadow = g.createLinearGradient(0, my(slotHole.y0), 0, my(slotHole.y0 + 0.085));
  lipShadow.addColorStop(0, 'rgba(10,12,18,0.62)');
  lipShadow.addColorStop(0.5, 'rgba(10,12,18,0.22)');
  lipShadow.addColorStop(1, 'rgba(10,12,18,0)');
  g.fillStyle = lipShadow;
  g.fillRect(mx(slotHole.x0 + 0.006), my(slotHole.y0 + 0.085), u(slotHole.x1 - slotHole.x0 - 0.012), u(0.085));
  // Inner side shadows along window edges.
  const sideShadowL = g.createLinearGradient(mx(slotHole.x0), 0, mx(slotHole.x0 + 0.03), 0);
  sideShadowL.addColorStop(0, 'rgba(10,12,18,0.5)'); sideShadowL.addColorStop(1, 'rgba(10,12,18,0)');
  g.fillStyle = sideShadowL;
  g.fillRect(mx(slotHole.x0 + 0.004), my(slotHole.y1 - 0.005), u(0.03), u(slotHole.y1 - slotHole.y0 - 0.01));
  const sideShadowR = g.createLinearGradient(mx(slotHole.x1), 0, mx(slotHole.x1 - 0.03), 0);
  sideShadowR.addColorStop(0, 'rgba(10,12,18,0.5)'); sideShadowR.addColorStop(1, 'rgba(10,12,18,0)');
  g.fillStyle = sideShadowR;
  g.fillRect(mx(slotHole.x1 - 0.034), my(slotHole.y1 - 0.005), u(0.03), u(slotHole.y1 - slotHole.y0 - 0.01));

  // Battery cover panel seam (lower back).
  const bx0 = -0.43, bx1 = 0.43, by0 = -0.84, by1 = -0.06;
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

  // Cover pull notch along the bottom edge.
  g.fillStyle = 'rgba(26,30,40,0.42)';
  g.beginPath();
  g.arc(mx(0), my(by0), u(0.045), 0, Math.PI);
  g.fill();

  // Recessed screw wells (dark rings + Phillips cross) — aligns with the shell's screw posts.
  const screw = (x, y) => {
    g.fillStyle = 'rgba(20,23,32,0.88)';
    g.beginPath(); g.arc(mx(x), my(y), u(0.027), 0, Math.PI * 2); g.fill();
    g.fillStyle = 'rgba(120,126,140,0.55)';
    g.beginPath(); g.arc(mx(x), my(y), u(0.017), 0, Math.PI * 2); g.fill();
    g.strokeStyle = 'rgba(14,16,22,0.95)';
    g.lineWidth = u(0.006);
    g.beginPath();
    g.moveTo(mx(x - 0.011), my(y)); g.lineTo(mx(x + 0.011), my(y));
    g.moveTo(mx(x), my(y - 0.011)); g.lineTo(mx(x), my(y + 0.011));
    g.stroke();
  };
  screw(-0.437, -0.735);
  screw(0.437, -0.735);
  screw(-0.437, 0.315);
  screw(0.437, 0.315);

  // Bottom-edge recess: USB-C port slot + two small rubber pads.
  g.fillStyle = 'rgba(18,20,28,0.85)';
  rr(g, mx(-0.095), my(-0.975), u(0.19), u(0.036), u(0.018));
  g.fill();
  g.fillStyle = 'rgba(20,22,30,0.55)';
  g.fillRect(mx(-0.30), my(-0.985), u(0.055), u(0.014));
  g.fillRect(mx(0.245), my(-0.985), u(0.055), u(0.014));

  // Subtle embossed wordmark on the battery door.
  g.fillStyle = 'rgba(28,32,42,0.20)';
  g.font = '700 30px "Space Grotesk", sans-serif';
  g.textAlign = 'center';
  g.textBaseline = 'middle';
  g.fillText('M O D R E T R O', mx(0), my(-0.60));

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
  mesh.position.set(0, 0, -0.2186);
  return mesh;
}

/**
 * White cartridge-slot cover bezel on the Chromatic back: wraps the cartridge opening on all four
 * sides and covers the lower ~3/4 of the cartridge's back face, leaving the top quarter visible
 * through a recessed window (matching the physical cartridge slot).
 */
function buildCartridgeSlotCoverMesh() {
  const shape = new THREE.Shape();
  const addRoundRect = (path, x0, y0, x1, y1, r) => {
    path.moveTo(x0 + r, y0);
    path.lineTo(x1 - r, y0);
    path.quadraticCurveTo(x1, y0, x1, y0 + r);
    path.lineTo(x1, y1 - r);
    path.quadraticCurveTo(x1, y1, x1 - r, y1);
    path.lineTo(x0 + r, y1);
    path.quadraticCurveTo(x0, y1, x0, y1 - r);
    path.lineTo(x0, y0 + r);
    path.quadraticCurveTo(x0, y0, x0 + r, y0);
    path.closePath();
  };
  addRoundRect(shape, -0.475, 0.055, 0.475, 1.05, 0.05);
  const hole = new THREE.Path();
  addRoundRect(hole, -0.371, 0.785, 0.371, 1.005, 0.02);
  shape.holes.push(hole);

  const geo = new THREE.ShapeGeometry(shape, 24);
  const mat = new THREE.MeshStandardMaterial({
    color: SHELL_WHITE,
    roughness: 0.34,
    metalness: 0.05,
    envMapIntensity: 0.95,
    side: THREE.DoubleSide,
    polygonOffset: true,
    polygonOffsetFactor: -1,
  });
  // Blend lighting with the surrounding shell (no heavy specular edge).
  mat.envMapIntensity = 0.9;
  const mesh = new THREE.Mesh(geo, mat);
  mesh.name = 'ModRetroCartridgeSlotCover';
  mesh.position.set(0, 0, -0.2172);
  return mesh;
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
  let targetYaw = 0;
  let targetPitch = 0;
  let curYaw = 0;
  let curPitch = 0;
  let signing = false;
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

    // Apply single official ModRetro Chromatic Cloud (White + Violet) colorway
    tuneNodeMaterials(nodes[NODE.shell], standardParams(SHELL_WHITE, 0.34, 0.05, 0.95));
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
    // White cartridge-slot cover bezel: covers ~3/4 of cartridge back and frames it on all 4 sides
    modelRoot.add(buildCartridgeSlotCoverMesh());
    // Back shell details: battery cover seam, screws, cartridge bay shadow and ports
    modelRoot.add(buildBackDecalMesh());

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

    function pressVisual(name, down) {
      const key = String(name || '').toLowerCase();
      if (!BUTTON_NAMES.has(key)) return false;
      const want = Boolean(down);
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

    // Soft cursor tracking (max +/-45 deg via tanh); locks straight forward when hovered over the handheld
    const handheldLocalBox = localBoundingBox(nodes[NODE.shell]);
    const shellInvWorld = new THREE.Matrix4();
    const localRay = new THREE.Ray();
    const hoverNdc = new THREE.Vector2();
    const hoverRaycaster = new THREE.Raycaster();

    function isHoveringHandheld(clientX, clientY) {
      if (handheldLocalBox.isEmpty()) return false;
      const rect = domEl.getBoundingClientRect();
      if (!rect.width || !rect.height) return false;
      if (clientX < rect.left || clientX > rect.right || clientY < rect.top || clientY > rect.bottom) return false;
      hoverNdc.x = ((clientX - rect.left) / rect.width) * 2 - 1;
      hoverNdc.y = -((clientY - rect.top) / rect.height) * 2 + 1;
      hoverRaycaster.setFromCamera(hoverNdc, camera);
      tiltGroup.updateMatrixWorld(true);
      shellInvWorld.copy(nodes[NODE.shell].matrixWorld).invert();
      localRay.copy(hoverRaycaster.ray).applyMatrix4(shellInvWorld);
      return localRay.intersectsBox(handheldLocalBox);
    }

    const canHover = window.matchMedia && window.matchMedia('(hover: hover)').matches;
    onControlsStart = () => { orbitDragging = true; };
    onControlsEnd = () => { orbitDragging = false; };
    controls.addEventListener('start', onControlsStart);
    controls.addEventListener('end', onControlsEnd);

    onGlobalPointerMove = (e) => {
      if (insert || !canHover || e.pointerType === 'touch' || orbitDragging) return;
      if (isHoveringHandheld(e.clientX, e.clientY)) {
        targetYaw = 0;
        targetPitch = 0;
        return;
      }
      const rect = domEl.getBoundingClientRect();
      const cx = rect.left + rect.width * 0.5;
      const cy = rect.top + rect.height * 0.5;
      const nx = (e.clientX - cx) / Math.max(window.innerWidth * 0.5, 1);
      const ny = (e.clientY - cy) / Math.max(window.innerHeight * 0.5, 1);
      targetYaw = MAX_CURSOR_TILT * Math.tanh(nx * CURSOR_STIFFNESS);
      targetPitch = MAX_CURSOR_TILT * Math.tanh(ny * CURSOR_STIFFNESS);
    };
    onGlobalPointerLeave = () => {
      targetYaw = 0;
      targetPitch = 0;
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

    function detachInsertedCart() {
      if (!cartHolder) return;
      if (cartHolder.parent && cartHolder.parent !== scene) cartHolder.parent.remove(cartHolder);
      if (cartHolder.parent !== scene) scene.add(cartHolder);
    }

    function finishInsert(a) {
      if (insert === a) insert = null;
      restoreAfterInsert(a);
      if (cartHolder) {
        // Leave the cartridge visibly seated, parented to the console so it follows orbit/tilt.
        cartHolder.visible = true;
        cartHolder.position.set(0, SEATED_Y, SLOT_Z);
        cartHolder.quaternion.identity();
        cartHolder.scale.setScalar(CART_HEIGHT);
        if (tiltGroup) tiltGroup.add(cartHolder);
      }
    }

    function cancelInsert() {
      insertToken++;
      if (!insert) return;
      const a = insert;
      insert = null;
      if (cartHolder) cartHolder.visible = false;
      restoreAfterInsert(a);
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

      if (!cartHolder) {
        cartHolder = new THREE.Group();
        cartHolder.name = 'CartridgeFly';
        scene.add(cartHolder);
      }
      detachInsertedCart();
      if (cartPivot && cartPivot !== cartObj.group) cartHolder.remove(cartPivot);
      cartPivot = cartObj.group;
      if (cartObj.group.parent !== cartHolder) cartHolder.add(cartObj.group);
      cartHolder.visible = false;
      cartHolder.position.set(0, 0, 0);
      cartHolder.quaternion.identity();
      cartHolder.scale.setScalar(1);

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
      const token = ++insertToken;
      if (insert) {
        const prev = insert;
        insert = null;
        if (cartHolder) cartHolder.visible = false;
        restoreAfterInsert(prev);
      }
      let cartObj = cartCache.get(cartId);
      if (!cartObj) {
        try {
          cartObj = await getCartObject(cartId);
        } catch (err) {
          console.warn('[modretro] cartridge art unavailable:', err && err.message ? err.message : err);
          return;
        }
        if (token !== insertToken || cleanedUp) return;
      }
      if (token !== insertToken || cleanedUp) return;
      try {
        beginInsert(token, cartId, cartObj, options);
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
        } else if (t < INSERT_SEAT_END) {
          // Phase 2/3: drop straight down from off-screen above, vertically aligned with the
          // top-back slot (x=0, yaw/roll=0, label facing front), then seat with a small bounce.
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
            const eC = easeOutBack(tC, 1.6);
            y = MOUTH_Y + (SEATED_Y - MOUTH_Y) * eC;
          }
          cartHolder.position.set(0, y, SLOT_Z);
          cartHolder.quaternion.identity();
          cartHolder.scale.setScalar(CART_HEIGHT);
        } else {
          // Phase 4: the cartridge stays visibly seated in the slot.
          cartHolder.visible = true;
          cartHolder.position.set(0, SEATED_Y, SLOT_Z);
          cartHolder.quaternion.identity();
          cartHolder.scale.setScalar(CART_HEIGHT);
        }
      }

      if (t >= INSERT_TOTAL) finishInsert(a);
    }

    function resetCamera() {
      if (cleanedUp) return;
      if (insert) cancelInsert();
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

    renderer.setAnimationLoop(() => {
      if (cleanedUp) return;
      if (insert) {
        updateInsert(performance.now());
      } else {
        controls.update();
      }
      if (tiltGroup && !insert) {
        curYaw += (targetYaw - curYaw) * CURSOR_DAMPING;
        curPitch += (targetPitch - curPitch) * CURSOR_DAMPING;
        tiltGroup.rotation.y = curYaw;
        tiltGroup.rotation.x = curPitch;
      }
      if (signingLight) {
        const target = signing ? 0.65 + 0.35 * Math.sin(performance.now() * 0.009) : 0;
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
      destroy: cleanup,
    };
  } catch (err) {
    cleanup();
    throw err;
  }
}
