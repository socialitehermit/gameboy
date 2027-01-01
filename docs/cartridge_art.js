import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';

// Stylized 3D cartridge art rendered from assets/cartridge.glb (Karolina D, CC BY 4.0).
// One temporary offscreen WebGLRenderer paints all five shells, then is disposed immediately
// so only the center Chromatic keeps a live WebGL context.

const OUT_W = 440;
const OUT_H = 520;
const TEX_SIZE = 1024;

// Painted sticker region on the 1024x1024 baseColor texture (verified against the GLB UVs).
const STICKER = { x: 580, y: 90, w: 376, h: 308 };
const STICKER_INNER_W = 363;
const STICKER_INNER_H = 301;

const FONT_SANS = '"Space Grotesk", "Helvetica Neue", Arial, sans-serif';
const FONT_MONO = '"IBM Plex Mono", ui-monospace, Menlo, monospace';

function rr(g, x, y, w, h, r) {
  g.beginPath();
  g.moveTo(x + r, y);
  g.arcTo(x + w, y, x + w, y + h, r);
  g.arcTo(x + w, y + h, x, y + h, r);
  g.arcTo(x, y + h, x, y, r);
  g.arcTo(x, y, x + w, y, r);
  g.closePath();
}

function txt(g, str, x, y, font, color, align = 'left') {
  g.font = font;
  g.fillStyle = color;
  g.textAlign = align;
  g.textBaseline = 'alphabetic';
  g.fillText(str, x, y);
}

function drawSolanaMark(g, x, y, w, h, cols) {
  const bh = h * 0.26;
  const gap = h * 0.11;
  for (let i = 0; i < 3; i++) {
    const yy = y + i * (bh + gap);
    g.fillStyle = cols[i];
    g.beginPath();
    g.moveTo(x + w * 0.14, yy);
    g.lineTo(x + w, yy);
    g.lineTo(x + w * 0.86, yy + bh);
    g.lineTo(x, yy + bh);
    g.closePath();
    g.fill();
  }
}

function hazardBand(g, x, y, w, h, c1, c2, sw = 16) {
  g.save();
  g.beginPath();
  g.rect(x, y, w, h);
  g.clip();
  g.fillStyle = c2;
  g.fillRect(x, y, w, h);
  g.fillStyle = c1;
  for (let sx = x - h; sx < x + w + h; sx += sw * 2) {
    g.beginPath();
    g.moveTo(sx, y + h);
    g.lineTo(sx + sw, y + h);
    g.lineTo(sx + sw + h, y);
    g.lineTo(sx + h, y);
    g.closePath();
    g.fill();
  }
  g.restore();
}

function drawPixels(g, rows, x, y, s, color) {
  g.fillStyle = color;
  for (let r = 0; r < rows.length; r++) {
    const row = rows[r];
    for (let c = 0; c < row.length; c++) {
      if (row[c] === '1') g.fillRect(x + c * s, y + r * s, s, s);
    }
  }
}

// ---------------------------------------------------------------------------
// Sticker artwork (local coords 0..363 x 0..301, upright after the vertical flip)
// ---------------------------------------------------------------------------
function drawSticker(g, spec) {
  g.save();
  rr(g, STICKER.x, STICKER.y, STICKER.w, STICKER.h, 10);
  g.clip();
  g.fillStyle = spec.bg;
  g.fillRect(STICKER.x, STICKER.y, STICKER.w, STICKER.h);

  // Verified against the GLB: after this flip, local (0,0) is the upright top-left
  // of the sticker and all text reads left-to-right, right-side up.
  const cx = STICKER.x + STICKER.w / 2;
  const cy = STICKER.y + STICKER.h / 2;
  g.translate(cx, cy);
  g.scale(1, -1);
  g.translate(-cx, -cy);
  g.translate(585, 94);

  spec.paint(g, STICKER_INNER_W, STICKER_INNER_H);
  g.restore();
}

const SPECS = {
  v2_pq: {
    shell: '#f0eff7',
    bg: '#5b37a3',
    paint(g) {
      // Lime vertical side band
      g.fillStyle = '#c0ff01';
      g.fillRect(0, 0, 24, STICKER_INNER_H);
      g.fillStyle = '#5b37a3';
      for (let i = 0; i < 4; i++) g.fillRect(8, 238 + i * 15, 8, 8);

      txt(g, 'SIMD-0759', 42, 46, `600 19px ${FONT_MONO}`, '#c0ff01');
      g.fillStyle = 'rgba(192,255,1,0.55)';
      g.fillRect(42, 58, 294, 2);

      txt(g, 'V2 PQ', 38, 138, `700 66px ${FONT_SANS}`, '#ffffff');
      txt(g, '1.5 SOL', 42, 194, `700 40px ${FONT_SANS}`, '#c0ff01');

      g.fillStyle = 'rgba(255,255,255,0.32)';
      g.fillRect(42, 222, 294, 2);

      drawSolanaMark(g, 42, 238, 36, 32, ['#c0ff01', '#b9a2f0', '#ffffff']);
      txt(g, 'SOLANA SIGNER', 92, 260, `600 16px ${FONT_MONO}`, 'rgba(255,255,255,0.88)');
    },
  },

  legacy_multi_danger: {
    shell: '#b82235',
    bg: '#17181c',
    paint(g) {
      hazardBand(g, 0, 0, STICKER_INNER_W, 30, '#ffd23f', '#17181c', 15);
      hazardBand(g, 0, STICKER_INNER_H - 30, STICKER_INNER_W, 30, '#ffd23f', '#17181c', 15);

      txt(g, 'DANGER', 20, 104, `700 58px ${FONT_SANS}`, '#ff4455');
      txt(g, 'LEGACY 3-IX', 20, 158, `700 40px ${FONT_SANS}`, '#ffffff');
      txt(g, 'SPL APPROVE', 20, 202, `600 25px ${FONT_MONO}`, '#ffd23f');
      txt(g, '3 INSTRUCTIONS · 1 PAGE', 20, 242, `500 15px ${FONT_MONO}`, '#9aa0ad');
    },
  },

  v0_alt: {
    shell: '#2b5bc4',
    bg: '#eef4ff',
    paint(g) {
      // Technical blueprint grid
      g.lineWidth = 1;
      for (let x = 0; x <= STICKER_INNER_W; x += 16) {
        g.strokeStyle = x % 64 === 0 ? 'rgba(43,91,196,0.30)' : 'rgba(43,91,196,0.15)';
        g.beginPath();
        g.moveTo(x + 0.5, 0);
        g.lineTo(x + 0.5, STICKER_INNER_H);
        g.stroke();
      }
      for (let y = 0; y <= STICKER_INNER_H; y += 16) {
        g.strokeStyle = y % 64 === 0 ? 'rgba(43,91,196,0.30)' : 'rgba(43,91,196,0.15)';
        g.beginPath();
        g.moveTo(0, y + 0.5);
        g.lineTo(STICKER_INNER_W, y + 0.5);
        g.stroke();
      }
      g.strokeStyle = 'rgba(43,91,196,0.65)';
      g.lineWidth = 3;
      g.strokeRect(9, 9, STICKER_INNER_W - 18, STICKER_INNER_H - 18);

      txt(g, 'LOOKUP TABLE', 24, 44, `600 16px ${FONT_MONO}`, '#2b5bc4');
      txt(g, 'V0 + ALT', 20, 124, `700 58px ${FONT_SANS}`, '#12306e');

      g.fillStyle = '#2b5bc4';
      g.fillRect(24, 140, 314, 3);

      g.fillStyle = '#2b5bc4';
      rr(g, 24, 156, 136, 44, 6);
      g.fill();
      txt(g, 'ALT #04', 92, 186, `700 24px ${FONT_MONO}`, '#ffffff', 'center');

      txt(g, '2 IX', 24, 254, `700 40px ${FONT_SANS}`, '#12306e');

      // Technical crosshair
      g.strokeStyle = '#2b5bc4';
      g.lineWidth = 3;
      g.beginPath();
      g.arc(294, 178, 22, 0, Math.PI * 2);
      g.stroke();
      g.beginPath();
      g.moveTo(294, 148);
      g.lineTo(294, 208);
      g.moveTo(264, 178);
      g.lineTo(324, 178);
      g.stroke();
      g.fillStyle = '#2b5bc4';
      g.beginPath();
      g.arc(294, 178, 4, 0, Math.PI * 2);
      g.fill();
    },
  },

  v1: {
    shell: '#d98b16',
    bg: '#f7ecd4',
    paint(g) {
      g.fillStyle = '#241b10';
      g.fillRect(0, 0, STICKER_INNER_W, 12);
      g.fillStyle = '#d98b16';
      g.fillRect(0, 12, STICKER_INNER_W, 8);

      g.strokeStyle = 'rgba(36,27,16,0.35)';
      g.lineWidth = 2;
      g.strokeRect(12, 34, STICKER_INNER_W - 24, 250);

      txt(g, 'SOL TRANSFER', 26, 60, `600 16px ${FONT_MONO}`, '#8a5a0c');
      txt(g, 'V1 TX', 24, 132, `700 64px ${FONT_SANS}`, '#241b10');

      g.fillStyle = '#241b10';
      rr(g, 24, 150, 122, 46, 8);
      g.fill();
      txt(g, '0x81', 85, 182, `700 28px ${FONT_MONO}`, '#f7ecd4', 'center');

      txt(g, '0.25 SOL', 24, 252, `700 38px ${FONT_SANS}`, '#241b10');

      g.fillStyle = '#d98b16';
      g.fillRect(24, 268, 310, 4);
    },
  },

  tetris: {
    shell: '#5c616b',
    bg: '#07120c',
    paint(g) {
      const light = '#c8e83c';
      const mid = '#8bac0f';
      const dark = '#306230';
      const deep = '#0f380f';
      const blk = (x, y, col) => {
        g.fillStyle = deep; g.fillRect(x, y, 16, 16);
        g.fillStyle = col; g.fillRect(x + 2, y + 2, 12, 12);
        g.fillStyle = deep; g.fillRect(x + 2, y + 10, 12, 4);
        g.fillStyle = light; g.fillRect(x + 4, y + 4, 4, 3);
      };
      txt(g, 'TETRIS', STICKER_INNER_W / 2, 56, `700 54px ${FONT_SANS}`, light, 'center');
      // Playfield well with faint grid
      g.fillStyle = deep; g.fillRect(118, 70, 128, 172);
      g.strokeStyle = mid; g.lineWidth = 4; g.strokeRect(118, 70, 128, 172);
      g.strokeStyle = 'rgba(143,172,15,0.25)'; g.lineWidth = 1;
      for (let x = 134; x < 246; x += 16) { g.beginPath(); g.moveTo(x, 72); g.lineTo(x, 240); g.stroke(); }
      for (let y = 86; y < 240; y += 16) { g.beginPath(); g.moveTo(120, y); g.lineTo(244, y); g.stroke(); }
      // Falling T piece and stacked floor blocks
      blk(166, 86, mid); blk(182, 86, mid); blk(198, 86, mid); blk(182, 102, mid);
      for (let c = 0; c < 8; c++) blk(120 + c * 16, 224, c % 2 ? dark : mid);
      blk(136, 208, mid); blk(152, 208, mid); blk(168, 208, mid); blk(200, 208, dark); blk(216, 208, dark);
      blk(168, 192, light); blk(184, 192, light);
      // Decorative side pieces
      blk(30, 96, light); blk(46, 96, light); blk(62, 96, light); blk(30, 112, light);
      blk(282, 88, mid); blk(298, 88, mid); blk(298, 104, mid); blk(314, 104, mid);
      txt(g, 'GAME BOY · 1989', STICKER_INNER_W / 2, 274, `600 16px ${FONT_MONO}`, mid, 'center');
    },
  },
};

// ---------------------------------------------------------------------------
// Texture painting: shell color + preserved gold pins & bronze screw + sticker
// ---------------------------------------------------------------------------
function paintTexture(originalImage, spec) {
  const canvas = document.createElement('canvas');
  canvas.width = TEX_SIZE;
  canvas.height = TEX_SIZE;
  const g = canvas.getContext('2d');

  g.fillStyle = spec.shell;
  g.fillRect(0, 0, TEX_SIZE, TEX_SIZE);

  // Composite only the gold PCB contacts and the bronze screw from the original 512 baseColor
  // map. Everything else (the original back plate, dark outlines and shadows) is dropped so
  // the shell's own colour covers the back and sides cleanly.
  const src = document.createElement('canvas');
  src.width = 512;
  src.height = 512;
  const sg = src.getContext('2d', { willReadFrequently: true });
  sg.drawImage(originalImage, 0, 0, 512, 512);
  const sd = sg.getImageData(0, 0, 512, 512).data;
  const out = g.getImageData(0, 0, TEX_SIZE, TEX_SIZE);
  const rects = [
    [286, 303, 500, 338], // gold PCB contact fingers only
    [95, 56, 156, 107],   // bronze screw only
  ];
  for (const [x0, y0, x1, y1] of rects) {
    for (let y = y0; y < y1; y++) {
      for (let x = x0; x < x1; x++) {
        const o = (y * 512 + x) * 4;
        const r = sd[o];
        const gg = sd[o + 1];
        const b = sd[o + 2];
        if (Math.max(Math.abs(r - 240), Math.abs(gg - 240), Math.abs(b - 240)) <= 6) continue;
        // Preserve warm metal tones only; skip dark outlines, neutral back-plate shading and
        // anything that would smear a black/dark patch onto the shell when rendered.
        const bright = Math.max(r, gg, b);
        if (bright < 104) continue;
        if (r - b < 22 || gg - b < 12 || r < gg - 4) continue;
        for (let dy = 0; dy < 2; dy++) {
          for (let dx = 0; dx < 2; dx++) {
            const oo = ((y * 2 + dy) * TEX_SIZE + (x * 2 + dx)) * 4;
            out.data[oo] = r;
            out.data[oo + 1] = gg;
            out.data[oo + 2] = b;
            out.data[oo + 3] = 255;
          }
        }
      }
    }
  }
  g.putImageData(out, 0, 0);

  drawSticker(g, spec);
  return canvas;
}

// ---------------------------------------------------------------------------
// Live viewer helper: normalized upright cartridge (height = 1, label facing +Z)
// ---------------------------------------------------------------------------
let cartridgeBasePromise = null;
let cartridgeBase = null;

async function loadCartridgeBase() {
  if (cartridgeBase) return cartridgeBase;
  if (!cartridgeBasePromise) {
    cartridgeBasePromise = (async () => {
      const loader = new GLTFLoader();
      const gltf = await loader.loadAsync(new URL('./assets/cartridge.glb?v=6', import.meta.url).href);
      const root = gltf.scene;
      root.updateMatrixWorld(true);
      const box = new THREE.Box3().setFromObject(root);
      const center = box.getCenter(new THREE.Vector3());
      const size = box.getSize(new THREE.Vector3());
      let mesh = null;
      root.traverse((obj) => { if (obj.isMesh && !mesh) mesh = obj; });
      const material = mesh && !Array.isArray(mesh.material) ? mesh.material : null;
      const image = material && material.map ? material.map.image : null;
      if (!mesh || !material || !image) throw new Error('cartridge.glb missing baseColor texture');
      cartridgeBase = { root, center, size, material, image };
      return cartridgeBase;
    })().catch((err) => {
      cartridgeBasePromise = null;
      throw err;
    });
  }
  return cartridgeBasePromise;
}

/** Warm the cartridge GLB cache so the first insertion animation starts immediately. */
export function preloadCartridgeModel() {
  return loadCartridgeBase();
}

/**
 * Build a standalone 3D cartridge for the live viewer using the same GLB orientation and
 * painted sticker texture as the static cards. The returned group is centered at the origin,
 * normalized to height 1, and faces +Z (label toward a viewer at +Z).
 */
export async function createCartridgeObject(cartId) {
  const spec = SPECS[cartId];
  if (!spec) throw new Error(`Unknown cartridge: ${cartId}`);
  if (typeof document !== 'undefined' && document.fonts?.ready) {
    try { await document.fonts.ready; } catch { /* fall back to system fonts */ }
  }
  const base = await loadCartridgeBase();

  const texCanvas = paintTexture(base.image, spec);
  const texture = new THREE.CanvasTexture(texCanvas);
  texture.flipY = false;
  texture.colorSpace = THREE.SRGBColorSpace;
  texture.anisotropy = 4;
  texture.needsUpdate = true;

  const root = base.root.clone(true);
  let mesh = null;
  root.traverse((obj) => { if (obj.isMesh && !mesh) mesh = obj; });
  if (!mesh) throw new Error('cartridge.glb clone missing mesh');
  const material = base.material.clone();
  material.map = texture;
  // Paint the whole shell cleanly in its cartridge color: drop the baked AO/metal maps that
  // leave dark lines on the back and sides, keeping only subtle normal shading for the ridges.
  material.aoMap = null;
  material.metalnessMap = null;
  material.roughnessMap = null;
  material.metalness = 0.04;
  material.roughness = 0.62;
  if (material.normalScale) material.normalScale.set(0.55, 0.55);
  material.envMapIntensity = 0.85;
  material.needsUpdate = true;
  mesh.material = material;

  root.position.sub(base.center);

  const group = new THREE.Group();
  group.add(root);
  // Raw GLB lies sideways: map old +X -> -Y (Nintendo oval up), old +Y -> -Z (label faces
  // the Chromatic's rear cartridge bay), old +Z -> +X, then normalize the height to 1.
  const basis = new THREE.Matrix4().makeBasis(
    new THREE.Vector3(0, -1, 0),
    new THREE.Vector3(0, 0, -1),
    new THREE.Vector3(1, 0, 0),
  );
  group.quaternion.setFromRotationMatrix(basis);
  group.scale.setScalar(1 / base.size.x);
  group.name = `cartridge:${cartId}`;

  return {
    group,
    texture,
    material,
    dispose() {
      texture.dispose();
      material.dispose();
    },
  };
}

// ---------------------------------------------------------------------------
// Renderer
// ---------------------------------------------------------------------------
export async function renderCartridgeArt() {
  if (typeof document === 'undefined') return {};
  if (document.fonts?.ready) {
    try { await document.fonts.ready; } catch { /* fall back to system fonts */ }
  }

  const canvas = document.createElement('canvas');
  let renderer;
  try {
    renderer = new THREE.WebGLRenderer({
      canvas,
      antialias: true,
      alpha: true,
      preserveDrawingBuffer: true,
      powerPreference: 'high-performance',
    });
  } catch {
    return {};
  }

  let scene = null;
  let pmrem = null;
  let envTarget = null;
  const textures = [];
  const createdMaps = [];

  try {
    renderer.setPixelRatio(2);
    renderer.setSize(OUT_W, OUT_H, false);
    renderer.setClearColor(0x000000, 0);
    renderer.outputColorSpace = THREE.SRGBColorSpace;
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.1;

    scene = new THREE.Scene();
    pmrem = new THREE.PMREMGenerator(renderer);
    envTarget = pmrem.fromScene(new RoomEnvironment(), 0.04);
    scene.environment = envTarget.texture;
    scene.environmentIntensity = 0.55;
    pmrem.dispose();
    pmrem = null;

    scene.add(new THREE.HemisphereLight(0xffffff, 0xdddde6, 0.85));

    const key = new THREE.DirectionalLight(0xffffff, 1.25);
    key.position.set(2, 3, 4);
    scene.add(key);

    const fill = new THREE.DirectionalLight(0xeef1ff, 0.4);
    fill.position.set(-3, 0.5, 2.5);
    scene.add(fill);

    const rim = new THREE.DirectionalLight(0xffffff, 0.8);
    rim.position.set(-1.5, 2.5, -3);
    scene.add(rim);

    const camera = new THREE.PerspectiveCamera(30, OUT_W / OUT_H, 0.1, 50);
    const yaw = -0.3;
    const pitch = 0.12;
    const dist = 5.5;
    camera.position.set(
      Math.sin(yaw) * Math.cos(pitch) * dist,
      Math.sin(pitch) * dist,
      Math.cos(yaw) * Math.cos(pitch) * dist,
    );
    camera.lookAt(0, 0, 0);

    const loader = new GLTFLoader();
    const gltf = await loader.loadAsync(new URL('./assets/cartridge.glb?v=6', import.meta.url).href);
    const root = gltf.scene;
    root.updateMatrixWorld(true);

    const box = new THREE.Box3().setFromObject(root);
    const center = box.getCenter(new THREE.Vector3());
    const size = box.getSize(new THREE.Vector3());
    root.position.sub(center);

    const pivot = new THREE.Group();
    pivot.add(root);
    // Raw GLB lies sideways: map old +X -> -Y (Nintendo oval up), old +Z -> +X (label front),
    // old +Y -> +Z. Proper rotation, verified upright against the rendered texture.
    const basis = new THREE.Matrix4().makeBasis(
      new THREE.Vector3(0, -1, 0),
      new THREE.Vector3(0, 0, 1),
      new THREE.Vector3(-1, 0, 0),
    );
    pivot.quaternion.setFromRotationMatrix(basis);
    pivot.scale.setScalar(2.0 / size.x);
    scene.add(pivot);
    scene.updateMatrixWorld(true);

    let mesh = null;
    root.traverse((obj) => {
      if (obj.isMesh && !mesh) mesh = obj;
    });
    if (!mesh || !mesh.material || !mesh.material.map || !mesh.material.map.image) {
      throw new Error('cartridge.glb missing baseColor texture');
    }
    const originalImage = mesh.material.map.image;
    const material = mesh.material;
    material.envMapIntensity = 1.0;
    material.needsUpdate = true;

    const out = {};
    for (const [id, spec] of Object.entries(SPECS)) {
      const texCanvas = paintTexture(originalImage, spec);
      const tex = new THREE.CanvasTexture(texCanvas);
      tex.flipY = false;
      tex.colorSpace = THREE.SRGBColorSpace;
      tex.anisotropy = 4;
      tex.needsUpdate = true;
      createdMaps.push(tex);

      material.map = tex;
      material.needsUpdate = true;

      renderer.render(scene, camera);
      out[id] = canvas.toDataURL('image/png');
    }
    return out;
  } finally {
    for (const tex of createdMaps) tex.dispose();
    if (scene) {
      const geometries = new Set();
      const materials = new Set();
      scene.traverse((obj) => {
        if (obj.geometry) geometries.add(obj.geometry);
        if (obj.material) {
          const list = Array.isArray(obj.material) ? obj.material : [obj.material];
          for (const m of list) if (m) materials.add(m);
        }
      });
      for (const m of materials) {
        for (const key of Object.keys(m)) {
          const v = m[key];
          if (v && v.isTexture) textures.push(v);
        }
        if (typeof m.dispose === 'function') m.dispose();
      }
      for (const t of textures) t.dispose();
      for (const geo of geometries) geo.dispose();
    }
    if (envTarget) envTarget.dispose();
    if (pmrem) pmrem.dispose();
    renderer.dispose();
    try { renderer.forceContextLoss(); } catch { /* already gone */ }
    canvas.width = 0;
    canvas.height = 0;
  }
}
