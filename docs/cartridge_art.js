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

export const CARTRIDGE_IDS = ['v2_pq', 'legacy_multi_danger', 'v0_alt', 'v1', 'tetris', 'bit_hopper'];

const FONT_SANS = '"Inter", "Helvetica Neue", Arial, sans-serif';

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

      txt(g, 'POST-QUANTUM', 42, 40, `700 17px ${FONT_SANS}`, '#c0ff01');
      g.fillStyle = 'rgba(192,255,1,0.55)';
      g.fillRect(42, 52, 294, 2);

      txt(g, 'V2 PQ', 38, 112, `700 64px ${FONT_SANS}`, '#ffffff');
      txt(g, '1.5 SOL', 42, 184, `700 38px ${FONT_SANS}`, '#c0ff01');

      g.fillStyle = 'rgba(255,255,255,0.32)';
      g.fillRect(42, 216, 294, 2);

      drawSolanaMark(g, 42, 236, 36, 32, ['#c0ff01', '#b9a2f0', '#ffffff']);
      txt(g, 'SOLANA SIGNER', 92, 258, `700 16px ${FONT_SANS}`, 'rgba(255,255,255,0.90)');
    },
  },

  legacy_multi_danger: {
    shell: '#b82235',
    bg: '#17181c',
    paint(g) {
      hazardBand(g, 0, 0, STICKER_INNER_W, 28, '#ffd23f', '#17181c', 15);
      hazardBand(g, 0, STICKER_INNER_H - 28, STICKER_INNER_W, 28, '#ffd23f', '#17181c', 15);

      txt(g, 'DANGER', 20, 98, `700 56px ${FONT_SANS}`, '#ff4455');
      txt(g, 'LEGACY 3-IX', 20, 152, `700 38px ${FONT_SANS}`, '#ffffff');
      txt(g, 'SPL APPROVE', 20, 198, `700 23px ${FONT_SANS}`, '#ffd23f');
      txt(g, '3 INSTRUCTIONS · 1 PAGE', 20, 240, `600 15px ${FONT_SANS}`, '#9aa0ad');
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

      txt(g, 'LOOKUP TABLE', 24, 42, `700 16px ${FONT_SANS}`, '#2b5bc4');
      txt(g, 'V0 + ALT', 20, 112, `700 56px ${FONT_SANS}`, '#12306e');

      g.fillStyle = '#2b5bc4';
      g.fillRect(24, 130, 314, 3);

      g.fillStyle = '#2b5bc4';
      rr(g, 24, 148, 150, 44, 7);
      g.fill();
      txt(g, 'ALT TABLE', 99, 177, `700 21px ${FONT_SANS}`, '#ffffff', 'center');

      txt(g, '2 IX', 24, 250, `700 40px ${FONT_SANS}`, '#12306e');

      // Technical crosshair
      g.strokeStyle = '#2b5bc4';
      g.lineWidth = 3;
      g.beginPath();
      g.arc(294, 176, 22, 0, Math.PI * 2);
      g.stroke();
      g.beginPath();
      g.moveTo(294, 146);
      g.lineTo(294, 206);
      g.moveTo(264, 176);
      g.lineTo(324, 176);
      g.stroke();
      g.fillStyle = '#2b5bc4';
      g.beginPath();
      g.arc(294, 176, 4, 0, Math.PI * 2);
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
      g.strokeRect(12, 32, STICKER_INNER_W - 24, 252);

      txt(g, 'SYSTEM PROGRAM', 26, 54, `700 15px ${FONT_SANS}`, '#8a5a0c');
      txt(g, 'V1 TX', 24, 112, `700 62px ${FONT_SANS}`, '#241b10');

      g.fillStyle = '#241b10';
      rr(g, 24, 142, 170, 44, 8);
      g.fill();
      txt(g, 'SOL TRANSFER', 109, 170, `700 19px ${FONT_SANS}`, '#f7ecd4', 'center');

      txt(g, '0.25 SOL', 24, 248, `700 38px ${FONT_SANS}`, '#241b10');

      g.fillStyle = '#d98b16';
      g.fillRect(24, 266, 310, 4);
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
      txt(g, 'GAME BOY · 1989', STICKER_INNER_W / 2, 274, `700 15px ${FONT_SANS}`, mid, 'center');
    },
  },

  bit_hopper: {
    shell: '#2d3822',
    bg: '#0c1409',
    paint(g) {
      const light = '#c8e83c';
      const mid = '#8bac0f';
      const dark = '#306230';
      const deep = '#0f380f';
      const lime = '#c0ff01';
      const gold = '#ffd23f';

      // Subtle retro scanlines across the dark forest-olive label.
      g.fillStyle = 'rgba(192,255,1,0.045)';
      for (let y = 0; y < STICKER_INNER_H; y += 6) g.fillRect(0, y, STICKER_INNER_W, 2);

      // Top badge: GROKBOY in bright lime.
      g.fillStyle = '#16220f';
      rr(g, 16, 10, 106, 24, 6);
      g.fill();
      g.strokeStyle = lime;
      g.lineWidth = 2;
      rr(g, 16, 10, 106, 24, 6);
      g.stroke();
      txt(g, 'GROKBOY', 69, 27, `700 14px ${FONT_SANS}`, lime, 'center');

      // Bold title.
      txt(g, 'BIT HOPPER', 14, 82, `700 44px ${FONT_SANS}`, '#f2f9dc');

      // Mini 4-tone green LCD frame.
      const sx = 16;
      const sy = 96;
      const sw = 331;
      const sh = 158;
      g.fillStyle = deep;
      rr(g, sx, sy, sw, sh, 12);
      g.fill();
      g.strokeStyle = mid;
      g.lineWidth = 3;
      rr(g, sx, sy, sw, sh, 12);
      g.stroke();

      const ix = sx + 8;
      const iy = sy + 8;
      const iw = sw - 16;
      const ih = sh - 16;
      const horizon = iy + ih - 34;

      g.save();
      rr(g, ix, iy, iw, ih, 6);
      g.clip();
      g.fillStyle = light;
      g.fillRect(ix, iy, iw, ih);

      // City skyline: far towers (mid green) behind near towers (dark) with lit windows.
      g.fillStyle = mid;
      const farTowers = [
        [4, 44, 24], [34, 66, 18], [58, 38, 22], [86, 72, 20], [112, 50, 26],
        [160, 68, 18], [184, 42, 24], [214, 76, 20], [240, 54, 22], [268, 62, 26], [296, 40, 18],
      ];
      for (const [tx, th, tw] of farTowers) g.fillRect(ix + tx, horizon - th, tw, th);

      const nearTowers = [[0, 30, 20], [46, 24, 26], [100, 34, 18], [140, 22, 26], [196, 30, 22], [248, 26, 24], [284, 34, 30]];
      for (const [tx, th, tw] of nearTowers) {
        g.fillStyle = dark;
        g.fillRect(ix + tx, horizon - th, tw, th);
        g.fillStyle = light;
        for (let wy = horizon - th + 5; wy < horizon - 4; wy += 7) {
          for (let wx = ix + tx + 4; wx < ix + tx + tw - 3; wx += 6) g.fillRect(wx, wy, 2, 3);
        }
      }

      // Road strip with lane dashes.
      g.fillStyle = dark;
      g.fillRect(ix, horizon, iw, ih - (horizon - iy));
      g.fillStyle = deep;
      g.fillRect(ix, horizon, iw, 3);
      for (let dx = ix - 12; dx < ix + iw; dx += 38) g.fillRect(dx, horizon + 18, 18, 4);

      // Two dark pillars to hop over.
      const pillar = (px, ph) => {
        g.fillStyle = deep;
        g.fillRect(px, horizon - ph, 22, ph);
        g.fillStyle = dark;
        g.fillRect(px + 4, horizon - ph + 5, 4, ph - 5);
        g.fillStyle = light;
        g.fillRect(px + 2, horizon - ph, 18, 3);
      };
      pillar(ix + 88, 62);
      pillar(ix + 148, 80);

      // GrokBoy pixel-art robot mid-jump (14x16 at 3px = 42x48).
      const ROBOT = [
        '.....1....1.....',
        '......1..1......',
        '....11111111....',
        '...1111111111...',
        '..111111111111..',
        '..110011001111..',
        '..110011001111..',
        '..111111111111..',
        '...1111111111...',
        '..111111111111..',
        '.1111.1111.1111.',
        '.111..1111..111.',
        '.....111111.....',
        '....11....11....',
      ];
      const rs = 3;
      const rx = ix + 182;
      const ry = iy + 10;
      drawPixels(g, ROBOT, rx, ry, rs, deep);
      g.fillStyle = light;
      for (let r = 0; r < ROBOT.length; r++) {
        for (let c = 0; c < ROBOT[r].length; c++) {
          if (ROBOT[r][c] === '0') g.fillRect(rx + c * rs, ry + r * rs, rs, rs);
        }
      }
      // Motion streak behind the robot.
      g.fillStyle = dark;
      g.fillRect(rx - 16, ry + 26, 12, 3);
      g.fillRect(rx - 22, ry + 34, 10, 3);

      // Spinning gold/lime chip.
      const cx = ix + 282;
      const cy = iy + 44;
      g.strokeStyle = gold;
      g.lineWidth = 2.5;
      g.lineCap = 'round';
      for (let a = 0; a < 8; a++) {
        const ang = (a / 8) * Math.PI * 2 + 0.2;
        const r0 = 21;
        const r1 = a % 2 ? 27 : 30;
        g.beginPath();
        g.moveTo(cx + Math.cos(ang) * r0, cy + Math.sin(ang) * r0);
        g.lineTo(cx + Math.cos(ang) * r1, cy + Math.sin(ang) * r1);
        g.stroke();
      }
      g.fillStyle = gold;
      g.beginPath();
      g.ellipse(cx, cy, 19, 15, 0, 0, Math.PI * 2);
      g.fill();
      g.fillStyle = lime;
      g.beginPath();
      g.ellipse(cx, cy, 12, 13, 0, 0, Math.PI * 2);
      g.fill();
      g.fillStyle = deep;
      g.beginPath();
      g.ellipse(cx, cy, 4, 9, 0, 0, Math.PI * 2);
      g.fill();
      g.fillStyle = light;
      g.beginPath();
      g.ellipse(cx - 6, cy - 5, 3, 5, -0.5, 0, Math.PI * 2);
      g.fill();
      g.strokeStyle = deep;
      g.lineWidth = 2;
      g.beginPath();
      g.arc(cx, cy, 23, -0.5, 0.5);
      g.stroke();
      g.beginPath();
      g.arc(cx, cy, 23, Math.PI - 0.5, Math.PI + 0.5);
      g.stroke();

      // Gentle LCD pixel grid.
      g.fillStyle = 'rgba(15,56,15,0.09)';
      for (let ly = iy; ly < iy + ih; ly += 4) g.fillRect(ix, ly, iw, 1);
      g.restore();

      // Bottom divider + caption.
      g.fillStyle = 'rgba(192,255,1,0.35)';
      g.fillRect(16, 266, 331, 2);
      txt(g, '2 KB ON-CHAIN · SOLANA', STICKER_INNER_W / 2, 288, `700 15px ${FONT_SANS}`, lime, 'center');
    },
  },
};

// ---------------------------------------------------------------------------
// Texture painting: shell color + preserved gold pins & bronze screw + sticker
// ---------------------------------------------------------------------------
function paintTexture(originalImage, spec, aoImage, normalImage) {
  const canvas = document.createElement('canvas');
  canvas.width = TEX_SIZE;
  canvas.height = TEX_SIZE;
  const g = canvas.getContext('2d', { willReadFrequently: true });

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
  // Multiply the moulded crevice/seam ambient-occlusion map and normal-map seam edges into the
  // painted shell so the back cover, battery seam, screw recesses and ridges read as dark lines
  // instead of a flat slab.
  if (aoImage || normalImage) {
    const ac = document.createElement('canvas');
    ac.width = 512;
    ac.height = 512;
    const ag = ac.getContext('2d', { willReadFrequently: true });
    let ad = null;
    if (aoImage) {
      ag.drawImage(aoImage, 0, 0, 512, 512);
      ad = ag.getImageData(0, 0, 512, 512).data;
    }
    let nd = null;
    if (normalImage) {
      const nc = document.createElement('canvas');
      nc.width = 512;
      nc.height = 512;
      const ng = nc.getContext('2d', { willReadFrequently: true });
      ng.drawImage(normalImage, 0, 0, 512, 512);
      nd = ng.getImageData(0, 0, 512, 512).data;
    }
    for (let y = 0; y < 512; y++) {
      for (let x = 0; x < 512; x++) {
        const o = (y * 512 + x) * 4;
        let factor = 1;
        if (ad) {
          const ao = ad[o] / 255; // R channel = occlusion
          if (ao < 0.985) factor *= 0.28 + 0.72 * Math.pow(ao, 2.3);
        }
        if (nd) {
          // Flat tangent-space normal is (128,128); deflections mark molded seams, cover edges,
          // screw wells and the ridged grip. Strong deflections become dark crevice lines;
          // gentle slopes keep a light shading hint instead of going muddy.
          const nx = nd[o] - 128;
          const ny = nd[o + 1] - 128;
          const dev = Math.sqrt(nx * nx + ny * ny);
          if (dev > 10) {
            const strong = Math.max(0.2, 1 - ((dev - 10) / 110) * 0.85);
            const gentle = 1 - Math.min(0.22, (dev - 10) / 400);
            factor *= Math.min(strong, gentle);
          }
        }
        if (factor >= 0.995) continue;
        for (let dy = 0; dy < 2; dy++) {
          for (let dx = 0; dx < 2; dx++) {
            const oo = ((y * 2 + dy) * TEX_SIZE + (x * 2 + dx)) * 4;
            out.data[oo] = Math.round(out.data[oo] * factor);
            out.data[oo + 1] = Math.round(out.data[oo + 1] * factor);
            out.data[oo + 2] = Math.round(out.data[oo + 2] * factor);
          }
        }
      }
    }
  }
  g.putImageData(out, 0, 0);

  // Back shell: explicit battery-cover door, seam lines, screw wells and grip grooves drawn in
  // the cartridge's back-face UV quadrant (0..512). Coordinates align with the GLB normal map.
  drawBackShellDetails(g);

  // ModRetro-style front header: raised MODRETRO wordmark above the recessed label window.
  drawFrontHeader(g, spec);

  drawSticker(g, spec);
  return canvas;
}

function drawFrontHeader(g, spec) {
  // The front shell UV island is vertically flipped; use the same transform as drawSticker so
  // the header reads upright above the label window (local y < 0 = above the sticker).
  g.save();
  const cx = STICKER.x + STICKER.w / 2;
  const cy = STICKER.y + STICKER.h / 2;
  g.translate(cx, cy);
  g.scale(1, -1);
  g.translate(-cx, -cy);
  g.translate(585, 94);

  // Cover the upper front shell & oval grip indent cleanly in the shell colour so no baked
  // Sketchfab scratches or ghost "GAME BOY" AO pixels appear above the MODRETRO header.
  g.fillStyle = spec.shell;
  g.fillRect(-58, -196, 464, 195);
  // Subtle clean moulded grip recess pill above the MODRETRO header bar.
  g.fillStyle = 'rgba(0,0,0,0.055)';
  rr(g, -18, -152, 380, 62, 31);
  g.fill();
  g.strokeStyle = 'rgba(0,0,0,0.16)';
  g.lineWidth = 2.5;
  rr(g, -18, -152, 380, 62, 31);
  g.stroke();

  // Header panel seam across the top of the front shell.
  g.fillStyle = spec.shell;
  rr(g, -54, -80, 452, 72, 10);
  g.fill();
  g.fillStyle = 'rgba(255,255,255,0.07)';
  rr(g, -54, -80, 452, 72, 10);
  g.fill();
  g.strokeStyle = 'rgba(0,0,0,0.42)';
  g.lineWidth = 4;
  rr(g, -54, -80, 452, 72, 10);
  g.stroke();
  g.strokeStyle = 'rgba(255,255,255,0.26)';
  g.lineWidth = 2;
  rr(g, -47, -73, 438, 58, 8);
  g.stroke();

  // Embossed MODRETRO wordmark, centered above the label window.
  const text = 'MODRETRO';
  g.font = `700 50px ${FONT_SANS}`;
  g.textAlign = 'center';
  g.textBaseline = 'middle';
  try { g.letterSpacing = '6px'; } catch { /* older canvas */ }
  const tx = 172;
  const ty = -44;
  g.fillStyle = 'rgba(255,255,255,0.42)';
  g.fillText(text, tx - 2.5, ty - 2.5);
  g.fillStyle = 'rgba(0,0,0,0.52)';
  g.fillText(text, tx + 2, ty + 2);
  g.fillStyle = 'rgba(0,0,0,0.30)';
  g.fillText(text, tx, ty);
  try { g.letterSpacing = '0px'; } catch { /* older canvas */ }
  g.restore();
}

function drawBackShellDetails(g) {
  const line = (x0, y0, x1, y1, a = 0.5, w = 3) => {
    g.strokeStyle = `rgba(0,0,0,${a})`;
    g.lineWidth = w;
    g.lineCap = 'round';
    g.beginPath();
    g.moveTo(x0, y0);
    g.lineTo(x1, y1);
    g.stroke();
  };

  // Horizontal parting seam under the top lip.
  line(26, 22, 486, 22, 0.42, 4);
  // Side shell seams above the cover.
  line(122, 24, 122, 100, 0.28, 2.5);
  line(392, 24, 392, 100, 0.28, 2.5);

  // Battery cover door: full-width recessed panel with a dark seam, inner highlight and thumb notch.
  g.fillStyle = 'rgba(0,0,0,0.06)';
  rr(g, 122, 100, 268, 324, 12);
  g.fill();
  g.strokeStyle = 'rgba(0,0,0,0.6)';
  g.lineWidth = 4.5;
  rr(g, 122, 100, 268, 324, 12);
  g.stroke();
  g.strokeStyle = 'rgba(255,255,255,0.20)';
  g.lineWidth = 2;
  rr(g, 129, 107, 254, 310, 9);
  g.stroke();

  // Thumb notch at the bottom edge of the cover.
  g.fillStyle = 'rgba(0,0,0,0.55)';
  rr(g, 236, 409, 28, 18, 6);
  g.fill();

  // Screw well + central circular moulding.
  g.strokeStyle = 'rgba(0,0,0,0.62)';
  g.lineWidth = 4;
  g.beginPath(); g.arc(250, 155, 15, 0, Math.PI * 2); g.stroke();
  g.fillStyle = 'rgba(0,0,0,0.35)';
  g.beginPath(); g.arc(250, 155, 10, 0, Math.PI * 2); g.fill();
  g.strokeStyle = 'rgba(0,0,0,0.34)';
  g.lineWidth = 3;
  g.beginPath(); g.arc(250, 248, 17, 0, Math.PI * 2); g.stroke();

  // Grip ridges near the cartridge bottom.
  for (let i = 0; i < 5; i++) {
    const y = 430 + i * 16;
    line(24, y, 488, y, 0.44, 4);
    line(24, y + 6, 488, y + 6, 0.16, 2);
  }

  // Front shell: recessed label window seam.
  g.strokeStyle = 'rgba(0,0,0,0.45)';
  g.lineWidth = 4;
  const p = 10;
  rr(g, STICKER.x - p, STICKER.y - p, STICKER.w + p * 2, STICKER.h + p * 2, 8);
  g.stroke();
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
      const aoImage = material && material.aoMap ? material.aoMap.image : null;
      const normalImage = material && material.normalMap ? material.normalMap.image : null;
      if (!mesh || !material || !image) throw new Error('cartridge.glb missing baseColor texture');
      cartridgeBase = { root, center, size, material, image, aoImage, normalImage };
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

  const texCanvas = paintTexture(base.image, spec, base.aoImage, base.normalImage);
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
  // Keep the moulded normal map (back cover seam, battery recess, screw wells, ridges) and
  // occlusion map, but drop the metallic/roughness map so the tinted shell stays matte.
  material.aoMap = base.material.aoMap;
  material.aoMapIntensity = 0.85;
  // The GLB normal map carries the generic Nintendo GAME BOY oval/ridge emboss; the painted
  // ModRetro header and moulded seam lines replace it, so drop the normal map.
  material.normalMap = null;
  material.metalnessMap = null;
  material.roughnessMap = null;
  material.metalness = 0.05;
  material.roughness = 0.56;
  material.envMapIntensity = 0.9;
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
    material.normalMap = null;
    material.needsUpdate = true;

    const out = {};
    for (const [id, spec] of Object.entries(SPECS)) {
      const aoImage = material.aoMap ? material.aoMap.image : null;
      const normalImage = material.normalMap ? material.normalMap.image : null;
      const texCanvas = paintTexture(originalImage, spec, aoImage, normalImage);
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
