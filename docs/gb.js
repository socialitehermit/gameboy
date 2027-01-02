/**
 * Exact JavaScript port of emulator/ref_gameboy.py (Sharp LR35902 CPU + 160x144 2bpp DMG PPU
 * + MBC0/MBC1 ROM banking + GBC KEY1/STOP), plus 32 KB signer ROM patcher & checksum helpers.
 * Zero external dependencies — runs identically in browser ES modules and Node.js.
 */

export const ROM_SIZE = 32768;
export const MAX_ROM_SIZE = 524288;
export const HDR_SIZE = 128;
export const VRAM_SIZE = 8192;
export const WRAM_SIZE = 8192;
export const OAM_SIZE = 160;
export const HRAM_SIZE = 128;
export const FB_WIDTH = 160;
export const FB_HEIGHT = 144;
export const FB_STRIDE = 40;
export const FB_SIZE = 5760;

export const OFF_MAGIC = 0;
export const OFF_C = 8;
export const OFF_B = 9;
export const OFF_BC = 8;
export const OFF_E = 10;
export const OFF_D = 11;
export const OFF_DE = 10;
export const OFF_L = 12;
export const OFF_H = 13;
export const OFF_HL = 12;
export const OFF_F = 14;
export const OFF_A = 15;
export const OFF_AF = 14;
export const OFF_SP = 16;
export const OFF_PC = 18;
export const OFF_IME = 20;
export const OFF_HALTED = 21;
export const OFF_EI_DELAY = 22;
export const OFF_JOYP_SEL = 23;
export const OFF_LY = 24;
export const OFF_LYC = 25;
export const OFF_DIV = 26;
export const OFF_TIMA = 27;
export const OFF_TMA = 28;
export const OFF_TAC = 29;
export const OFF_IF = 30;
export const OFF_IE = 31;
export const OFF_LCDC = 32;
export const OFF_STAT = 33;
export const OFF_SCY = 34;
export const OFF_SCX = 35;
export const OFF_BGP = 36;
export const OFF_OBP0 = 37;
export const OFF_OBP1 = 38;
export const OFF_WY = 39;
export const OFF_WX = 40;
export const OFF_JOYP_STATE = 41;
export const OFF_ROM_BANK = 42;
export const OFF_KEY1 = 43;
export const OFF_DIV_COUNTER = 44;
export const OFF_TIMA_COUNTER = 46;
export const OFF_FRAME_COUNT = 48;
export const OFF_TOTAL_INSNS = 56;
export const OFF_TOTAL_CYCLES = 64;
export const OFF_LAST_INSNS = 72;
export const OFF_LAST_HALT_FF = 76;
export const OFF_INITIALIZED = 77;
export const OFF_LOOP_READ = 78;
export const OFF_LOOP_WRITE = 79;
export const OFF_ROM_PUBKEY = 80;
export const OFF_AUTH_16 = 112;

export const OFF_VRAM = 128;
export const OFF_WRAM = OFF_VRAM + VRAM_SIZE; // 8320
export const OFF_OAM = OFF_WRAM + WRAM_SIZE;  // 16512
export const OFF_HRAM = OFF_OAM + OAM_SIZE;   // 16672
export const OFF_FB = OFF_HRAM + HRAM_SIZE;   // 16800
export const STATE_SIZE = OFF_FB + FB_SIZE;   // 22560
export const COMPACT_STATE_SIZE = 8192;

export const BTN_RIGHT = 0x01;
export const BTN_LEFT = 0x02;
export const BTN_UP = 0x04;
export const BTN_DOWN = 0x08;
export const BTN_A = 0x10;
export const BTN_B = 0x20;
export const BTN_SELECT = 0x40;
export const BTN_START = 0x80;

export const DMG_PALETTE_RGBA = [
  [0x9b, 0xbc, 0x0f, 0xff],
  [0x8b, 0xac, 0x0f, 0xff],
  [0x30, 0x62, 0x30, 0xff],
  [0x0f, 0x38, 0x0f, 0xff],
];

const NINTENDO_LOGO = new Uint8Array([
  0xce, 0xed, 0x66, 0x66, 0xcc, 0x0d, 0x00, 0x0b,
  0x03, 0x73, 0x00, 0x83, 0x00, 0x0c, 0x00, 0x0d,
  0x00, 0x08, 0x11, 0x1f, 0x88, 0x89, 0x00, 0x0e,
  0xdc, 0xcc, 0x6e, 0xe6, 0xdd, 0xdd, 0xd9, 0x99,
  0xbb, 0xbb, 0x67, 0x63, 0x6e, 0x0e, 0xec, 0xcc,
  0xdd, 0xdc, 0x99, 0x9f, 0xbb, 0xb9, 0x33, 0x3e,
]);

const REG8_OFF = [OFF_B, OFF_C, OFF_D, OFF_E, OFF_H, OFF_L, 0, OFF_A];
const REG16_OFF = [OFF_BC, OFF_DE, OFF_HL, OFF_SP];
const PUSH16_OFF = [OFF_BC, OFF_DE, OFF_HL, OFF_AF];
const TIMER_PERIODS = [1024, 16, 64, 256];
const ILLEGAL_OPS = new Uint8Array(256);
for (const op of [0xd3, 0xdb, 0xdd, 0xe3, 0xe4, 0xeb, 0xec, 0xed, 0xf4, 0xfc, 0xfd]) {
  ILLEGAL_OPS[op] = 1;
}

export function calcHeaderChecksum(rom) {
  let x = 0;
  for (let a = 0x0134; a < 0x014d; a++) x = (x - rom[a] - 1) & 0xff;
  return x;
}

export function calcGlobalChecksum(rom) {
  let s = 0;
  for (let i = 0; i < rom.length; i++) {
    if (i !== 0x014e && i !== 0x014f) s = (s + rom[i]) & 0xffff;
  }
  return s;
}

/**
 * Patch a 32 KB lean-gb-signer cartridge with a custom Solana transaction message,
 * 32-byte wallet public key, and optional 32-byte Ed25519 seed, recomputing header
 * and global Nintendo checksums so it boots identically on ModRetro Chromatic, DMG,
 * and on-chain Agave 4.5.0.
 */
export function patchSignerRom(templateRom, { txBytes, walletPubkey, walletSeed }) {
  const rom = new Uint8Array(templateRom);
  if (rom.length !== ROM_SIZE) throw new Error('Expected 32 KB signer cartridge');
  if (walletSeed) {
    if (walletSeed.length !== 32) throw new Error('Seed must be 32 bytes');
    rom.set(walletSeed, 0x3fbc);
  }
  if (walletPubkey) {
    if (walletPubkey.length !== 32) throw new Error('Wallet pubkey must be 32 bytes');
    rom.set(walletPubkey, 0x3fdc);
  }
  if (txBytes) {
    if (txBytes.length > 4096) throw new Error('Transaction message exceeds 4,096 B slot');
    rom.fill(0, 0x4000, 0x5000);
    rom.set(txBytes, 0x4000);
    rom[0x3ffe] = txBytes.length & 0xff;
    rom[0x3fff] = (txBytes.length >> 8) & 0xff;
  }
  rom[0x014d] = calcHeaderChecksum(rom);
  const gchk = calcGlobalChecksum(rom);
  rom[0x014e] = (gchk >> 8) & 0xff;
  rom[0x014f] = gchk & 0xff;
  return rom;
}

export class GameBoy {
  constructor(romBytes, { romPubkey = null, authPubkey = null } = {}) {
    if (romBytes.length >= 2048 && romBytes.length < ROM_SIZE) {
      this.rom = new Uint8Array(ROM_SIZE);
      this.rom.set(romBytes);
    } else {
      this.rom = new Uint8Array(romBytes);
    }
    this.state = new Uint8Array(STATE_SIZE);
    this.view = new DataView(this.state.buffer);
    this.romPubkey = romPubkey;
    this.authPubkey = authPubkey;
    this.numBanks = this.rom.length >> 14;
    this.isMbc1 = this.rom[0x0147] >= 1 && this.rom[0x0147] <= 3 && this.numBanks > 2;
    this.isCgb = (this.rom[0x0143] & 0x80) !== 0;
    this.bgRaw = new Uint8Array(FB_WIDTH * FB_HEIGHT);
  }

  init() {
    const n = this.rom.length;
    if (n < ROM_SIZE || n > MAX_ROM_SIZE || (n & 0x3fff) !== 0) return 2;
    for (let i = 0; i < 48; i++) {
      if (this.rom[0x0104 + i] !== NINTENDO_LOGO[i]) return 3;
    }
    if (calcHeaderChecksum(this.rom) !== this.rom[0x014d]) return 3;

    const s = this.state;
    const v = this.view;
    s.fill(0);
    const magic = 'GBDMG001';
    for (let i = 0; i < 8; i++) s[i] = magic.charCodeAt(i);
    v.setUint16(OFF_AF, 0x01b0, true);
    v.setUint16(OFF_BC, 0x0013, true);
    v.setUint16(OFF_DE, 0x00d8, true);
    v.setUint16(OFF_HL, 0x014d, true);
    v.setUint16(OFF_SP, 0xfffe, true);
    v.setUint16(OFF_PC, 0x0100, true);
    s[OFF_JOYP_SEL] = 0x30;
    s[OFF_LCDC] = 0x91;
    s[OFF_STAT] = 0x85;
    s[OFF_BGP] = 0xfc;
    s[OFF_OBP0] = 0xff;
    s[OFF_OBP1] = 0xff;
    s[OFF_ROM_BANK] = 1;
    s[OFF_KEY1] = 0;
    s[OFF_INITIALIZED] = 1;
    if (this.romPubkey instanceof Uint8Array && this.romPubkey.length === 32) {
      s.set(this.romPubkey, OFF_ROM_PUBKEY);
    }
    if (this.authPubkey) {
      s.set(this.authPubkey.subarray(0, 16), OFF_AUTH_16);
    }
    return 0;
  }

  read8(addr, executed) {
    addr &= 0xffff;
    const s = this.state;
    if (addr < 0x4000) return this.rom[addr];
    if (addr < 0x8000) {
      const bank = s[OFF_ROM_BANK] % this.numBanks;
      return this.rom[(bank << 14) + (addr - 0x4000)];
    }
    if (addr < 0xa000) return s[OFF_VRAM + (addr - 0x8000)];
    if (addr < 0xc000) return 0xff;
    if (addr < 0xe000) return s[OFF_WRAM + (addr - 0xc000)];
    if (addr < 0xfe00) return s[OFF_WRAM + (addr - 0xe000)];
    if (addr < 0xfea0) return s[OFF_OAM + (addr - 0xfe00)];
    if (addr < 0xff00) return 0x00;
    this.state[OFF_LOOP_READ] = 1;
    if (addr < 0xff80) return this._readIO(addr, executed);
    if (addr < 0xffff) return s[OFF_HRAM + (addr - 0xff80)];
    return s[OFF_IE];
  }

  write8(addr, val) {
    addr &= 0xffff;
    this.state[OFF_LOOP_WRITE] = 1;
    val &= 0xff;
    const s = this.state;
    if (addr < 0x8000) {
      if (addr >= 0x2000 && addr < 0x4000 && this.isMbc1) {
        let b = val & 0x1f;
        if (b === 0) b = 1;
        s[OFF_ROM_BANK] = b % this.numBanks;
      }
      return;
    }
    if (addr < 0xa000) { s[OFF_VRAM + (addr - 0x8000)] = val; return; }
    if (addr < 0xc000) return;
    if (addr < 0xe000) { s[OFF_WRAM + (addr - 0xc000)] = val; return; }
    if (addr < 0xfe00) { s[OFF_WRAM + (addr - 0xe000)] = val; return; }
    if (addr < 0xfea0) { s[OFF_OAM + (addr - 0xfe00)] = val; return; }
    if (addr < 0xff00) return;
    if (addr < 0xff80) { this._writeIO(addr, val); return; }
    if (addr < 0xffff) { s[OFF_HRAM + (addr - 0xff80)] = val; return; }
    s[OFF_IE] = val;
  }

  _lyNow(executed) {
    const s = this.state;
    if ((s[OFF_LCDC] & 0x80) === 0) { s[OFF_LY] = 0; return 0; }
    if (this._haltFf) return s[OFF_LY];
    let ly = Math.floor((executed * 4) / 456);
    if (ly > 153) ly = 153;
    s[OFF_LY] = ly;
    return ly;
  }

  _readIO(addr, executed) {
    const s = this.state;
    switch (addr) {
      case 0xff00: {
        const sel = s[OFF_JOYP_SEL] & 0x30;
        const joy = s[OFF_JOYP_STATE];
        let res = 0xc0 | sel | 0x0f;
        if ((sel & 0x10) === 0) res &= ~(joy & 0x0f);
        if ((sel & 0x20) === 0) res &= ~((joy >> 4) & 0x0f);
        return res & 0xff;
      }
      case 0xff04: {
        const divCnt = (this.view.getUint16(OFF_DIV_COUNTER, true) + executed * 4) & 0xffff;
        return (divCnt >> 8) & 0xff;
      }
      case 0xff05: return s[OFF_TIMA];
      case 0xff06: return s[OFF_TMA];
      case 0xff07: return s[OFF_TAC] | 0xf8;
      case 0xff0f: return s[OFF_IF] | 0xe0;
      case 0xff40: return s[OFF_LCDC];
      case 0xff41: {
        const ly = this._lyNow(executed);
        const mode = ly >= 144 ? 1 : 0;
        const coinc = ly === s[OFF_LYC] ? 0x04 : 0;
        return (s[OFF_STAT] & 0x78) | 0x80 | coinc | mode;
      }
      case 0xff42: return s[OFF_SCY];
      case 0xff43: return s[OFF_SCX];
      case 0xff44: return this._lyNow(executed);
      case 0xff45: return s[OFF_LYC];
      case 0xff47: return s[OFF_BGP];
      case 0xff48: return s[OFF_OBP0];
      case 0xff49: return s[OFF_OBP1];
      case 0xff4a: return s[OFF_WY];
      case 0xff4b: return s[OFF_WX];
      case 0xff4d: return this.isCgb ? (s[OFF_KEY1] | 0x7e) : 0xff;
      default: return 0xff;
    }
  }

  _writeIO(addr, val) {
    const s = this.state;
    switch (addr) {
      case 0xff00: s[OFF_JOYP_SEL] = val & 0x30; break;
      case 0xff04: s[OFF_DIV] = 0; this.view.setUint16(OFF_DIV_COUNTER, 0, true); break;
      case 0xff05: s[OFF_TIMA] = val; break;
      case 0xff06: s[OFF_TMA] = val; break;
      case 0xff07: s[OFF_TAC] = val & 0x07; break;
      case 0xff0f: s[OFF_IF] = val & 0x1f; break;
      case 0xff40: s[OFF_LCDC] = val; break;
      case 0xff41: s[OFF_STAT] = val & 0x78; break;
      case 0xff42: s[OFF_SCY] = val; break;
      case 0xff43: s[OFF_SCX] = val; break;
      case 0xff45: s[OFF_LYC] = val; break;
      case 0xff46: {
        if (val < 0x80) {
          const src = val << 8;
          if (src < 0x4000) {
            s.set(this.rom.subarray(src, src + 160), OFF_OAM);
          } else {
            const bank = s[OFF_ROM_BANK] % this.numBanks;
            const base = (bank << 14) + (src - 0x4000);
            s.set(this.rom.subarray(base, base + 160), OFF_OAM);
          }
        } else if (val < 0xa0) {
          const src = OFF_VRAM + ((val - 0x80) << 8);
          s.copyWithin(OFF_OAM, src, src + 160);
        } else if (val >= 0xc0 && val < 0xe0) {
          const src = OFF_WRAM + ((val - 0xc0) << 8);
          s.copyWithin(OFF_OAM, src, src + 160);
        } else if (val >= 0xe0 && val < 0xf2) {
          const src = OFF_WRAM + ((val - 0xe0) << 8);
          s.copyWithin(OFF_OAM, src, src + 160);
        } else {
          s.fill(0xff, OFF_OAM, OFF_OAM + 160);
        }
        break;
      }
      case 0xff47: s[OFF_BGP] = val; break;
      case 0xff48: s[OFF_OBP0] = val; break;
      case 0xff49: s[OFF_OBP1] = val; break;
      case 0xff4a: s[OFF_WY] = val; break;
      case 0xff4b: s[OFF_WX] = val; break;
      case 0xff4d:
        if (this.isCgb) s[OFF_KEY1] = (s[OFF_KEY1] & 0x80) | (val & 0x01);
        break;
      default: break;
    }
  }

  stepFrame(joypadMask, maxInsns = 25000, renderPpu = 1) {
    const s = this.state;
    const v = this.view;
    const rom = this.rom;
    if (s[OFF_INITIALIZED] !== 1) return 4;

    s[OFF_JOYP_STATE] = joypadMask & 0xff;
    this._haltFf = 0;
    if (s[OFF_LY] >= 144) s[OFF_LY] = 0;

    let pc = v.getUint16(OFF_PC, true);
    let stepsLeft = maxInsns >>> 0;
    let inVblankIsr = 0;
    let vbFired = 0;
    let haltFf = 0;
    let executed = 0;
    let skipped = 0;
    let loopTgt = -1;
    let loopCnt = 0;
    s[OFF_LOOP_READ] = 0;
    s[OFF_LOOP_WRITE] = 0;

    if (s[OFF_HALTED] !== 0) {
      if ((s[OFF_IE] & 0x01) === 0) stepsLeft = 0;
      else s[OFF_HALTED] = 0;
    }

    const read8 = (a) => this.read8(a, executed);
    const write8 = (a, val) => this.write8(a, val);
    const fetch8 = () => {
      const b = pc < 0x4000 ? rom[pc] : read8(pc);
      pc = (pc + 1) & 0xffff;
      return b;
    };
    const fetch16 = () => {
      const lo = fetch8();
      const hi = fetch8();
      return lo | (hi << 8);
    };
    const push16 = (val) => {
      const lwSave = s[OFF_LOOP_WRITE];
      const sp = (v.getUint16(OFF_SP, true) - 2) & 0xffff;
      v.setUint16(OFF_SP, sp, true);
      write8(sp, val & 0xff);
      write8((sp + 1) & 0xffff, (val >> 8) & 0xff);
      s[OFF_LOOP_WRITE] = lwSave;
    };
    const maybeVblank = (newPc) => {
      if (s[OFF_EI_DELAY] !== 3) return newPc;
      const lr = s[OFF_LOOP_READ];
      const lw = s[OFF_LOOP_WRITE];
      s[OFF_LOOP_READ] = 0;
      s[OFF_LOOP_WRITE] = 0;
      if (newPc === loopTgt && lr !== 0 && lw === 0) loopCnt++;
      else loopCnt = 0;
      loopTgt = newPc;
      if (loopCnt >= 2 && lr !== 0 && lw === 0 && vbFired === 0
          && executed < 16416 && (s[OFF_LCDC] & 0x80) !== 0) {
        const skip = 16416 - executed;
        if (stepsLeft >= skip) {
          stepsLeft -= skip;
          skipped += skip;
          executed = 16416;
        }
      }
      if (vbFired === 0 && executed >= 16416 && (s[OFF_LCDC] & 0x80) !== 0) {
        vbFired = 1;
        s[OFF_IF] = (s[OFF_IF] | 0x01) & 0x1f;
        if ((s[OFF_IE] & 0x01) !== 0) {
          s[OFF_IME] = 0;
          s[OFF_EI_DELAY] = 0;
          s[OFF_IF] &= ~0x01;
          inVblankIsr = 1;
          push16(newPc);
          return 0x0040;
        }
      }
      return newPc;
    };
    const pop16 = () => {
      const sp = v.getUint16(OFF_SP, true);
      const lo = read8(sp);
      const hi = read8((sp + 1) & 0xffff);
      v.setUint16(OFF_SP, (sp + 2) & 0xffff, true);
      return lo | (hi << 8);
    };
    const getR8 = (idx) => (idx === 6 ? read8(v.getUint16(OFF_HL, true)) : s[REG8_OFF[idx]]);
    const setR8 = (idx, val) => {
      val &= 0xff;
      if (idx === 6) write8(v.getUint16(OFF_HL, true), val);
      else s[REG8_OFF[idx]] = val;
    };
    const checkCC = (cc) => {
      const f = s[OFF_F];
      if (cc === 0) return (f & 0x80) === 0;
      if (cc === 1) return (f & 0x80) !== 0;
      if (cc === 2) return (f & 0x10) === 0;
      return (f & 0x10) !== 0;
    };
    const doAlu = (aluOp, x) => {
      const a = s[OFF_A];
      const f = s[OFF_F];
      let res, nf;
      switch (aluOp) {
        case 0: {
          const sum = a + x;
          res = sum & 0xff;
          nf = (res === 0 ? 0x80 : 0) | (((a & 0xf) + (x & 0xf)) > 0xf ? 0x20 : 0) | (sum > 0xff ? 0x10 : 0);
          s[OFF_A] = res; s[OFF_F] = nf; break;
        }
        case 1: {
          const cy = (f >> 4) & 1;
          const sum = a + x + cy;
          res = sum & 0xff;
          nf = (res === 0 ? 0x80 : 0) | (((a & 0xf) + (x & 0xf) + cy) > 0xf ? 0x20 : 0) | (sum > 0xff ? 0x10 : 0);
          s[OFF_A] = res; s[OFF_F] = nf; break;
        }
        case 2: {
          const diff = a - x;
          res = diff & 0xff;
          nf = 0x40 | (res === 0 ? 0x80 : 0) | ((a & 0xf) < (x & 0xf) ? 0x20 : 0) | (a < x ? 0x10 : 0);
          s[OFF_A] = res; s[OFF_F] = nf; break;
        }
        case 3: {
          const cy = (f >> 4) & 1;
          const diff = a - x - cy;
          res = diff & 0xff;
          nf = 0x40 | (res === 0 ? 0x80 : 0) | ((a & 0xf) < (x & 0xf) + cy ? 0x20 : 0) | (a < x + cy ? 0x10 : 0);
          s[OFF_A] = res; s[OFF_F] = nf; break;
        }
        case 4:
          res = a & x; s[OFF_A] = res; s[OFF_F] = res === 0 ? 0xa0 : 0x20; break;
        case 5:
          res = a ^ x; s[OFF_A] = res; s[OFF_F] = res === 0 ? 0x80 : 0x00; break;
        case 6:
          res = a | x; s[OFF_A] = res; s[OFF_F] = res === 0 ? 0x80 : 0x00; break;
        default: {
          const diff = a - x;
          res = diff & 0xff;
          s[OFF_F] = 0x40 | (res === 0 ? 0x80 : 0) | ((a & 0xf) < (x & 0xf) ? 0x20 : 0) | (a < x ? 0x10 : 0);
          break;
        }
      }
    };

    while (stepsLeft > 0) {
      // EI delay state machine: EI_DELAY 0=IME off, 1/2=EI pending, 3=IME on (IRQ armed)
      let ed = s[OFF_EI_DELAY];
      if (ed !== 0 && ed !== 3) {
        ed -= 1;
        if (ed === 0) {
          s[OFF_IME] = 1;
          s[OFF_EI_DELAY] = 3;
        } else {
          s[OFF_EI_DELAY] = ed;
        }
      }

      stepsLeft--;
      executed++;
      const op = fetch8();

      if (ILLEGAL_OPS[op]) return 5;

      if (op >= 0x40 && op <= 0x7f) {
        if (op === 0x76) {
          const edh = s[OFF_EI_DELAY];
          if (edh !== 0 && edh !== 3) { s[OFF_IME] = 1; s[OFF_EI_DELAY] = 3; }
          if ((s[OFF_IE] & 0x01) !== 0 && inVblankIsr === 0) {
            s[OFF_LY] = 144;
            s[OFF_IF] = (s[OFF_IF] | 0x01) & 0x1f;
            haltFf = 1;
            vbFired = 1;
            this._haltFf = 1;
            if (s[OFF_IME] !== 0) {
              s[OFF_IME] = 0;
              s[OFF_EI_DELAY] = 0;
              s[OFF_IF] &= ~0x01;
              s[OFF_HALTED] = 0;
              push16(pc);
              pc = 0x0040;
              inVblankIsr = 1;
            } else {
              s[OFF_HALTED] = 0;
              break;
            }
          } else {
            s[OFF_HALTED] = 1;
            break;
          }
        } else {
          setR8((op >> 3) & 7, getR8(op & 7));
        }
      } else if (op >= 0x80 && op <= 0xbf) {
        doAlu((op >> 3) & 7, getR8(op & 7));
      } else if (op < 0x40) {
        const lo3 = op & 7;
        if (lo3 === 4) {
          const idx = (op >> 3) & 7;
          const val = getR8(idx);
          const res = (val + 1) & 0xff;
          setR8(idx, res);
          s[OFF_F] = (s[OFF_F] & 0x10) | (res === 0 ? 0x80 : 0) | ((val & 0xf) === 0xf ? 0x20 : 0);
        } else if (lo3 === 5) {
          const idx = (op >> 3) & 7;
          const val = getR8(idx);
          const res = (val - 1) & 0xff;
          setR8(idx, res);
          s[OFF_F] = (s[OFF_F] & 0x10) | 0x40 | (res === 0 ? 0x80 : 0) | ((val & 0xf) === 0 ? 0x20 : 0);
        } else if (lo3 === 6) {
          setR8((op >> 3) & 7, fetch8());
        } else if (lo3 === 1) {
          const rrOff = REG16_OFF[(op >> 4) & 3];
          if ((op & 0x08) === 0) {
            v.setUint16(rrOff, fetch16(), true);
          } else {
            const hl = v.getUint16(OFF_HL, true);
            const rr = v.getUint16(rrOff, true);
            const sum = hl + rr;
            v.setUint16(OFF_HL, sum & 0xffff, true);
            s[OFF_F] = (s[OFF_F] & 0x80) | (((hl & 0xfff) + (rr & 0xfff)) > 0xfff ? 0x20 : 0) | (sum > 0xffff ? 0x10 : 0);
          }
        } else if (lo3 === 2) {
          if (op === 0x02) write8(v.getUint16(OFF_BC, true), s[OFF_A]);
          else if (op === 0x12) write8(v.getUint16(OFF_DE, true), s[OFF_A]);
          else if (op === 0x22) { const hl = v.getUint16(OFF_HL, true); write8(hl, s[OFF_A]); v.setUint16(OFF_HL, (hl + 1) & 0xffff, true); }
          else if (op === 0x32) { const hl = v.getUint16(OFF_HL, true); write8(hl, s[OFF_A]); v.setUint16(OFF_HL, (hl - 1) & 0xffff, true); }
          else if (op === 0x0a) s[OFF_A] = read8(v.getUint16(OFF_BC, true));
          else if (op === 0x1a) s[OFF_A] = read8(v.getUint16(OFF_DE, true));
          else if (op === 0x2a) { const hl = v.getUint16(OFF_HL, true); s[OFF_A] = read8(hl); v.setUint16(OFF_HL, (hl + 1) & 0xffff, true); }
          else if (op === 0x3a) { const hl = v.getUint16(OFF_HL, true); s[OFF_A] = read8(hl); v.setUint16(OFF_HL, (hl - 1) & 0xffff, true); }
        } else if (lo3 === 3) {
          const rrOff = REG16_OFF[(op >> 4) & 3];
          v.setUint16(rrOff, (v.getUint16(rrOff, true) + ((op & 0x08) === 0 ? 1 : -1)) & 0xffff, true);
        } else if (lo3 === 0) {
          if (op === 0x00) {
            // NOP
          } else if (op === 0x08) {
            const a16 = fetch16();
            const sp = v.getUint16(OFF_SP, true);
            write8(a16, sp & 0xff);
            write8((a16 + 1) & 0xffff, (sp >> 8) & 0xff);
          } else if (op === 0x10) {
            if ((s[OFF_KEY1] & 1) !== 0) s[OFF_KEY1] = (s[OFF_KEY1] ^ 0x80) & 0x80;
            fetch8();
          } else if (op === 0x18) {
            const u = fetch8();
            pc = maybeVblank((pc + (u >= 128 ? u - 256 : u)) & 0xffff);
          } else {
            const u = fetch8();
            if (checkCC((op >> 3) & 3)) pc = maybeVblank((pc + (u >= 128 ? u - 256 : u)) & 0xffff);
          }
        } else {
          if (op === 0x07) {
            const a = s[OFF_A], c = a >> 7;
            s[OFF_A] = ((a << 1) | c) & 0xff; s[OFF_F] = c << 4;
          } else if (op === 0x0f) {
            const a = s[OFF_A], c = a & 1;
            s[OFF_A] = ((a >> 1) | (c << 7)) & 0xff; s[OFF_F] = c << 4;
          } else if (op === 0x17) {
            const a = s[OFF_A], oc = (s[OFF_F] >> 4) & 1, c = a >> 7;
            s[OFF_A] = ((a << 1) | oc) & 0xff; s[OFF_F] = c << 4;
          } else if (op === 0x1f) {
            const a = s[OFF_A], oc = (s[OFF_F] >> 4) & 1, c = a & 1;
            s[OFF_A] = ((a >> 1) | (oc << 7)) & 0xff; s[OFF_F] = c << 4;
          } else if (op === 0x27) {
            let a = s[OFF_A], f = s[OFF_F];
            if ((f & 0x40) === 0) {
              if ((f & 0x10) || a > 0x99) { a = (a + 0x60) & 0xff; f |= 0x10; }
              if ((f & 0x20) || (a & 0x0f) > 0x09) a = (a + 0x06) & 0xff;
            } else {
              if (f & 0x10) a = (a - 0x60) & 0xff;
              if (f & 0x20) a = (a - 0x06) & 0xff;
            }
            s[OFF_A] = a & 0xff;
            s[OFF_F] = (f & 0x50) | ((a & 0xff) === 0 ? 0x80 : 0);
          } else if (op === 0x2f) {
            s[OFF_A] ^= 0xff; s[OFF_F] = (s[OFF_F] & 0x90) | 0x60;
          } else if (op === 0x37) {
            s[OFF_F] = (s[OFF_F] & 0x80) | 0x10;
          } else if (op === 0x3f) {
            s[OFF_F] = (s[OFF_F] & 0x90) ^ 0x10;
          }
        }
      } else {
        const lo3 = op & 7;
        if (lo3 === 6) {
          doAlu((op >> 3) & 7, fetch8());
        } else if (lo3 === 7) {
          push16(pc); pc = op & 0x38;
        } else if (lo3 === 5) {
          if (op === 0xcd) { const a16 = fetch16(); push16(pc); pc = a16; }
          else push16(v.getUint16(PUSH16_OFF[(op >> 4) & 3], true));
        } else if (lo3 === 1) {
          if ((op & 0x0f) === 1) {
            let val = pop16();
            const rrI = (op >> 4) & 3;
            if (rrI === 3) val &= 0xfff0;
            v.setUint16(PUSH16_OFF[rrI], val, true);
          } else if (op === 0xc9) {
            pc = pop16();
          } else if (op === 0xd9) {
            pc = pop16();
            s[OFF_IME] = 1;
            s[OFF_EI_DELAY] = 3;
            if (inVblankIsr !== 0) break;
          } else if (op === 0xe9) {
            pc = v.getUint16(OFF_HL, true);
          } else if (op === 0xf9) {
            v.setUint16(OFF_SP, v.getUint16(OFF_HL, true), true);
          }
        } else if (lo3 === 0) {
          if (op < 0xe0) {
            if (checkCC((op >> 3) & 3)) pc = pop16();
          } else if (op === 0xe0) {
            write8(0xff00 | fetch8(), s[OFF_A]);
          } else if (op === 0xf0) {
            s[OFF_A] = read8(0xff00 | fetch8());
          } else if (op === 0xe8 || op === 0xf8) {
            const u = fetch8();
            const s8 = u >= 128 ? u - 256 : u;
            const sp = v.getUint16(OFF_SP, true);
            const res = (sp + s8) & 0xffff;
            s[OFF_F] = (((sp & 0xf) + (u & 0xf)) > 0xf ? 0x20 : 0) | (((sp & 0xff) + u) > 0xff ? 0x10 : 0);
            if (op === 0xe8) v.setUint16(OFF_SP, res, true);
            else v.setUint16(OFF_HL, res, true);
          }
        } else if (lo3 === 2) {
          if (op < 0xe0) {
            const a16 = fetch16();
            if (checkCC((op >> 3) & 3)) pc = maybeVblank(a16);
          } else if (op === 0xe2) write8(0xff00 | s[OFF_C], s[OFF_A]);
          else if (op === 0xf2) s[OFF_A] = read8(0xff00 | s[OFF_C]);
          else if (op === 0xea) write8(fetch16(), s[OFF_A]);
          else if (op === 0xfa) s[OFF_A] = read8(fetch16());
        } else if (lo3 === 3) {
          if (op === 0xc3) pc = maybeVblank(fetch16());
          else if (op === 0xf3) { s[OFF_IME] = 0; s[OFF_EI_DELAY] = 0; }
          else if (op === 0xfb) { s[OFF_EI_DELAY] = 2; }
          else if (op === 0xcb) {
            const cb = fetch8();
            const ridx = cb & 7;
            const val = getR8(ridx);
            const grp = cb >> 6;
            const sub = (cb >> 3) & 7;
            if (grp === 0) {
              let res, c, nf;
              if (sub === 0) { c = val >> 7; res = ((val << 1) | c) & 0xff; nf = (res === 0 ? 0x80 : 0) | (c << 4); }
              else if (sub === 1) { c = val & 1; res = ((val >> 1) | (c << 7)) & 0xff; nf = (res === 0 ? 0x80 : 0) | (c << 4); }
              else if (sub === 2) { const oc = (s[OFF_F] >> 4) & 1; c = val >> 7; res = ((val << 1) | oc) & 0xff; nf = (res === 0 ? 0x80 : 0) | (c << 4); }
              else if (sub === 3) { const oc = (s[OFF_F] >> 4) & 1; c = val & 1; res = ((val >> 1) | (oc << 7)) & 0xff; nf = (res === 0 ? 0x80 : 0) | (c << 4); }
              else if (sub === 4) { c = val >> 7; res = (val << 1) & 0xff; nf = (res === 0 ? 0x80 : 0) | (c << 4); }
              else if (sub === 5) { c = val & 1; res = (val >> 1) | (val & 0x80); nf = (res === 0 ? 0x80 : 0) | (c << 4); }
              else if (sub === 6) { res = ((val & 0x0f) << 4) | (val >> 4); nf = res === 0 ? 0x80 : 0; }
              else { c = val & 1; res = val >> 1; nf = (res === 0 ? 0x80 : 0) | (c << 4); }
              setR8(ridx, res);
              s[OFF_F] = nf;
            } else if (grp === 1) {
              const z = ((val >> sub) & 1) === 0 ? 0x80 : 0;
              s[OFF_F] = (s[OFF_F] & 0x10) | 0x20 | z;
            } else if (grp === 2) {
              setR8(ridx, val & ~(1 << sub));
            } else {
              setR8(ridx, val | (1 << sub));
            }
          }
        } else if (lo3 === 4) {
          const a16 = fetch16();
          if (checkCC((op >> 3) & 3)) { push16(pc); pc = a16; }
        }
      }
    }

    v.setUint16(OFF_PC, pc, true);
    const deltaT = executed * 4 + (haltFf ? 70224 : 0);
    v.setBigUint64(OFF_FRAME_COUNT, v.getBigUint64(OFF_FRAME_COUNT, true) + 1n, true);
    v.setBigUint64(OFF_TOTAL_INSNS, v.getBigUint64(OFF_TOTAL_INSNS, true) + BigInt(executed), true);
    v.setBigUint64(OFF_TOTAL_CYCLES, v.getBigUint64(OFF_TOTAL_CYCLES, true) + BigInt(deltaT), true);
    v.setUint32(OFF_LAST_INSNS, executed, true);
    s[OFF_LAST_HALT_FF] = haltFf;

    const divCnt = (v.getUint16(OFF_DIV_COUNTER, true) + executed * 4 + (haltFf ? 17556 : 0)) & 0xffff;
    v.setUint16(OFF_DIV_COUNTER, divCnt, true);
    s[OFF_DIV] = (divCnt >> 8) & 0xff;

    const tac = s[OFF_TAC];
    if (tac & 0x04) {
      const period = TIMER_PERIODS[tac & 3];
      const acc = v.getUint16(OFF_TIMA_COUNTER, true) + deltaT;
      const ticks = Math.floor(acc / period);
      v.setUint16(OFF_TIMA_COUNTER, acc % period, true);
      if (ticks > 0) {
        const rem = s[OFF_TIMA] + ticks;
        if (rem < 256) {
          s[OFF_TIMA] = rem;
        } else {
          s[OFF_IF] = (s[OFF_IF] | 0x04) & 0x1f;
          const tma = s[OFF_TMA];
          const span = 256 - tma;
          s[OFF_TIMA] = (tma + ((rem - 256) % span)) & 0xff;
        }
      }
    }

    this.lastRealInsns = executed - skipped;
    if (haltFf === 0) this._lyNow(executed);

    if (renderPpu !== 0) this.renderPpu();
    return 0;
  }

  renderPpu() {
    const s = this.state;
    const lcdc = s[OFF_LCDC];
    if ((lcdc & 0x80) === 0) {
      s.fill(0, OFF_FB, OFF_FB + FB_SIZE);
      return;
    }

    const bgp = s[OFF_BGP];
    const bgpMap = [bgp & 3, (bgp >> 2) & 3, (bgp >> 4) & 3, (bgp >> 6) & 3];
    const bgRaw = this.bgRaw;
    bgRaw.fill(0);
    s.fill(0, OFF_FB, OFF_FB + FB_SIZE);

    const tileXor = (lcdc & 0x10) ? 0 : 0x80;
    const tileBase = (lcdc & 0x10) ? 0 : 0x0800;

    if (lcdc & 0x01) {
      const bgMap = (lcdc & 0x08) ? 0x1c00 : 0x1800;
      const scy = s[OFF_SCY];
      const scx = s[OFF_SCX];
      for (let y = 0; y < FB_HEIGHT; y++) {
        const sy = (y + scy) & 0xff;
        const tileRow = (sy >> 3) * 32;
        const fineY2 = (sy & 7) * 2;
        const fbRow = OFF_FB + y * FB_STRIDE;
        const rawRow = y * FB_WIDTH;
        for (let x = 0; x < FB_WIDTH; x++) {
          const sx = (x + scx) & 0xff;
          const tid = s[OFF_VRAM + bgMap + tileRow + (sx >> 3)];
          const toff = OFF_VRAM + tileBase + ((tid ^ tileXor) << 4) + fineY2;
          const bit = 7 - (sx & 7);
          const cid = ((s[toff] >> bit) & 1) | (((s[toff + 1] >> bit) & 1) << 1);
          bgRaw[rawRow + x] = cid;
          s[fbRow + (x >> 2)] |= bgpMap[cid] << (6 - 2 * (x & 3));
        }
      }

      if (lcdc & 0x20) {
        const wy = s[OFF_WY];
        const wx = s[OFF_WX];
        if (wy < FB_HEIGHT && wx <= 166) {
          const winMap = (lcdc & 0x40) ? 0x1c00 : 0x1800;
          const wx0 = wx - 7;
          const xStart = wx0 > 0 ? wx0 : 0;
          for (let y = wy; y < FB_HEIGHT; y++) {
            const winY = y - wy;
            const tileRow = (winY >> 3) * 32;
            const fineY2 = (winY & 7) * 2;
            const fbRow = OFF_FB + y * FB_STRIDE;
            const rawRow = y * FB_WIDTH;
            for (let x = xStart; x < FB_WIDTH; x++) {
              const winX = x - wx0;
              const tid = s[OFF_VRAM + winMap + tileRow + (winX >> 3)];
              const toff = OFF_VRAM + tileBase + ((tid ^ tileXor) << 4) + fineY2;
              const bit = 7 - (winX & 7);
              const cid = ((s[toff] >> bit) & 1) | (((s[toff + 1] >> bit) & 1) << 1);
              bgRaw[rawRow + x] = cid;
              const bIdx = fbRow + (x >> 2);
              const shift = 6 - 2 * (x & 3);
              s[bIdx] = (s[bIdx] & ~(3 << shift)) | (bgpMap[cid] << shift);
            }
          }
        }
      }
    }

    if (lcdc & 0x02) {
      const obp0 = s[OFF_OBP0];
      const obp1 = s[OFF_OBP1];
      const spriteH = (lcdc & 0x04) ? 16 : 8;
      for (let i = 39; i >= 0; i--) {
        const sy = s[OFF_OAM + i * 4];
        const sx = s[OFF_OAM + i * 4 + 1];
        if (sy === 0 || sy >= 160 || sx === 0 || sx >= 168) continue;
        const tile = s[OFF_OAM + i * 4 + 2];
        const attr = s[OFF_OAM + i * 4 + 3];
        const y0 = sy - 16;
        const x0 = sx - 8;
        const pal = (attr & 0x10) ? obp1 : obp0;
        const xflip = (attr & 0x20) !== 0;
        const yflip = (attr & 0x40) !== 0;
        const bgPrio = (attr & 0x80) !== 0;
        for (let row = 0; row < spriteH; row++) {
          const py = y0 + row;
          if (py < 0 || py >= FB_HEIGHT) continue;
          let trow = yflip ? (spriteH - 1 - row) : row;
          let tidx;
          if (spriteH === 16) {
            tidx = (tile & 0xfe) + (trow >= 8 ? 1 : 0);
            trow &= 7;
          } else {
            tidx = tile;
          }
          const toff = OFF_VRAM + (tidx << 4) + (trow << 1);
          const lo = s[toff];
          const hi = s[toff + 1];
          if ((lo | hi) === 0) continue;
          const fbRow = OFF_FB + py * FB_STRIDE;
          const rawRow = py * FB_WIDTH;
          for (let col = 0; col < 8; col++) {
            const px = x0 + col;
            if (px < 0 || px >= FB_WIDTH) continue;
            const bit = xflip ? col : (7 - col);
            const cid = ((lo >> bit) & 1) | (((hi >> bit) & 1) << 1);
            if (cid === 0) continue;
            if (bgPrio && bgRaw[rawRow + px] !== 0) continue;
            const shade = (pal >> (cid * 2)) & 3;
            const bIdx = fbRow + (px >> 2);
            const shift = 6 - 2 * (px & 3);
            s[bIdx] = (s[bIdx] & ~(3 << shift)) | (shade << shift);
          }
        }
      }
    }
  }

  /** Write 160x144 RGBA pixels directly into an ImageData.data Uint8ClampedArray. */
  renderToRgba(rgbaOut) {
    const s = this.state;
    let p = 0;
    for (let i = 0; i < FB_SIZE; i++) {
      const b = s[OFF_FB + i];
      const c0 = DMG_PALETTE_RGBA[(b >> 6) & 3];
      const c1 = DMG_PALETTE_RGBA[(b >> 4) & 3];
      const c2 = DMG_PALETTE_RGBA[(b >> 2) & 3];
      const c3 = DMG_PALETTE_RGBA[b & 3];
      rgbaOut[p++] = c0[0]; rgbaOut[p++] = c0[1]; rgbaOut[p++] = c0[2]; rgbaOut[p++] = 255;
      rgbaOut[p++] = c1[0]; rgbaOut[p++] = c1[1]; rgbaOut[p++] = c1[2]; rgbaOut[p++] = 255;
      rgbaOut[p++] = c2[0]; rgbaOut[p++] = c2[1]; rgbaOut[p++] = c2[2]; rgbaOut[p++] = 255;
      rgbaOut[p++] = c3[0]; rgbaOut[p++] = c3[1]; rgbaOut[p++] = c3[2]; rgbaOut[p++] = 255;
    }
  }

  getWramSlice(offset, len) {
    return this.state.subarray(OFF_WRAM + offset, OFF_WRAM + offset + len);
  }

  getTotalInsns() {
    return Number(this.view.getBigUint64(OFF_TOTAL_INSNS, true));
  }
}

// ---------------------------------------------------------------------------
// Compact Zero-RLE StateAcct wire format: 128 B header + RLE(raw[128..16800]).
// The 5,760 B framebuffer (OFF_FB..STATE_SIZE) is omitted on-chain and rebuilt
// locally from VRAM/OAM/LCD registers by renderPpuInPlace().
// ---------------------------------------------------------------------------

/**
 * Unpack a full 22,560 B StateAcct or a compact 8,192..22,559 B Zero-RLE StateAcct
 * into a fresh 22,560 B Uint8Array. The returned array carries `.wasCompact`.
 */
export function unpackStateBytes(input) {
  const bytes = input instanceof Uint8Array ? input : new Uint8Array(input);
  if (!bytes || bytes.length < COMPACT_STATE_SIZE) {
    throw new Error(`Invalid StateAcct length: ${bytes ? bytes.length : 0} (expected ${COMPACT_STATE_SIZE} or ${STATE_SIZE})`);
  }
  const out = new Uint8Array(STATE_SIZE);
  if (bytes.length >= STATE_SIZE) {
    out.set(bytes.subarray(0, STATE_SIZE), 0);
    out.wasCompact = false;
    return out;
  }
  out.set(bytes.subarray(0, 128), 0);
  let pos = 128;
  let dst = 128;
  while (pos < bytes.length && dst < OFF_FB) {
    const b = bytes[pos++];
    if (b !== 0) {
      out[dst++] = b;
    } else {
      if (pos >= bytes.length) throw new Error('Truncated compact StateAcct RLE');
      const run = bytes[pos++];
      if (run === 0) break;
      if (dst + run > OFF_FB) throw new Error('Compact StateAcct RLE overflow');
      dst += run;
    }
  }
  out.wasCompact = true;
  return out;
}

/**
 * Pack a full 22,560 B StateAcct into a compact Zero-RLE buffer (default 8,192 B).
 * Header 0..128 is copied verbatim; raw[128..16800] is run-length encoded with
 * `[0, run]` escapes (run 1..255), terminated by `[0, 0]` when trailing zeros exist.
 */
export function packCompactState(input, outSize = COMPACT_STATE_SIZE) {
  const raw = input instanceof Uint8Array ? input : new Uint8Array(input);
  if (!raw || raw.length < STATE_SIZE) {
    throw new Error(`Invalid StateAcct length: ${raw ? raw.length : 0} (expected ${STATE_SIZE})`);
  }
  const out = new Uint8Array(outSize);
  out.set(raw.subarray(0, 128), 0);
  let end = OFF_FB;
  while (end > 128 && raw[end - 1] === 0) end--;
  let src = 128;
  let pos = 128;
  while (src < end) {
    if (pos >= outSize) throw new Error('Compact StateAcct RLE overflow');
    const b = raw[src];
    if (b !== 0) {
      out[pos++] = b;
      src++;
    } else {
      let run = 1;
      while (run < 255 && src + run < end && raw[src + run] === 0) run++;
      if (pos + 1 >= outSize) throw new Error('Compact StateAcct RLE overflow');
      out[pos++] = 0;
      out[pos++] = run;
      src += run;
    }
  }
  if (end < OFF_FB || pos + 2 <= outSize) {
    if (pos + 2 > outSize) throw new Error('Compact StateAcct RLE overflow');
    out[pos++] = 0;
    out[pos++] = 0;
  }
  return out;
}

let ppuScratchGb = null;

/**
 * Rebuild the exact 5,760 B DMG LCD framebuffer in `state22560[OFF_FB..OFF_FB+FB_SIZE]`
 * from VRAM/OAM/LCD registers using the single GameBoy.renderPpu implementation.
 * Used for compact StateAccts whose framebuffer is omitted on-chain.
 */
export function renderPpuInPlace(state22560) {
  if (!(state22560 instanceof Uint8Array) || state22560.length !== STATE_SIZE) {
    throw new Error(`renderPpuInPlace requires a ${STATE_SIZE}-byte Uint8Array`);
  }
  if (!ppuScratchGb) ppuScratchGb = new GameBoy(new Uint8Array(0));
  ppuScratchGb.state = state22560;
  ppuScratchGb.renderPpu();
  return state22560;
}
