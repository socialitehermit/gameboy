"""Single source of truth for sbpf-gameboy memory layout, registers, constants, and DMG palette."""

# Magic bytes in StateAcct header ("GBDMG001")
MAGIC_BYTES = b"GBDMG001"
MAGIC_U64 = int.from_bytes(MAGIC_BYTES, "little")

# Account minimum/maximum sizes
MIN_ROM_SIZE = 2048   # 2 KB minimum compact ROM (padded with 0x00 on read)
ROM_SIZE = 32768      # 32 KB standard .gb ROM (MBC0 or MBC1)
MAX_ROM_SIZE = 524288 # 512 KB maximum (32 banks of 16 KB)

# StateAcct layout (all offsets fit in signed i16 <= 32767!)
HDR_SIZE = 128

# Header fields (128 B: 0x00..0x7F)
OFF_MAGIC        = 0    # u64 ("GBDMG001")
OFF_C            = 8    # u8  | u16 LE at +8  = BC
OFF_B            = 9    # u8  |
OFF_BC           = 8    # u16 LE
OFF_E            = 10   # u8  | u16 LE at +10 = DE
OFF_D            = 11   # u8  |
OFF_DE           = 10   # u16 LE
OFF_L            = 12   # u8  | u16 LE at +12 = HL
OFF_H            = 13   # u8  |
OFF_HL           = 12   # u16 LE
OFF_F            = 14   # u8  | u16 LE at +14 = AF
OFF_A            = 15   # u8  |
OFF_AF           = 14   # u16 LE
OFF_SP           = 16   # u16 LE
OFF_PC           = 18   # u16 LE
OFF_IME          = 20   # u8 (0/1)
OFF_HALTED       = 21   # u8 (0/1)
OFF_EI_DELAY     = 22   # u8 (0/1/2)
OFF_JOYP_SEL     = 23   # u8 (bits 4..5 of 0xFF00)
OFF_LY           = 24   # u8 (0xFF44)
OFF_LYC          = 25   # u8 (0xFF45)
OFF_DIV          = 26   # u8 (0xFF04)
OFF_TIMA         = 27   # u8 (0xFF05)
OFF_TMA          = 28   # u8 (0xFF06)
OFF_TAC          = 29   # u8 (0xFF07)
OFF_IF           = 30   # u8 (0xFF0F)
OFF_IE           = 31   # u8 (0xFFFF)
OFF_LCDC         = 32   # u8 (0xFF40)
OFF_STAT         = 33   # u8 (0xFF41)
OFF_SCY          = 34   # u8 (0xFF42)
OFF_SCX          = 35   # u8 (0xFF43)
OFF_BGP          = 36   # u8 (0xFF47)
OFF_OBP0         = 37   # u8 (0xFF48)
OFF_OBP1         = 38   # u8 (0xFF49)
OFF_WY           = 39   # u8 (0xFF4A)
OFF_WX           = 40   # u8 (0xFF4B)
OFF_JOYP_STATE   = 41   # u8 (active-high: b0=R, b1=L, b2=U, b3=D, b4=A, b5=B, b6=Sel, b7=Start)
OFF_ROM_BANK     = 42   # u8 (active MBC1 ROM bank for 0x4000..0x7FFF, init 1)
OFF_KEY1         = 43   # u8 (GBC KEY1 0xFF4D: bit7=current speed, bit0=armed switch)
OFF_DIV_COUNTER  = 44   # u16 (high byte = DIV)
OFF_TIMA_COUNTER = 46   # u16
OFF_FRAME_COUNT  = 48   # u64
OFF_TOTAL_INSNS  = 56   # u64
OFF_TOTAL_CYCLES = 64   # u64
OFF_LAST_INSNS   = 72   # u32
OFF_LAST_HALT_FF = 76   # u8
OFF_INITIALIZED  = 77   # u8
OFF_LOOP_READ    = 78   # u8 (idle-loop detector: IO/HRAM read since last armed branch)
OFF_LOOP_WRITE   = 79   # u8 (idle-loop detector: memory write since last armed branch)
OFF_ROM_PUBKEY   = 80   # 32 B: Pubkey of Account 0 RomAcct pinned at IX_INIT
OFF_AUTH_16      = 112  # 16 B: first 16 B of Account 2 AuthoritySigner Pubkey (0 = 2-account mode)

# Contiguous guest memory regions in StateAcct
VRAM_SIZE  = 8192   # 0x8000..0x9FFF
WRAM_SIZE  = 8192   # 0xC000..0xDFFF
OAM_SIZE   = 160    # 0xFE00..0xFE9F
HRAM_SIZE  = 128    # 0xFF80..0xFFFF (0xFFFF stored in OFF_IE)
FB_WIDTH   = 160
FB_HEIGHT  = 144
FB_PIXELS  = FB_WIDTH * FB_HEIGHT  # 23,040
FB_STRIDE  = FB_WIDTH // 4         # 40 bytes per scanline (4 pixels/byte, 2bpp)
FB_SIZE    = FB_STRIDE * FB_HEIGHT # 5,760 bytes

OFF_VRAM   = HDR_SIZE                      # 128
OFF_WRAM   = OFF_VRAM + VRAM_SIZE          # 8,320
OFF_OAM    = OFF_WRAM + WRAM_SIZE          # 16,512
OFF_HRAM   = OFF_OAM  + OAM_SIZE           # 16,672
OFF_FB     = OFF_HRAM + HRAM_SIZE          # 16,800
STATE_SIZE = OFF_FB   + FB_SIZE            # 22,560
# Compact Zero-RLE StateAcct: 128 B raw header + RLE(16,672 B payload, no FB).
# Fits 8 KB (0.0216 SOL rent) while remaining lossless for Header+VRAM+WRAM+OAM+HRAM.
COMPACT_STATE_SIZE = 8192

# Instruction opcodes
IX_INIT            = 0
IX_WRITE_ROM_CHUNK = 1
IX_STEP_FRAME      = 2
IX_CLOSE_ACCT      = 3

# Error codes
ERR_BAD_IX     = 1
ERR_BAD_ACCT   = 2
ERR_BAD_ROM    = 3
ERR_UNINIT     = 4
ERR_ILLEGAL_OP = 5

# Joypad button bitmasks (active-HIGH in StepFrame joypad_mask & StateAcct.JOYP_STATE)
BTN_RIGHT  = 0x01
BTN_LEFT   = 0x02
BTN_UP     = 0x04
BTN_DOWN   = 0x08
BTN_A      = 0x10
BTN_B      = 0x20
BTN_SELECT = 0x40
BTN_START  = 0x80

# Official 48-byte Game Boy boot logo at 0x0104..0x0133
NINTENDO_LOGO = bytes([
    0xCE, 0xED, 0x66, 0x66, 0xCC, 0x0D, 0x00, 0x0B,
    0x03, 0x73, 0x00, 0x83, 0x00, 0x0C, 0x00, 0x0D,
    0x00, 0x08, 0x11, 0x1F, 0x88, 0x89, 0x00, 0x0E,
    0xDC, 0xCC, 0x6E, 0xE6, 0xDD, 0xDD, 0xD9, 0x99,
    0xBB, 0xBB, 0x67, 0x63, 0x6E, 0x0E, 0xEC, 0xCC,
    0xDD, 0xDC, 0x99, 0x9F, 0xBB, 0xB9, 0x33, 0x3E,
])

# Classic DMG olive-green 4-shade palette (0 = lightest -> 3 = darkest)
DMG_PALETTE = [
    (0x9B, 0xBC, 0x0F),  # 0: #9bbc0f (lightest)
    (0x8B, 0xAC, 0x0F),  # 1: #8bac0f (light)
    (0x30, 0x62, 0x30),  # 2: #306230 (dark)
    (0x0F, 0x38, 0x0F),  # 3: #0f380f (darkest)
]

# Post-boot DMG register initial values
DMG_INIT_AF   = 0x01B0
DMG_INIT_BC   = 0x0013
DMG_INIT_DE   = 0x00D8
DMG_INIT_HL   = 0x014D
DMG_INIT_SP   = 0xFFFE
DMG_INIT_PC   = 0x0100
DMG_INIT_LCDC = 0x91
DMG_INIT_STAT = 0x85
DMG_INIT_BGP  = 0xFC
DMG_INIT_OBP0 = 0xFF
DMG_INIT_OBP1 = 0xFF

# Timing constants (deterministic per-step & HALT-to-VBlank)
T_CYCLES_PER_INSN  = 4
T_CYCLES_PER_FRAME = 70224
DIV_DELTA_VBLANK   = 17556  # 70224 / 4

# Illegal LR35902 opcodes
ILLEGAL_OPCODES = frozenset({0xD3, 0xDB, 0xDD, 0xE3, 0xE4, 0xEB, 0xEC, 0xED, 0xF4, 0xFC, 0xFD})


def calc_header_checksum(rom: bytes | bytearray) -> int:
    """Compute standard Game Boy 0x014D header checksum over 0x0134..0x014C."""
    x = 0
    for addr in range(0x0134, 0x014D):
        x = (x - rom[addr] - 1) & 0xFF
    return x


def calc_global_checksum(rom: bytes | bytearray) -> int:
    """Compute standard Game Boy 16-bit global checksum (excluding 0x014E..0x014F)."""
    s = 0
    for i, b in enumerate(rom):
        if i != 0x014E and i != 0x014F:
            s = (s + b) & 0xFFFF
    return s


def pack_compact_state(raw_state: bytes | bytearray, out_size: int = COMPACT_STATE_SIZE) -> bytes:
    """Encode raw StateAcct[0..OFF_FB] into Compact Zero-RLE wire format (exact on-chain mirror).

    Layout: raw 128 B header + Zero-Run RLE of raw_state[128..16800]:
      - non-zero byte b -> literal b
      - zero run length 1..255 -> 0x00, run
      - EOF -> 0x00, 0x00 (remaining decoded payload bytes are zero)
    Trailing zero bytes are stripped before RLE encoding. Raises ValueError (ERR_BAD_ACCT)
    when the encoded stream does not fit in `out_size`.
    """
    if len(raw_state) < OFF_FB:
        raise ValueError("ERR_BAD_ACCT: raw_state shorter than OFF_FB")
    if out_size < HDR_SIZE:
        raise ValueError("ERR_BAD_ACCT: out_size smaller than header")
    out = bytearray(out_size)
    out[:HDR_SIZE] = raw_state[:HDR_SIZE]

    end = OFF_FB
    while end > HDR_SIZE and raw_state[end - 1] == 0:
        end -= 1

    src = HDR_SIZE
    out_pos = HDR_SIZE
    while src < end:
        b = raw_state[src]
        if b != 0:
            if out_pos >= out_size:
                raise ValueError("ERR_BAD_ACCT: compact state overflow")
            out[out_pos] = b
            out_pos += 1
            src += 1
        else:
            run = 1
            while src + run < end and raw_state[src + run] == 0 and run < 255:
                run += 1
            if out_pos + 2 > out_size:
                raise ValueError("ERR_BAD_ACCT: compact state overflow")
            out[out_pos] = 0
            out[out_pos + 1] = run
            out_pos += 2
            src += run

    if end < OFF_FB:
        if out_pos + 2 > out_size:
            raise ValueError("ERR_BAD_ACCT: compact state overflow")
        out[out_pos] = 0
        out[out_pos + 1] = 0
    elif out_pos + 2 <= out_size:
        out[out_pos] = 0
        out[out_pos + 1] = 0
    return bytes(out)


def unpack_compact_state(buf: bytes | bytearray) -> bytearray:
    """Decode Compact Zero-RLE StateAcct into a 22,560 B raw StateAcct bytearray (FB zeroed).

    Raises ValueError (ERR_BAD_ACCT) on truncated zero-run (trailing 0x00 with no length byte)
    or a zero-run overflowing OFF_FB (16,800).
    """
    acct_len = len(buf)
    if acct_len < HDR_SIZE:
        raise ValueError("ERR_BAD_ACCT: compact state shorter than header")
    raw = bytearray(STATE_SIZE)
    raw[:HDR_SIZE] = buf[:HDR_SIZE]
    pos = HDR_SIZE
    dst = HDR_SIZE
    while pos < acct_len and dst < OFF_FB:
        b = buf[pos]
        pos += 1
        if b != 0:
            raw[dst] = b
            dst += 1
        else:
            if pos >= acct_len:
                raise ValueError("ERR_BAD_ACCT: truncated zero-run")
            run = buf[pos]
            pos += 1
            if run == 0:
                break
            if dst + run > OFF_FB:
                raise ValueError("ERR_BAD_ACCT: zero-run overflow")
            dst += run
    return raw
