#!/usr/bin/env python3
"""Minimal, exact sBPF v3 assembler & ELF emitter for Solana Agave 4.5.0."""
import struct

# Syscall murmur3_32(name, 0) hashes (u32 -> signed i32 for call imm)
def murmur3_32(data: bytes, seed: int = 0) -> int:
    c1, c2 = 0xcc9e2d51, 0x1b873593
    h1 = seed & 0xffffffff
    nblocks = len(data) // 4
    for i in range(nblocks):
        k1 = struct.unpack_from("<I", data, i * 4)[0]
        k1 = (k1 * c1) & 0xffffffff
        k1 = ((k1 << 15) | (k1 >> 17)) & 0xffffffff
        k1 = (k1 * c2) & 0xffffffff
        h1 ^= k1
        h1 = ((h1 << 13) | (h1 >> 19)) & 0xffffffff
        h1 = (h1 * 5 + 0xe6546b64) & 0xffffffff
    tail = data[nblocks * 4:]
    k1 = 0
    if len(tail) == 3: k1 ^= tail[2] << 16
    if len(tail) >= 2: k1 ^= tail[1] << 8
    if len(tail) >= 1:
        k1 ^= tail[0]
        k1 = (k1 * c1) & 0xffffffff
        k1 = ((k1 << 15) | (k1 >> 17)) & 0xffffffff
        k1 = (k1 * c2) & 0xffffffff
        h1 ^= k1
    h1 ^= len(data)
    h1 ^= (h1 >> 16)
    h1 = (h1 * 0x85ebca6b) & 0xffffffff
    h1 ^= (h1 >> 13)
    h1 = (h1 * 0xc2b2ae35) & 0xffffffff
    h1 ^= (h1 >> 16)
    return h1

SYSCALLS = {
    name: struct.unpack("<i", struct.pack("<I", murmur3_32(name.encode())))[0]
    for name in [
        "sol_sha256", "sol_keccak256", "sol_blake3", "sol_poseidon",
        "sol_memcpy_", "sol_memmove_", "sol_memset_", "sol_memcmp_",
        "sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_data",
        "sol_set_return_data", "sol_get_return_data",
        "sol_invoke_signed_c", "sol_invoke_signed_rust",
        "sol_create_program_address", "sol_try_find_program_address",
        "sol_get_sysvar", "sol_panic_", "abort",
    ]
}

def insn(op: int, dst: int = 0, src: int = 0, off: int = 0, imm: int = 0) -> bytes:
    regs = ((src & 0xf) << 4) | (dst & 0xf)
    return struct.pack("<BBhi", op, regs, off, imm)

class Asm:
    """Straight-to-bytes sBPF v3 assembler with labels and fixups."""
    def __init__(self):
        self.code = bytearray()
        self.rodata = bytearray()
        self.labels = {}      # name -> byte offset in .text
        self.fixups = []      # (byte_off_in_code, kind, label)
        self.ro_fixups = []   # (byte_off_in_rodata, label)

    def pc(self) -> int:
        return len(self.code)

    def vaddr(self, byte_off: int) -> int:
        return 0x100000000 + byte_off

    def label(self, name: str):
        assert name not in self.labels, f"Duplicate label {name}"
        self.labels[name] = len(self.code)

    def ro_align(self, align: int = 8):
        rem = len(self.rodata) % align
        if rem:
            self.rodata.extend(b"\x00" * (align - rem))

    def ro_bytes(self, data: bytes, align: int = 8) -> int:
        self.ro_align(align)
        off = len(self.rodata)
        self.rodata.extend(data)
        return off

    def ro_u64s(self, vals, align: int = 8) -> int:
        self.ro_align(align)
        off = len(self.rodata)
        for v in vals:
            self.rodata.extend(struct.pack("<Q", v & 0xffffffffffffffff))
        return off

    def ro_label_ptr(self, label: str) -> int:
        self.ro_align(8)
        off = len(self.rodata)
        self.ro_fixups.append((off, label))
        self.rodata.extend(b"\x00" * 8)
        return off

    def emit(self, b: bytes):
        self.code.extend(b)

    # ALU64 imm / reg
    def add64_i(self, d, imm): self.emit(insn(0x07, d, 0, 0, imm))
    def add64_r(self, d, s):   self.emit(insn(0x0f, d, s, 0, 0))
    def sub64_i(self, d, imm): self.emit(insn(0x17, d, 0, 0, imm))
    def sub64_r(self, d, s):   self.emit(insn(0x1f, d, s, 0, 0))
    def mul64_i(self, d, imm): self.emit(insn(0x27, d, 0, 0, imm))  # sBPF v2/v3: note check opcode!
    def mul64_r(self, d, s):   self.emit(insn(0x2f, d, s, 0, 0))
    def div64_i(self, d, imm): self.emit(insn(0x37, d, 0, 0, imm))
    def div64_r(self, d, s):   self.emit(insn(0x3f, d, s, 0, 0))
    def or64_i(self, d, imm):  self.emit(insn(0x47, d, 0, 0, imm))
    def or64_r(self, d, s):    self.emit(insn(0x4f, d, s, 0, 0))
    def and64_i(self, d, imm): self.emit(insn(0x57, d, 0, 0, imm))
    def and64_r(self, d, s):   self.emit(insn(0x5f, d, s, 0, 0))
    def lsh64_i(self, d, imm): self.emit(insn(0x67, d, 0, 0, imm))
    def lsh64_r(self, d, s):   self.emit(insn(0x6f, d, s, 0, 0))
    def rsh64_i(self, d, imm): self.emit(insn(0x77, d, 0, 0, imm))
    def rsh64_r(self, d, s):   self.emit(insn(0x7f, d, s, 0, 0))
    def mod64_i(self, d, imm): self.emit(insn(0x97, d, 0, 0, imm))
    def mod64_r(self, d, s):   self.emit(insn(0x9f, d, s, 0, 0))
    def xor64_i(self, d, imm): self.emit(insn(0xa7, d, 0, 0, imm))
    def xor64_r(self, d, s):   self.emit(insn(0xaf, d, s, 0, 0))
    def mov64_i(self, d, imm): self.emit(insn(0xb7, d, 0, 0, imm))
    def mov64_r(self, d, s):   self.emit(insn(0xbf, d, s, 0, 0))
    def arsh64_i(self, d, imm):self.emit(insn(0xc7, d, 0, 0, imm))
    def arsh64_r(self, d, s):  self.emit(insn(0xcf, d, s, 0, 0))

    # ALU32 (selected)
    def mod32_i(self, d, imm): self.emit(insn(0x94, d, 0, 0, imm))
    def mov32_i(self, d, imm): self.emit(insn(0xb4, d, 0, 0, imm))
    def mov32_r(self, d, s):   self.emit(insn(0xbc, d, s, 0, 0))
    def add32_i(self, d, imm): self.emit(insn(0x04, d, 0, 0, imm))
    def add32_r(self, d, s):   self.emit(insn(0x0c, d, s, 0, 0))
    def sub32_i(self, d, imm): self.emit(insn(0x14, d, 0, 0, imm))
    def sub32_r(self, d, s):   self.emit(insn(0x1c, d, s, 0, 0))
    def lsh32_i(self, d, imm): self.emit(insn(0x64, d, 0, 0, imm))
    def rsh32_i(self, d, imm): self.emit(insn(0x74, d, 0, 0, imm))
    def and32_i(self, d, imm): self.emit(insn(0x54, d, 0, 0, imm))

    # Endian swap
    def be16(self, d): self.emit(insn(0xdc, d, 0, 0, 16))
    def be32(self, d): self.emit(insn(0xdc, d, 0, 0, 32))
    def be64(self, d): self.emit(insn(0xdc, d, 0, 0, 64))

    # lddw (64-bit immediate, 16 bytes, 1 CU!)
    def lddw(self, d, val: int):
        v = val & 0xffffffffffffffff
        lo = struct.unpack("<i", struct.pack("<I", v & 0xffffffff))[0]
        hi = struct.unpack("<i", struct.pack("<I", (v >> 32) & 0xffffffff))[0]
        self.emit(insn(0x18, d, 0, 0, lo))
        self.emit(insn(0x00, 0, 0, 0, hi))

    # Memory loads (v3: ldx = 0x71/0x69/0x61/0x79! Verified from gal_5/glitch_10 disasm!)
    def ldxb(self, d, s, off=0):  self.emit(insn(0x71, d, s, off, 0))
    def ldxh(self, d, s, off=0):  self.emit(insn(0x69, d, s, off, 0))
    def ldxw(self, d, s, off=0):  self.emit(insn(0x61, d, s, off, 0))
    def ldxdw(self, d, s, off=0): self.emit(insn(0x79, d, s, off, 0))

    # Memory stores (reg)
    def stxb(self, d, off, s):  self.emit(insn(0x73, d, s, off, 0))
    def stxh(self, d, off, s):  self.emit(insn(0x6b, d, s, off, 0))
    def stxw(self, d, off, s):  self.emit(insn(0x63, d, s, off, 0))
    def stxdw(self, d, off, s): self.emit(insn(0x7b, d, s, off, 0))

    # Memory stores (imm)
    def stb(self, d, off, imm):  self.emit(insn(0x72, d, 0, off, imm))
    def sth(self, d, off, imm):  self.emit(insn(0x6a, d, 0, off, imm))
    def stw(self, d, off, imm):  self.emit(insn(0x62, d, 0, off, imm))
    def stdw(self, d, off, imm): self.emit(insn(0x7a, d, 0, off, imm))

    # Jumps (relative in 8-byte instruction units!)
    def _jmp(self, op, d, s, label, imm=0):
        self.fixups.append((len(self.code), "jmp16", label))
        self.emit(insn(op, d, s, 0, imm))

    def ja(self, label):          self._jmp(0x05, 0, 0, label, 0)
    def jeq_i(self, d, imm, lbl): self._jmp(0x15, d, 0, lbl, imm)
    def jeq_r(self, d, s, lbl):   self._jmp(0x1d, d, s, lbl, 0)
    def jgt_i(self, d, imm, lbl): self._jmp(0x25, d, 0, lbl, imm)
    def jgt_r(self, d, s, lbl):   self._jmp(0x2d, d, s, lbl, 0)
    def jge_i(self, d, imm, lbl): self._jmp(0x35, d, 0, lbl, imm)
    def jge_r(self, d, s, lbl):   self._jmp(0x3d, d, s, lbl, 0)
    def jset_i(self, d, imm, lbl):self._jmp(0x45, d, 0, lbl, imm)
    def jset_r(self, d, s, lbl):  self._jmp(0x4d, d, s, lbl, 0)
    def jne_i(self, d, imm, lbl): self._jmp(0x55, d, 0, lbl, imm)
    def jne_r(self, d, s, lbl):   self._jmp(0x5d, d, s, lbl, 0)
    def jsgt_i(self, d, imm, lbl):self._jmp(0x65, d, 0, lbl, imm)
    def jsge_i(self, d, imm, lbl):self._jmp(0x75, d, 0, lbl, imm)
    def jsge32_i(self, d, imm, lbl):self._jmp(0x76, d, 0, lbl, imm)
    def jlt_i(self, d, imm, lbl): self._jmp(0xa5, d, 0, lbl, imm)
    def jlt_r(self, d, s, lbl):   self._jmp(0xad, d, s, lbl, 0)
    def jle_i(self, d, imm, lbl): self._jmp(0xb5, d, 0, lbl, imm)
    def jslt_i(self, d, imm, lbl):self._jmp(0xc5, d, 0, lbl, imm)
    def jsle_i(self, d, imm, lbl):self._jmp(0xd5, d, 0, lbl, imm)

    # Calls & exit
    def syscall(self, name: str):
        self.emit(insn(0x85, 0, 0, 0, SYSCALLS[name]))

    def call_rel(self, label: str):
        # sBPF v3 internal relative call: opcode 0x85, src=1, imm = (target_pc - next_pc) / 8
        self.fixups.append((len(self.code), "call32", label))
        self.emit(insn(0x85, 0, 1, 0, 0))

    def callx(self, reg: int):
        # sBPF v3 callx: opcode 0x8d, dst=reg (verified from glitch_10: 8d 00 ... = callx r0)
        self.emit(insn(0x8d, reg, 0, 0, 0))

    def exit(self):
        self.emit(insn(0x95, 0, 0, 0, 0))

    def build_elf(self) -> bytes:
        # Resolve fixups
        for pos, kind, lbl in self.fixups:
            assert lbl in self.labels, f"Undefined label: {lbl}"
            target = self.labels[lbl]
            rel_insns = (target - (pos + 8)) // 8
            if kind == "jmp16":
                assert -32768 <= rel_insns <= 32767, f"Jump {lbl} out of i16 range: {rel_insns}"
                struct.pack_into("<h", self.code, pos + 2, rel_insns)
            elif kind == "call32":
                struct.pack_into("<i", self.code, pos + 4, rel_insns)
        for ro_off, lbl in self.ro_fixups:
            assert lbl in self.labels, f"Undefined rodata label: {lbl}"
            struct.pack_into("<Q", self.rodata, ro_off, 0x100000000 + self.labels[lbl])

        # Ensure non-empty aligned .rodata (at least 8 bytes) and 8-byte aligned .text
        if len(self.rodata) == 0:
            self.rodata.extend(b"\x00" * 8)
        self.ro_align(8)
        ro = bytes(self.rodata)
        tx = bytes(self.code)

        # Layout matching gal_5 / Agave sBPF v3 exactly:
        # 0x00..0x40: ELF64 header (64 B)
        # 0x40..0xe8: 3 Program headers (3 * 56 = 168 B) -> ends at 0xe8 (8-byte aligned!)
        # 0xe8..:     .rodata (vaddr 0x0)
        # ...:        .text   (vaddr 0x100000000)
        # ...:        .shstrtab
        # ...:        4 Section headers (4 * 64 = 256 B)
        shstrtab = b"\x00.rodata\x00.text\x00.shstrtab\x00"
        ro_off = 0xe8
        tx_off = ro_off + len(ro)
        shstr_off = tx_off + len(tx)
        sh_off = (shstr_off + len(shstrtab) + 7) & ~7
        pad_sh = sh_off - (shstr_off + len(shstrtab))

        # ELF64 header
        e_ident = b"\x7fELF\x02\x01\x01" + b"\x00" * 9
        ehdr = struct.pack(
            "<16sHHIQQQIHHHHHH",
            e_ident,
            3,              # ET_DYN
            247,            # EM_BPF
            1,              # EV_CURRENT
            0x100000000,    # e_entry
            64,             # e_phoff
            sh_off,         # e_shoff
            3,              # e_flags = SBPF v3!
            64,             # e_ehsize
            56,             # e_phentsize
            3,              # e_phnum
            64,             # e_shentsize
            4,              # e_shnum
            3,              # e_shstrndx
        )
        # Program headers: LOAD .rodata (R=4), LOAD .text (X=1), NULL
        ph_ro = struct.pack("<IIQQQQQQ", 1, 4, ro_off, 0x0, 0x0, len(ro), len(ro), 8)
        ph_tx = struct.pack("<IIQQQQQQ", 1, 1, tx_off, 0x100000000, 0x100000000, len(tx), len(tx), 8)
        ph_nu = struct.pack("<IIQQQQQQ", 0, 0, 0, 0, 0, 0, 0, 0)

        # Section headers
        sh_null = struct.pack("<IIQQQQIIQQ", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
        sh_ro = struct.pack("<IIQQQQIIQQ", 1, 1, 0x2, 0x0, ro_off, len(ro), 0, 0, 8, 0)
        sh_tx = struct.pack("<IIQQQQIIQQ", 9, 1, 0x6, 0x100000000, tx_off, len(tx), 0, 0, 8, 0)
        sh_st = struct.pack("<IIQQQQIIQQ", 15, 3, 0, 0, shstr_off, len(shstrtab), 0, 0, 1, 0)

        return ehdr + ph_ro + ph_tx + ph_nu + ro + tx + shstrtab + (b"\x00" * pad_sh) + sh_null + sh_ro + sh_tx + sh_st
