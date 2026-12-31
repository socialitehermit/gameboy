#!/usr/bin/env python3
"""Exact sBPF v3 ELF interpreter & Agave 4.5 CU meter (zero validator required).

Calibrated directly against live Agave 4.5.0 measurements from `whir-sbpf`:
  - Each executed sBPF v3 instruction = 1 CU (including `lddw`, `call`, `exit`, `mod64_i`, `div64_i`).
  - `sol_blake3` / `sol_sha256` / `sol_keccak256`:
        85 + sum_i max(10, len_i // 2)   (plus 1 CU for the syscall instruction itself)
  - `sol_memcpy_` / `sol_memcmp_` / `sol_memset_` / `sol_memmove_`:
        max(10, n // 250)                (plus 1 CU for the syscall instruction itself)
  - `sol_poseidon`:
        61 * (nr_inputs^2) + 542         (plus 1 CU for the syscall instruction itself)
"""
import hashlib
import struct
import sys
from pathlib import Path
import blake3

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sbpf import SYSCALLS

REV_SYSCALLS = {v: k for k, v in SYSCALLS.items()}

RO_BASE = 0x0
TEXT_BASE = 0x100000000
STACK_BASE = 0x200000000
HEAP_BASE = 0x300000000
INPUT_BASE = 0x400000000

STACK_FRAME_SIZE = 4096
MAX_CALL_DEPTH = 64


class SbpfVM:
    def __init__(self, elf_bytes: bytes, heap_size: int = 32768):
        # Parse ELF64 program headers matching sbpf.py
        e_phoff = struct.unpack_from("<Q", elf_bytes, 32)[0]
        e_phentsize = struct.unpack_from("<H", elf_bytes, 54)[0]
        e_phnum = struct.unpack_from("<H", elf_bytes, 56)[0]
        self.rodata = b""
        self.text = b""
        for i in range(e_phnum):
            off = e_phoff + i * e_phentsize
            p_type, p_flags, p_offset, p_vaddr, _, p_filesz, _, _ = struct.unpack_from("<IIQQQQQQ", elf_bytes, off)
            if p_type == 1:
                seg = elf_bytes[p_offset : p_offset + p_filesz]
                if p_vaddr == 0:
                    self.rodata = seg
                elif p_vaddr == TEXT_BASE:
                    self.text = seg
        assert len(self.text) > 0 and len(self.text) % 8 == 0
        self.n_insns = len(self.text) // 8
        # Pre-decode instructions for speed
        self.insns = [
            struct.unpack_from("<BBhi", self.text, i * 8)
            for i in range(self.n_insns)
        ]
        self.heap_size = heap_size

    def build_input(self, accounts: list[tuple[bytes, int, bytes]], ix_data: bytes, program_id: bytes = b"\x11" * 32) -> bytearray:
        """Build exact Solana entrypoint input buffer (zero-copy layout matching gen_whir_sbpf.py)."""
        buf = bytearray()
        buf.extend(struct.pack("<Q", len(accounts)))
        for pubkey, lamports, data in accounts:
            buf.append(0xFF)  # non-duplicate
            buf.append(0)     # is_signer
            buf.append(1)     # is_writable
            buf.append(0)     # executable
            buf.extend(b"\x00" * 4)  # padding
            buf.extend(pubkey)       # 32B pubkey
            buf.extend(program_id)   # 32B owner
            buf.extend(struct.pack("<Q", lamports))  # +72
            buf.extend(struct.pack("<Q", len(data))) # +80
            buf.extend(data)
            buf.extend(b"\x00" * 10240)  # MAX_PERMITTED_DATA_INCREASE
            pad = (-len(buf)) % 8
            buf.extend(b"\x00" * pad)
            buf.extend(struct.pack("<Q", 0))  # rent_epoch
        buf.extend(struct.pack("<Q", len(ix_data)))
        buf.extend(ix_data)
        buf.extend(program_id)
        return buf

    def run(self, input_buf: bytearray, profile_labels: dict[int, str] | None = None, cu_limit: int = 1_400_000):
        ro = self.rodata
        heap = bytearray(self.heap_size)
        stack = bytearray(STACK_FRAME_SIZE * MAX_CALL_DEPTH)
        inp = input_buf

        def mem_slice(addr: int, length: int) -> tuple[bytearray | bytes, int]:
            if addr >= INPUT_BASE:
                off = addr - INPUT_BASE
                if off + length > len(inp):
                    raise MemoryError(f"OOB input read/write at {addr:#x}+{length}")
                return inp, off
            elif addr >= HEAP_BASE:
                off = addr - HEAP_BASE
                if off + length > len(heap):
                    raise MemoryError(f"OOB heap at {addr:#x}+{length}")
                return heap, off
            elif addr >= STACK_BASE:
                off = addr - STACK_BASE
                if off + length > len(stack):
                    raise MemoryError(f"OOB stack at {addr:#x}+{length}")
                return stack, off
            else:
                if addr + length > len(ro):
                    raise MemoryError(f"OOB rodata at {addr:#x}+{length}")
                return ro, addr

        def read_bytes(addr: int, length: int) -> bytes:
            m, off = mem_slice(addr, length)
            return bytes(m[off : off + length])

        def write_bytes(addr: int, data: bytes):
            m, off = mem_slice(addr, len(data))
            m[off : off + len(data)] = data

        regs = [0] * 11
        regs[1] = INPUT_BASE
        regs[10] = STACK_BASE + STACK_FRAME_SIZE  # sBPF v3 dynamic stack top of frame 0
        pc = 0
        cu = 0
        insn_cu = 0
        syscall_cu = 0
        syscall_counts = {}
        syscall_costs = {}
        call_stack = []  # (ret_pc, saved r6..r9, saved r10)
        # Optional hotspot tracking by PC bucket
        insns = self.insns
        n_insns = self.n_insns
        U64 = 0xFFFFFFFFFFFFFFFF
        U32 = 0xFFFFFFFF

        def s64(x):
            return x - 0x10000000000000000 if x >= 0x8000000000000000 else x

        def s32(x):
            x &= U32
            return x - 0x100000000 if x >= 0x80000000 else x

        while True:
            if pc < 0 or pc >= n_insns:
                raise RuntimeError(f"PC out of bounds: {pc}")
            op, regb, off, imm = insns[pc]
            dst = regb & 0xF
            src = (regb >> 4) & 0xF
            pc += 1
            cu += 1
            insn_cu += 1
            if cu > cu_limit:
                raise RuntimeError(f"Exceeded CU limit {cu_limit} at pc={pc-1}")

            if op == 0x07: regs[dst] = (regs[dst] + imm) & U64
            elif op == 0x0F: regs[dst] = (regs[dst] + regs[src]) & U64
            elif op == 0x17: regs[dst] = (regs[dst] - imm) & U64
            elif op == 0x1F: regs[dst] = (regs[dst] - regs[src]) & U64
            elif op == 0x27: regs[dst] = (regs[dst] * (imm & U64)) & U64
            elif op == 0x2F: regs[dst] = (regs[dst] * regs[src]) & U64
            elif op == 0x37: regs[dst] = regs[dst] // (imm & U32)
            elif op == 0x3F: regs[dst] = regs[dst] // regs[src]
            elif op == 0x47: regs[dst] = (regs[dst] | (imm & U64)) & U64
            elif op == 0x4F: regs[dst] = regs[dst] | regs[src]
            elif op == 0x57: regs[dst] = regs[dst] & (imm & U64)
            elif op == 0x5F: regs[dst] = regs[dst] & regs[src]
            elif op == 0x67: regs[dst] = (regs[dst] << (imm & 63)) & U64
            elif op == 0x6F: regs[dst] = (regs[dst] << (regs[src] & 63)) & U64
            elif op == 0x77: regs[dst] = regs[dst] >> (imm & 63)
            elif op == 0x7F: regs[dst] = regs[dst] >> (regs[src] & 63)
            elif op == 0x97: regs[dst] = regs[dst] % (imm & U32)
            elif op == 0x9F: regs[dst] = regs[dst] % regs[src]
            elif op == 0xA7: regs[dst] = regs[dst] ^ (imm & U64)
            elif op == 0xAF: regs[dst] = regs[dst] ^ regs[src]
            elif op == 0xB7: regs[dst] = imm & U64
            elif op == 0xBF: regs[dst] = regs[src]
            elif op == 0xC7: regs[dst] = (s64(regs[dst]) >> (imm & 63)) & U64
            elif op == 0xCF: regs[dst] = (s64(regs[dst]) >> (regs[src] & 63)) & U64

            # ALU32
            elif op == 0x04: regs[dst] = ((regs[dst] & U32) + (imm & U32)) & U32
            elif op == 0x0C: regs[dst] = ((regs[dst] & U32) + (regs[src] & U32)) & U32
            elif op == 0x14: regs[dst] = ((regs[dst] & U32) - (imm & U32)) & U32
            elif op == 0x1C: regs[dst] = ((regs[dst] & U32) - (regs[src] & U32)) & U32
            elif op == 0x54: regs[dst] = (regs[dst] & U32) & (imm & U32)
            elif op == 0x64: regs[dst] = ((regs[dst] & U32) << (imm & 31)) & U32
            elif op == 0x74: regs[dst] = (regs[dst] & U32) >> (imm & 31)
            elif op == 0x94: regs[dst] = (regs[dst] & U32) % (imm & U32)
            elif op == 0xB4: regs[dst] = imm & U32
            elif op == 0xBC: regs[dst] = regs[src] & U32

            # Endian swap (be16/32/64)
            elif op == 0xDC:
                if imm == 16:
                    regs[dst] = int.from_bytes((regs[dst] & 0xFFFF).to_bytes(2, "little"), "big")
                elif imm == 32:
                    regs[dst] = int.from_bytes((regs[dst] & U32).to_bytes(4, "little"), "big")
                elif imm == 64:
                    regs[dst] = int.from_bytes(regs[dst].to_bytes(8, "little"), "big")

            # lddw (2 slots, 1 CU!)
            elif op == 0x18:
                _, _, _, imm_hi = insns[pc]
                pc += 1
                regs[dst] = (imm & U32) | ((imm_hi & U32) << 32)

            # Loads
            elif op == 0x71:
                m, o = mem_slice((regs[src] + off) & U64, 1); regs[dst] = m[o]
            elif op == 0x69:
                m, o = mem_slice((regs[src] + off) & U64, 2); regs[dst] = struct.unpack_from("<H", m, o)[0]
            elif op == 0x61:
                m, o = mem_slice((regs[src] + off) & U64, 4); regs[dst] = struct.unpack_from("<I", m, o)[0]
            elif op == 0x79:
                m, o = mem_slice((regs[src] + off) & U64, 8); regs[dst] = struct.unpack_from("<Q", m, o)[0]

            # Stores (reg)
            elif op == 0x73:
                m, o = mem_slice((regs[dst] + off) & U64, 1); m[o] = regs[src] & 0xFF
            elif op == 0x6B:
                m, o = mem_slice((regs[dst] + off) & U64, 2); struct.pack_into("<H", m, o, regs[src] & 0xFFFF)
            elif op == 0x63:
                m, o = mem_slice((regs[dst] + off) & U64, 4); struct.pack_into("<I", m, o, regs[src] & U32)
            elif op == 0x7B:
                m, o = mem_slice((regs[dst] + off) & U64, 8); struct.pack_into("<Q", m, o, regs[src])

            # Stores (imm)
            elif op == 0x72:
                m, o = mem_slice((regs[dst] + off) & U64, 1); m[o] = imm & 0xFF
            elif op == 0x6A:
                m, o = mem_slice((regs[dst] + off) & U64, 2); struct.pack_into("<H", m, o, imm & 0xFFFF)
            elif op == 0x62:
                m, o = mem_slice((regs[dst] + off) & U64, 4); struct.pack_into("<I", m, o, imm & U32)
            elif op == 0x7A:
                m, o = mem_slice((regs[dst] + off) & U64, 8); struct.pack_into("<Q", m, o, imm & U64)

            # Jumps
            elif op == 0x05: pc += off
            elif op == 0x15:
                if regs[dst] == (imm & U64): pc += off
            elif op == 0x1D:
                if regs[dst] == regs[src]: pc += off
            elif op == 0x25:
                if regs[dst] > (imm & U64): pc += off
            elif op == 0x2D:
                if regs[dst] > regs[src]: pc += off
            elif op == 0x35:
                if regs[dst] >= (imm & U64): pc += off
            elif op == 0x3D:
                if regs[dst] >= regs[src]: pc += off
            elif op == 0x45:
                if regs[dst] & (imm & U64): pc += off
            elif op == 0x55:
                if regs[dst] != (imm & U64): pc += off
            elif op == 0x5D:
                if regs[dst] != regs[src]: pc += off
            elif op == 0x65:
                if s64(regs[dst]) > imm: pc += off
            elif op == 0x75:
                if s64(regs[dst]) >= imm: pc += off
            elif op == 0x76:
                if s32(regs[dst]) >= imm: pc += off
            elif op == 0xA5:
                if regs[dst] < (imm & U64): pc += off
            elif op == 0xAD:
                if regs[dst] < regs[src]: pc += off
            elif op == 0xB5:
                if regs[dst] <= (imm & U64): pc += off
            elif op == 0xC5:
                if s64(regs[dst]) < imm: pc += off
            elif op == 0xD5:
                if s64(regs[dst]) <= imm: pc += off

            # Calls
            elif op == 0x85:
                if src == 1:
                    # Internal relative call
                    call_stack.append((pc, regs[6], regs[7], regs[8], regs[9], regs[10]))
                    regs[10] += STACK_FRAME_SIZE
                    pc += imm
                else:
                    # Syscall
                    name = REV_SYSCALLS.get(imm)
                    if name is None:
                        raise RuntimeError(f"Unknown syscall hash {imm}")
                    syscall_counts[name] = syscall_counts.get(name, 0) + 1
                    scost = 0
                    if name in ("sol_blake3", "sol_sha256", "sol_keccak256"):
                        vals_addr, vals_len, res_addr = regs[1], regs[2], regs[3]
                        scost = 85
                        if name == "sol_blake3":
                            h = blake3.blake3()
                        elif name == "sol_sha256":
                            h = hashlib.sha256()
                        else:
                            raise NotImplementedError("keccak256")
                        for i in range(vals_len):
                            p, l = struct.unpack("<QQ", read_bytes(vals_addr + i * 16, 16))
                            scost += max(10, l // 2)
                            if l > 0:
                                h.update(read_bytes(p, l))
                        write_bytes(res_addr, h.digest())
                        regs[0] = 0
                    elif name == "sol_memcpy_":
                        dst_a, src_a, n = regs[1], regs[2], regs[3]
                        scost = max(10, n // 250)
                        if n > 0:
                            write_bytes(dst_a, read_bytes(src_a, n))
                        regs[0] = 0
                    elif name == "sol_memcmp_":
                        s1_a, s2_a, n, res_a = regs[1], regs[2], regs[3], regs[4]
                        scost = max(10, n // 250)
                        b1 = read_bytes(s1_a, n)
                        b2 = read_bytes(s2_a, n)
                        diff = 0
                        for x, y in zip(b1, b2):
                            if x != y:
                                diff = x - y
                                break
                        write_bytes(res_a, struct.pack("<i", diff))
                        regs[0] = 0
                    elif name == "sol_memset_":
                        dst_a, c, n = regs[1], regs[2] & 0xFF, regs[3]
                        scost = max(10, n // 250)
                        if n > 0:
                            write_bytes(dst_a, bytes([c]) * n)
                        regs[0] = 0
                    elif name == "sol_log_compute_units_":
                        scost = 100
                        regs[0] = 0
                    else:
                        raise NotImplementedError(f"Syscall {name}")
                    cu += scost
                    syscall_cu += scost
                    syscall_costs[name] = syscall_costs.get(name, 0) + scost

            elif op == 0x8D:
                # callx
                call_stack.append((pc, regs[6], regs[7], regs[8], regs[9], regs[10]))
                regs[10] += STACK_FRAME_SIZE
                pc = (regs[dst] - TEXT_BASE) // 8

            elif op == 0x95:
                if not call_stack:
                    return {
                        "ret": regs[0],
                        "total_cu": cu,
                        "insn_cu": insn_cu,
                        "syscall_cu": syscall_cu,
                        "syscall_counts": syscall_counts,
                        "syscall_costs": syscall_costs,
                    }
                pc, regs[6], regs[7], regs[8], regs[9], regs[10] = call_stack.pop()

            else:
                raise RuntimeError(f"Unsupported opcode {op:#x} at pc={pc-1}")
