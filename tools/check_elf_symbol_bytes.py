#!/usr/bin/env python3
"""Compare a Lean byte dump with one linked Linux x86-64 ELF function."""

import argparse
import json
import re
import struct
import subprocess
from pathlib import Path


def linked_bytes(elf, address, size):
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    ident, kind, machine, _, _, phoff = header[:6]
    phentsize, phnum = header[9:11]
    if ident[:7] != b"\x7fELF\x02\x01\x01" or kind not in (2, 3) or machine != 62:
        raise ValueError("expected a linked little-endian x86-64 ELF")
    if phentsize != 56 or phoff + phentsize * phnum > len(elf):
        raise ValueError("invalid ELF program header table")

    matches = []
    for index in range(phnum):
        segment = struct.unpack_from("<IIQQQQQQ", elf, phoff + index * phentsize)
        segment_kind, flags, offset, vaddr, _, filesz, memsz, _ = segment
        if segment_kind == 1 and vaddr <= address < vaddr + memsz:
            if flags & 3 != 1 or address + size > vaddr + min(filesz, memsz):
                raise ValueError("symbol must lie in file-backed, non-writable executable memory")
            start = offset + address - vaddr
            if start + size > len(elf):
                raise ValueError("symbol extends beyond the ELF file")
            matches.append(elf[start:start + size])
    if len(matches) != 1:
        raise ValueError("expected exactly one executable load segment for the symbol")
    return matches[0]


def tool_output(*args):
    return subprocess.check_output(args, text=True)


def symbol_range(binary, symbol):
    matches = set()
    for row in tool_output("nm", "--defined-only", "-P", "-S", "--", binary).splitlines():
        fields = row.split()
        if len(fields) == 4 and fields[0] == symbol and fields[1] in ("T", "t"):
            matches.add((int(fields[2], 16), int(fields[3], 16)))
    if len(matches) != 1:
        raise ValueError(f"expected one sized text symbol named {symbol}")
    address, size = matches.pop()
    if size == 0:
        raise ValueError(f"{symbol} has zero size")
    return address, size


def disassembled_rows(binary, address, size):
    listing = tool_output(
        "objdump", "-d", "-z", "--insn-width=16",
        f"--start-address={address:#x}", f"--stop-address={address + size:#x}",
        "--", binary,
    )
    result = bytearray()
    rows = []
    for row in listing.splitlines():
        match = re.match(r"^\s*([0-9a-fA-F]+):\s*((?:[0-9a-fA-F]{2}(?:\s|$))+)", row)
        if match:
            if int(match[1], 16) != address + len(result):
                raise ValueError("objdump addresses are discontinuous")
            encoded = bytes.fromhex(match[2])
            result.extend(encoded)
            asm = row[match.end():].split("#")[0].strip()
            target = None
            branch = re.match(r"(?:j\w+|call)\s+([0-9a-fA-F]+)(?:\s|$)", asm)
            if branch:
                target = int(branch[1], 16) - address
            rows.append(dict(pc=int(match[1], 16) - address, size=len(encoded), text=asm, target=target))
    if len(result) != size:
        raise ValueError(f"objdump showed {len(result)} bytes, expected {size}")
    return result, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("symbol")
    parser.add_argument("lean_dump", type=Path, help="raw bytes emitted from the Lean proof constant")
    parser.add_argument("--offset", type=lambda value: int(value, 0), default=0,
                        help="start at this byte offset within the sized symbol")
    parser.add_argument("--prefix", action="store_true", help="check the nonempty prefix in the dump")
    parser.add_argument("--objdump-json", type=Path, help="write normalised instruction rows for the AST cross-check")
    args = parser.parse_args()
    try:
        address, size = symbol_range(args.elf, args.symbol)
        expected = args.lean_dump.read_bytes()
        if not 0 <= args.offset < size:
            raise ValueError("offset must lie within the sized symbol")
        address += args.offset
        size -= args.offset
        if args.prefix:
            if not 0 < len(expected) <= size:
                raise ValueError("prefix length must lie within the sized symbol")
            size = len(expected)
        raw = linked_bytes(args.elf.read_bytes(), address, size)
        decoded, rows = disassembled_rows(args.elf, address, size)
        if decoded != raw:
            raise ValueError("objdump bytes differ from the executable load segment")
        if expected != raw:
            raise ValueError("Lean dump differs from the executable load segment")
    except (OSError, ValueError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{args.symbol}: {error}\n")
    if args.objdump_json is not None:
        args.objdump_json.write_text(json.dumps(rows) + "\n")
    print(f"{args.symbol}: Lean dump, linked ELF, and objdump agree ({size} bytes at {address:#x})")


if __name__ == "__main__":
    main()
