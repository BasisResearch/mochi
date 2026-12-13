#!/usr/bin/env python3
"""Check linked RIP-relative code and writable-data references."""

import argparse
import json
import re
import struct
import subprocess
from pathlib import Path

from check_elf_symbol_bytes import disassembled_rows, linked_bytes, symbol_range, tool_output


FORMS = {
    "foreach": bytes.fromhex("48 8d 35"),
    "finalizer": bytes.fromhex("48 8d 3d"),
    "class": bytes.fromhex("48 89 05"),
    "once": bytes.fromhex("48 8d 3d"),
    "class-load": bytes.fromhex("48 8b 2d"),
    "class-vector": bytes.fromhex("f3 0f 7e 05"),
}

DATA_WIDTHS = {"class": 8, "once": 4, "class-load": 8, "class-vector": 8}


def reference_address(binary, symbol, kind):
    if kind not in DATA_WIDTHS:
        address, _ = symbol_range(binary, symbol)
        linked_bytes(binary.read_bytes(), address, 1)
        return address
    width = DATA_WIDTHS[kind]
    matches = set()
    for row in tool_output("nm", "--defined-only", "-P", "-S", "--", binary).splitlines():
        fields = row.split()
        if len(fields) == 4 and fields[0] == symbol and fields[1] in ("B", "b", "D", "d"):
            matches.add((int(fields[2], 16), int(fields[3], 16)))
    if len(matches) != 1:
        raise ValueError(f"expected one sized writable {kind} symbol")
    address, size = matches.pop()
    if size != width:
        raise ValueError(f"{kind} symbol must have exactly {width} bytes")
    if kind == "once" and address % 4:
        raise ValueError("once control must have four-byte alignment")
    elf = binary.read_bytes()
    # linked_bytes validates the ELF header before this routine is called.
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    phoff, phentsize, phnum = header[5], header[9], header[10]
    segments = 0
    for index in range(phnum):
        segment = struct.unpack_from("<IIQQQQQQ", elf, phoff + index * phentsize)
        segment_kind, flags, offset, start, _, filesz, length, _ = segment
        if segment_kind == 1 and start <= address < start + length:
            if flags & 7 != 6 or address + width > start + length:
                raise ValueError(f"{kind} symbol must fit readable writable data memory")
            if filesz > length or offset + filesz > len(elf):
                raise ValueError("invalid writable load segment")
            if kind == "once":
                initial = [elf[offset + address + i - start]
                           if address + i < start + filesz else 0 for i in range(width)]
                if any(initial):
                    raise ValueError("once control must have an initial zero ELF image")
            segments += 1
    if segments != 1:
        raise ValueError(f"expected exactly one load segment for the {kind} symbol")
    return address


def check_reference(binary, symbol, offset, kind, target_symbol):
    address, size = symbol_range(binary, symbol)
    opcode = FORMS[kind]
    length = len(opcode) + 4
    if not 0 <= offset <= size - length:
        raise ValueError("RIP-relative instruction extends beyond the sized symbol")
    address += offset
    raw = linked_bytes(binary.read_bytes(), address, length)
    if raw[:len(opcode)] != opcode:
        raise ValueError("RIP-relative opcode or register fields differ")
    target = (address + length + struct.unpack_from("<i", raw, len(opcode))[0]) % (1 << 64)
    if target != reference_address(binary, target_symbol, kind):
        raise ValueError("RIP-relative displacement reaches a different symbol")
    decoded, rows = disassembled_rows(binary, address, length)
    if decoded != raw or len(rows) != 1 or rows[0]["target"] is not None:
        raise ValueError("objdump disagrees with the RIP-relative instruction bytes")
    listing = tool_output("objdump", "-d", f"--start-address={address:#x}",
                          f"--stop-address={address + length:#x}", "--", binary)
    references = re.findall(r"#\s*([0-9a-fA-F]+) <([^>]+)>", listing)
    if [(int(value, 16), label) for value, label in references] != [(target, target_symbol)]:
        raise ValueError("objdump disagrees with the linked RIP-relative symbol")
    return raw, rows, target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("symbol")
    parser.add_argument("offset", type=lambda value: int(value, 0))
    parser.add_argument("kind", choices=FORMS)
    parser.add_argument("target")
    parser.add_argument("bytes_out", type=Path)
    parser.add_argument("objdump_out", type=Path)
    args = parser.parse_args()
    try:
        raw, rows, target = check_reference(args.elf, args.symbol, args.offset, args.kind, args.target)
    except (OSError, ValueError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{args.symbol}+{args.offset}: {error}\n")
    args.bytes_out.write_bytes(raw)
    args.objdump_out.write_text(json.dumps(rows) + "\n")
    print(f"{args.symbol}+{args.offset}: RIP-relative {args.kind} reaches {args.target} at {target:#x}")


if __name__ == "__main__":
    main()
