#!/usr/bin/env python3
"""Check a linked E8/E9 field against its target symbol and objdump."""

import argparse
import json
import re
import struct
import subprocess
from pathlib import Path

from check_elf_symbol_bytes import disassembled_rows, linked_bytes, symbol_range, tool_output


def target_addresses(binary, symbol, target):
    addresses = set()
    for row in tool_output("nm", "--defined-only", "-P", "--", binary).splitlines():
        fields = row.split()
        if len(fields) >= 3 and fields[0] == symbol and fields[1] in ("T", "t"):
            addresses.add(int(fields[2], 16))
    listing = tool_output("objdump", "-d", f"--start-address={target:#x}",
                          f"--stop-address={target + 1:#x}", "--", binary)
    labels = re.finditer(r"^([0-9a-fA-F]+) <([^>]+)>:$", listing, re.M)
    for label in labels:
        if label[2] == symbol + "@plt":
            addresses.add(int(label[1], 16))
    if not addresses:
        raise ValueError(f"no text symbol or PLT entry for {symbol}")
    return addresses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("symbol")
    parser.add_argument("offset", type=lambda value: int(value, 0))
    parser.add_argument("target")
    parser.add_argument("bytes_out", type=Path)
    parser.add_argument("objdump_out", type=Path)
    parser.add_argument("--call", action="store_true", help="check an E8 call")
    args = parser.parse_args()
    try:
        kind = "call" if args.call else "jump"
        address, size = symbol_range(args.elf, args.symbol)
        if not 0 <= args.offset <= size - 5:
            raise ValueError(f"near {kind} extends beyond the sized symbol")
        address += args.offset
        raw = linked_bytes(args.elf.read_bytes(), address, 5)
        opcode = 0xe8 if args.call else 0xe9
        if raw[0] != opcode:
            raise ValueError(f"expected unprefixed opcode {opcode:02x}")
        target = (address + 5 + struct.unpack_from("<i", raw, 1)[0]) % (1 << 64)
        if target not in target_addresses(args.elf, args.target, target):
            raise ValueError(f"near {kind} does not target {args.target} or its PLT entry")
        decoded, rows = disassembled_rows(args.elf, address, 5)
        if decoded != raw or len(rows) != 1 or rows[0]["target"] != target - address:
            raise ValueError(f"objdump disagrees with the near-{kind} bytes or target")
    except (OSError, ValueError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{args.symbol}+{args.offset}: {error}\n")
    args.bytes_out.write_bytes(raw)
    args.objdump_out.write_text(json.dumps(rows) + "\n")
    print(f"{args.symbol}+{args.offset}: linked near {kind} and objdump target {args.target} at {target:#x}")


if __name__ == "__main__":
    main()
