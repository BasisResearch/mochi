#!/usr/bin/env python3
"""Locate the constructor's quoted FS instructions and check objdump boundaries."""

import argparse
import json
import struct
import subprocess
from pathlib import Path

from check_elf_symbol_bytes import disassembled_rows, linked_bytes, symbol_range


def check_instruction(body, rows, expected, mnemonic, register):
    if len(expected) != 9 or body.count(expected) != 1:
        raise ValueError("expected one nine-byte quoted canary instruction")
    offset = body.index(expected)
    matches = [row for row in rows if row["pc"] == offset]
    if len(matches) != 1 or matches[0]["size"] != 9:
        raise ValueError("quoted canary bytes do not occupy an instruction boundary")
    row = matches[0]
    words = row["text"].split()
    if words != [mnemonic, f"%fs:0x28,%{register}"] or row["target"] is not None:
        raise ValueError("objdump canary segment, address, operation or register differs")
    return dict(row, pc=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("load_dump", type=Path)
    parser.add_argument("sub_dump", type=Path)
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    try:
        address, size = symbol_range(args.elf, "mochi_mmap_open")
        body = linked_bytes(args.elf.read_bytes(), address, size)
        disassembled, rows = disassembled_rows(args.elf, address, size)
        if disassembled != body:
            raise ValueError("constructor objdump bytes differ from its executable segment")
        for name, dump, mnemonic, register in [
            ("load", args.load_dump, "mov", "rbp"),
            ("sub", args.sub_dump, "sub", "rdx"),
        ]:
            row = check_instruction(body, rows, dump.read_bytes(), mnemonic, register)
            (args.output_dir / f"canary-{name}.json").write_text(json.dumps([row]) + "\n")
            print(f"mochi_mmap_open: quoted FS {name}, ELF and objdump agree")
    except (OSError, ValueError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"mochi_mmap_open: {error}\n")


if __name__ == "__main__":
    main()
