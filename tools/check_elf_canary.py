#!/usr/bin/env python3
"""Locate the constructor's quoted FS instructions and check objdump boundaries."""

import argparse
import json
import struct
import subprocess
from pathlib import Path

from check_elf_symbol_bytes import disassembled_rows, linked_bytes, symbol_range
from check_elf_rip import check_reference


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


def check_epilogue(body, rows, quotes, output_dir):
    matches = [(name, body.index(quote)) for name, quote in quotes
               if len(quote) == 37 and body.count(quote) == 1]
    if len(matches) != 1:
        raise ValueError("expected one complete quoted constructor epilogue")
    variant, offset = matches[0]
    selected = [row for row in rows if offset <= row["pc"] < offset + 37]
    if [row["pc"] - offset for row in selected] != [0, 8, 17, 23, 30, 31, 32, 34, 36]:
        raise ValueError("constructor epilogue instruction boundaries differ")
    if [row["size"] for row in selected] != [8, 9, 6, 7, 1, 1, 2, 2, 1]:
        raise ValueError("constructor epilogue instruction sizes differ")
    normalised = [dict(row, pc=row["pc"] - offset,
                       target=None if row["target"] is None else row["target"] - offset)
                  for row in selected]
    (output_dir / "open-epilogue.json").write_text(json.dumps(normalised) + "\n")
    (output_dir / "open-epilogue.variant").write_text(variant + "\n")
    print(f"mochi_mmap_open: complete {variant} epilogue, ELF and objdump agree")
    return variant


def check_prologue(binary, body, rows, quotes, output_dir):
    prefix = body[:51]
    if len(prefix) != 51:
        raise ValueError("constructor is shorter than its quoted prologue")
    masked = bytearray(prefix)
    masked[9:13] = bytes(4)
    masked[47:51] = bytes(4)
    matches = [name for name, quote in quotes if len(quote) == 51 and masked == quote]
    if len(matches) != 1:
        raise ValueError("expected one complete quoted constructor prologue")
    variant, = matches
    selected = [row for row in rows if row["pc"] < 51]
    if [row["pc"] for row in selected] != [0, 4, 6, 13, 15, 16, 17, 24, 33, 41, 44]:
        raise ValueError("constructor prologue instruction boundaries differ")
    if [row["size"] for row in selected] != [4, 2, 7, 2, 1, 1, 7, 9, 8, 3, 7]:
        raise ValueError("constructor prologue instruction sizes differ")
    for name, offset, kind, target_symbol in [
        ("init", 6, "foreach", "map_init"),
        ("once", 44, "once", "map_once"),
    ]:
        raw, reference_rows, target = check_reference(binary, "mochi_mmap_open", offset, kind, target_symbol)
        (output_dir / f"open-{name}.bin").write_bytes(raw)
        (output_dir / f"open-{name}.json").write_text(json.dumps(reference_rows) + "\n")
        print(f"mochi_mmap_open+{offset}: RIP-relative reference reaches {target_symbol} at {target:#x}")
    (output_dir / "open-prologue.bin").write_bytes(prefix)
    (output_dir / "open-prologue.json").write_text(json.dumps(selected) + "\n")
    (output_dir / "open-prologue.variant").write_text(variant + "\n")
    print(f"mochi_mmap_open: complete {variant} prologue, ELF and objdump agree")
    return variant


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("load_dump", type=Path)
    parser.add_argument("sub_dump", type=Path)
    parser.add_argument("output_dir", type=Path)
    parser.add_argument("--small-epilogue", type=Path)
    parser.add_argument("--large-epilogue", type=Path)
    parser.add_argument("--small-prologue", type=Path)
    parser.add_argument("--large-prologue", type=Path)
    args = parser.parse_args()
    if (args.small_epilogue is None) != (args.large_epilogue is None):
        parser.error("both epilogue dumps are required together")
    if (args.small_prologue is None) != (args.large_prologue is None):
        parser.error("both prologue dumps are required together")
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
        epilogue_variant = None
        if args.small_epilogue is not None:
            epilogue_variant = check_epilogue(body, rows, [
                ("small", args.small_epilogue.read_bytes()),
                ("large", args.large_epilogue.read_bytes()),
            ], args.output_dir)
        if args.small_prologue is not None:
            prologue_variant = check_prologue(args.elf, body, rows, [
                ("small", args.small_prologue.read_bytes()),
                ("large", args.large_prologue.read_bytes()),
            ], args.output_dir)
            if epilogue_variant is not None and prologue_variant != epilogue_variant:
                raise ValueError("constructor prologue and epilogue frame sizes differ")
    except (OSError, ValueError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"mochi_mmap_open: {error}\n")


if __name__ == "__main__":
    main()
