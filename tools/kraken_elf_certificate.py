#!/usr/bin/env python3
"""Propose ELF search hints and emit a Lean-checked whole-file certificate."""

import argparse
import hashlib
import json
import struct
from pathlib import Path


SYMBOLS = {
    "map_foreach", "map_init", "map_finalize", "slice", "mochi_mmap_open",
    "mochi_mmap_size", "mochi_mmap_u8", "mochi_mmap_u64",
    "mochi_mmap_slice", "mochi_mmap_eq", "mochi_mmap_model",
}


def search_hints(data):
    """Search metadata only. Every proposed fact is checked by locateSymbol."""
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    ident, kind, machine, _, _, phoff, shoff = header[:7]
    phentsize, phnum, shentsize, shnum = header[9:13]
    if ident[:7] != b"\x7fELF\x02\x01\x01" or kind not in (2, 3) or machine != 62:
        raise ValueError("expected a linked little-endian x86-64 ELF")
    if phentsize != 56 or shentsize != 64:
        raise ValueError("unsupported ELF table entry size")
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + 64 * i)
                for i in range(shnum)]
    segments = [struct.unpack_from("<IIQQQQQQ", data, phoff + 56 * i)
                for i in range(phnum)]
    found = {}
    for table_index, section in enumerate(sections):
        _, kind, _, _, offset, size, link, _, _, entry_size = section
        if kind != 2:
            continue
        if entry_size != 24 or size % 24:
            raise ValueError("unsupported symbol table")
        strings = sections[link]
        for symbol_index in range(size // 24):
            name_offset, info, other, text_index, address, length = struct.unpack_from(
                "<IBBHQQ", data, offset + 24 * symbol_index)
            start = strings[4] + name_offset
            end = data.index(b"\0", start, strings[4] + strings[5])
            name = data[start:end].decode("ascii", errors="replace")
            if name not in SYMBOLS:
                continue
            if name in found or info not in (2, 18) or other != 0:
                raise ValueError(f"expected one ordinary local/global function for {name}")
            text = sections[text_index]
            loads = [(i, segment) for i, segment in enumerate(segments)
                     if segment[0] == 1 and segment[3] <= address
                     and address + length <= segment[3] + segment[5]]
            if len(loads) != 1:
                raise ValueError(f"expected one file-backed load segment for {name}")
            load_index, segment = loads[0]
            found[name] = {
                "symtab": table_index, "symbol": symbol_index, "load": load_index,
                "placement": [text[4] + address - text[3], address, length,
                              text_index, text[4], text[3], text[5],
                              segment[2], segment[3], segment[5]],
            }
    if set(found) != SYMBOLS:
        raise ValueError(f"missing function symbols {sorted(SYMBOLS - set(found))}")
    return found, phnum


def lean_certificate(path, data, hints, phnum):
    lines = [
        "import MochiMmap.ElfAccessor",
        "import MochiMmap.Safety",
        "namespace Mochi.Machine.Mmap.Elf.Artifact",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 2000000",
        f"noncomputable def image : Input := elfInput({json.dumps(str(path.resolve()))})",
        f"theorem image_size : image.size = {len(data)} := by rfl",
        "theorem image_storage : image.Valid := by constructor <;> decide",
    ]
    reports = ["image_size", "image_storage"]
    for name, hint in sorted(hints.items()):
        encoded = str(list(name.encode("ascii")))
        args = f"image {encoded} {hint['symtab']} {hint['symbol']} {hint['load']}"
        placement = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
        theorem = name + "_placement"
        lines.append(f"theorem {theorem} : locateSymbol {args} = some {placement} := by decide")
        reports.append(theorem)
    hint = hints["mochi_mmap_u8"]
    offset, address, length, _, text_offset, text_address, text_size, *_ = hint["placement"]
    encoded = str(list(b"mochi_mmap_u8"))
    placement = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    wrong = list(hint["placement"])
    wrong[0] += 1
    wrong_placement = "⟨" + ",".join(map(str, wrong)) + "⟩"
    lines.extend([
        f"theorem u8_count : u8Bytes.length ≤ {length} := by decide",
        f"theorem u8_code : image.slice {offset} u8Bytes.length = u8Bytes := by decide",
        f"theorem reject_symbol : locateSymbol image {encoded} {hint['symtab']} 0 {hint['load']} = none := by decide",
        f"theorem reject_segment : locateSymbol image {encoded} {hint['symtab']} {hint['symbol']} {phnum} = none := by decide",
        f"theorem reject_offset : locateSymbol image {encoded} {indexes} ≠ some {wrong_placement} := by decide",
        "attribute [local irreducible] returns",
        "theorem u8_refines_loaded (m : Mochi.Disk.Mmap) (i : Nat) (d : MachineData)",
        "    (bias : Nat) (stop : Int64) (map payload : UInt64)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        f"    (hs : OutsideAt (Int64.ofNat (bias+{address})) stop)",
        "    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)",
        "    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :",
        "    returns stop (U8Result d (m.u8 i).toUInt64) 28",
        f"      ⟨d,Int64.ofNat (bias+{address})⟩ := by",
        f"  exact u8_refines_elf image {encoded} {indexes} {placement} bias",
        "    mochi_mmap_u8_placement u8_count u8_code m i d stop map payload hText hs hm ha hret",
    ])
    reports.extend(["u8_count", "u8_code", "reject_symbol", "reject_segment",
                    "reject_offset", "u8_refines_loaded"])

    hint = hints["mochi_mmap_size"]
    offset, address, length, _, text_offset, text_address, text_size, *_ = hint["placement"]
    encoded = str(list(b"mochi_mmap_size"))
    placement = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines.extend([
        f"theorem size_count : sizeBytes.length ≤ {length} := by decide",
        f"theorem size_code : image.slice {offset} sizeBytes.length = sizeBytes := by decide",
        "theorem size_refines_loaded (m : Mochi.Disk.Mmap) (d : MachineData)",
        "    (bias : Nat) (stop : Int64) (map payload : UInt64)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        f"    (hs : OutsideAt (Int64.ofNat (bias+{address})) stop)",
        "    (hm : Represents m d map payload)",
        "    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :",
        "    returns stop (U8Result d (m.size.toUInt64 + m.size.toUInt64 + 1)) 16",
        f"      ⟨d,Int64.ofNat (bias+{address})⟩ := by",
        f"  exact size_refines_elf image {encoded} {indexes} {placement} bias",
        "    mochi_mmap_size_placement size_count size_code m d stop map payload hText hs hm hret",
    ])
    reports.extend(["size_count", "size_code", "size_refines_loaded"])

    for accessor in ["u8", "size"]:
        hint = hints["mochi_mmap_" + accessor]
        offset, address, length, _, text_offset, text_address, text_size, *_ = hint["placement"]
        encoded = str(list(("mochi_mmap_" + accessor).encode("ascii")))
        placement = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        lines.extend([
            f"theorem {accessor}_code_loads (bias : Nat) (env : DataMem) :",
            f"    ∃ mem, TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
            f"      BytesAt mem (BitVec.ofNat 64 (bias+{address})) (image.slice {offset} {length}) := by",
            f"  exact symbol_loads image {encoded} {indexes} {placement} bias env",
            f"    mochi_mmap_{accessor}_placement",
        ])
        parameters = ["(m : Mochi.Disk.Mmap)"]
        arguments = ["m"]
        if accessor == "u8":
            parameters.append("(i : Nat)")
            arguments.append("i")
        parameters.extend([
            "(d : MachineData) (bias : Nat) (stop : Int64) (map payload : UInt64)",
            f"(hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
            f"(hs : OutsideAt (Int64.ofNat (bias+{address})) stop)",
            "(hm : Represents m d map payload)",
        ])
        arguments.extend(["d", "bias", "stop", "map", "payload", "hText", "hs", "hm"])
        if accessor == "u8":
            parameters.append("(ha : NatArgument i d.regs.rsi)")
            arguments.append("ha")
        parameters.append("(hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt)")
        arguments.append("hret")
        refinement = accessor + "_refines_loaded " + " ".join(arguments)
        result = "(m.u8 i).toUInt64" if accessor == "u8" else "m.size.toUInt64 + m.size.toUInt64 + 1"
        bound = 28 if accessor == "u8" else 16
        for suffix in ["safe_loaded", "complete_loaded"]:
            lines.append(f"theorem {accessor}_{suffix}")
            lines.extend("    " + parameter for parameter in parameters)
            if suffix == "safe_loaded":
                lines.extend([
                    "    : ∀ count, safeForWith step stop count",
                    f"        ⟨d,Int64.ofNat (bias+{address})⟩ := by",
                    f"  exact returns_safeFor stop (U8Result d ({result})) {bound}",
                    f"    ⟨d,Int64.ofNat (bias+{address})⟩ ({refinement})",
                ])
            else:
                lines.extend([
                    f"    : ∃ t, t.pc = stop ∧ U8Result d ({result}) t := by",
                    f"  exact returns_witness stop (U8Result d ({result})) {bound}",
                    f"    ⟨d,Int64.ofNat (bias+{address})⟩ ({refinement})",
                ])
        reports.extend([accessor + "_code_loads", accessor + "_safe_loaded",
                        accessor + "_complete_loaded"])

    lines.append("end Mochi.Machine.Mmap.Elf.Artifact")
    lines.extend(f"#print axioms Mochi.Machine.Mmap.Elf.Artifact.{name}" for name in reports)
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("lean_output", type=Path)
    args = parser.parse_args()
    try:
        data = args.elf.read_bytes()
        hints, phnum = search_hints(data)
        args.lean_output.write_text(lean_certificate(args.elf, data, hints, phnum))
    except (OSError, ValueError, IndexError, struct.error) as error:
        parser.exit(1, f"ELF search failed {error}\n")
    print(f"Whole ELF certificate proposed for {len(data)} bytes, "
          f"SHA-256 {hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
