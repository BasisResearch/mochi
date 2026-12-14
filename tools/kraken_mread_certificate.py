#!/usr/bin/env python3
"""Emit a Lean-checked whole-ELF certificate for the first mread helpers."""

import argparse
import hashlib
import json
from pathlib import Path

from kraken_elf_certificate import search_hints


SYMBOLS = {"word": ("rd_u64.part.0.isra.0", 5, "readWordBytes"),
           "cell": ("cell.part.0", 35, "cellPartBytes")}
REPORTS = ["image_size", "image_storage"] + [
    f"{stem}_{suffix}"
    for stem in SYMBOLS
    for suffix in ("placement", "code", "loads", "complete_loaded", "safe_loaded",
                   "witness_loaded", "refines_loaded", "refines_safe_loaded",
                   "refines_witness_loaded", "reject_symbol", "reject_load", "reject_byte")
]
REPORTS += ["cell_helper_target", "cell_full_refines_loaded", "cell_full_safe_loaded",
            "cell_full_witness_loaded"]
REPORTS += [f"memcpy_{suffix}" for suffix in
            ("placement", "code", "loads", "complete_loaded", "safe_loaded",
             "witness_loaded", "reject_symbol", "reject_load", "reject_byte")]

REPORTS += [f"memset_{suffix}" for suffix in
            ("placement", "code", "loads", "complete_loaded", "safe_loaded",
             "witness_loaded", "reject_symbol", "reject_load", "reject_byte")]


def execution_lines(names, parameters, arguments, post, steps, base, body):
    complete, safe, witness = names
    return [
        f"theorem {complete}", *parameters,
        f"    : returns stop {post} {steps} ⟨d,{base}⟩ := by", *body,
        f"theorem {safe}", *parameters,
        f"    : ∀ count, safeForWith step stop count ⟨d,{base}⟩ := by",
        f"  exact returns_safeFor stop {post} {steps} ⟨d,{base}⟩",
        f"    ({complete} {arguments})",
        f"theorem {witness}", *parameters,
        f"    : ∃ final, final.pc=stop ∧ {post} final := by",
        f"  exact returns_witness stop {post} {steps} ⟨d,{base}⟩",
        f"    ({complete} {arguments})",
    ]


def symbol_lines(stem, hint, program_count, data):
    symbol, length, constant = SYMBOLS[stem]
    placement = hint["placement"]
    offset, address, _, _, text_offset, text_address, text_size, *_ = placement
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    name = str(list(symbol.encode("ascii")))
    base = f"(Int64.ofNat (bias+{address}))"
    text = f"    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)"
    if stem == "word":
        outside = f"    (outside : {base} ≠ stop ∧ {base}+4 ≠ stop)"
    else:
        outside = ("    (outside : ∀ offset : Nat, offset ∈ [0,4,8,32,34] → "
                   f"{base}+.ofNat offset ≠ stop)")
    return_word = "    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)"
    loaded_code = [
        f"  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias {length}",
        f"    d.dmem {stem}_placement text (by decide)",
        f"  have code : BytesAt d.dmem {base}.toBitVec {constant} := by",
        f"    simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded",
    ]
    lines = [
        f"theorem {stem}_placement : locateSymbol image {name} {indexes}=some {record} := by decide",
        f"theorem {stem}_code : image.slice {offset} {length}={constant} := by decide",
        f"theorem {stem}_loads (bias : Nat) (env : DataMem) : ∃ mem,",
        f"    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"    BytesAt mem (BitVec.ofNat 64 (bias+{address})) {constant} := by",
        f"  have loaded := symbol_loads image {name} {indexes} {record} bias env {stem}_placement",
        f"  simpa only [{stem}_code] using loaded",
    ]
    if stem == "word":
        parameters = ["    (bias : Nat) (d : MachineData) (stop : Int64) (value : Int)", text, outside,
                      "    (readable : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec) 8=some value)",
                      return_word]
        arguments = "bias d stop value text outside readable returnWord"
        post = "(U8Result d (UInt64.ofBitVec (BitVec.ofInt 64 value)))"
        body = loaded_code + [f"  exact read_word_returns d {base} stop value code outside readable returnWord"]
        reference_parameters = ["    (bytes : ByteArray) (bias : Nat) (d : MachineData) (stop : Int64)",
                                text, outside,
                                "    (bounded : d.regs.rsi.toNat+8 ≤ bytes.size)",
                                "    (readable : ∀ index, index < 8 →",
                                "      Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec+BitVec.ofNat 64 index) 1=",
                                "        some ((bytes[d.regs.rsi.toNat+index]?.getD 0).toNat : Int))", return_word]
        reference_arguments = "bytes bias d stop text outside bounded readable returnWord"
        reference_post = "(U8Result d (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat).toUInt64)"
        reference_body = loaded_code + [f"  exact read_word_refines bytes d {base} stop code outside bounded readable returnWord"]
        steps = 2
    else:
        parameters = ["    (bias : Nat) (d : MachineData) (stop : Int64) (size : UInt64)", text, outside,
                      "    (sizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))",
                      "    (short : size.toNat ≤ 7)", return_word]
        arguments = "bias d stop size text outside sizeWord short returnWord"
        post = "(U8Result d 0)"
        body = loaded_code + [f"  exact cell_part_short_returns d {base} stop size code outside sizeWord short returnWord"]
        reference_parameters = ["    (bytes : ByteArray) (bias : Nat) (d : MachineData) (stop : Int64) (payload : UInt64)",
                                "    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes)", text, outside,
                                "    (short : bytes.size ≤ 7)", return_word]
        reference_arguments = "bytes bias d stop payload mapped text outside short returnWord"
        reference_post = "(U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64)"
        reference_body = loaded_code + [
            f"  exact cell_part_short_refines bytes d payload mapped {base} stop code outside short returnWord"]
        steps = 5
    names = (f"{stem}_complete_loaded", f"{stem}_safe_loaded", f"{stem}_witness_loaded")
    lines += execution_lines(names, parameters, arguments, post, steps, base, body)
    names = (f"{stem}_refines_loaded", f"{stem}_refines_safe_loaded", f"{stem}_refines_witness_loaded")
    lines += execution_lines(names, reference_parameters, reference_arguments,
                             reference_post, steps, base, reference_body)
    changed = list(data[offset:offset + length])
    changed[-1] ^= 1
    lines += [
        f"theorem {stem}_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem {stem}_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f"theorem {stem}_reject_byte : image.slice {offset} {length} ≠ {changed} := by decide",
    ]
    return lines


def full_cell_certificate_lines(hints):
    cell = hints["cell.part.0"]
    word = hints["rd_u64.part.0.isra.0"]
    cell_placement = cell["placement"]
    word_placement = word["placement"]
    if cell_placement[4:7] != word_placement[4:7]:
        raise ValueError("expected the cell and word helpers in the same text section")
    cell_pc = f"(Int64.ofNat (bias+{cell_placement[1]}))"
    word_pc = f"(Int64.ofNat (bias+{word_placement[1]}))"
    post = "(U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64)"
    parameters = [
        "    (bytes : ByteArray) (bias : Nat) (d : MachineData) (stop : Int64) (payload : UInt64)",
        "    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes)",
        f"    (text : TextLoaded image {cell_placement[4]} {cell_placement[5]} {cell_placement[6]} bias d.dmem)",
        "    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,27,30,32,34] →",
        f"      {cell_pc}+.ofNat offset ≠ stop)",
        f"    (helperOutside : {word_pc} ≠ stop ∧ {word_pc}+4 ≠ stop)",
        "    (guard : d.regs.rsi.toNat ≤ (2^64-1-16)/8)",
        "    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)",
    ]
    lines = [
        "theorem cell_helper_target (bias : Nat) :",
        f"    {word_pc}={cell_pc}+Int64.ofInt (-16) := by",
        f"  have target : Int64.ofNat {word_placement[1]}=Int64.ofNat {cell_placement[1]}+Int64.ofInt (-16) := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
        "    congrArg (fun address : Int64 => Int64.ofNat bias+address) target",
        "theorem cell_full_refines_loaded", *parameters,
        f"    : returns stop {post} 11 ⟨d,{cell_pc}⟩ := by",
    ]
    for stem, hint, placement, length, constant, pc in [
        ("cell", cell, cell_placement, 35, "cellPartBytes", cell_pc),
        ("word", word, word_placement, 5, "readWordBytes", word_pc),
    ]:
        symbol = SYMBOLS[stem][0]
        name = str(list(symbol.encode("ascii")))
        record = "⟨" + ",".join(map(str, placement)) + "⟩"
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        lines += [
            f"  have loaded_{stem} := symbol_prefix_loaded image {name} {indexes} {record} bias {length}",
            f"    d.dmem {stem}_placement text (by decide)",
            f"  have code_{stem} : BytesAt d.dmem {pc}.toBitVec {constant} := by",
            f"    simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded_{stem}",
        ]
    application = "bytes bias d stop payload mapped text outside helperOutside guard returnWord"
    lines += [
        f"  exact cell_part_refines bytes d payload mapped {cell_pc} stop {word_pc} code_cell code_word",
        "    (cell_helper_target bias) outside helperOutside guard returnWord",
        "theorem cell_full_safe_loaded", *parameters,
        f"    : ∀ count, safeForWith step stop count ⟨d,{cell_pc}⟩ := by",
        f"  exact returns_safeFor stop {post} 11 ⟨d,{cell_pc}⟩",
        f"    (cell_full_refines_loaded {application})",
        "theorem cell_full_witness_loaded", *parameters,
        f"    : ∃ final, final.pc=stop ∧ {post} final := by",
        f"  exact returns_witness stop {post} 11 ⟨d,{cell_pc}⟩",
        f"    (cell_full_refines_loaded {application})",
    ]
    return lines


def memcpy_certificate_lines(hint, program_count, data):
    placement = hint["placement"]
    offset, address, _, _, text_offset, text_address, text_size, *_ = placement
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    name = str(list(b"memcpy"))
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f"(Int64.ofNat (bias+{address}))"
    parameters = [
        "    (owned : BitVec 64 → Prop) (source : Nat → UInt8) (bias : Nat) (d : MachineData) (stop : Int64)",
        f"    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (codeOwned : ∀ offset, offset < readerMemcpyBytes.length →",
        f"      owned ({base}.toBitVec+BitVec.ofNat 64 offset))",
        "    (sourceOwned : ∀ offset, offset < d.regs.rdx.toNat →",
        "      owned (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset))",
        "    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))",
        "    (disjoint : ∀ address, owned address → ∀ offset, offset < d.regs.rdx.toNat →",
        "      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)",
        "    (outside : ∀ offset : Nat, offset ∈ [0,4,7,9,11,16,20,23,27,30,32,35] →",
        f"      {base}+.ofNat offset ≠ stop)",
        "    (readable : ∀ offset, offset < d.regs.rdx.toNat → Mem.loadInt d.dmem",
        "      (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))",
        "    (writable : ∀ offset, offset < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem",
        "      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)",
        "    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)",
    ]
    lines = [
        f"theorem memcpy_placement : locateSymbol image {name} {indexes}=some {record} := by decide",
        f"theorem memcpy_code : image.slice {offset} 36=readerMemcpyBytes := by decide",
        "theorem memcpy_loads (bias : Nat) (env : DataMem) : ∃ mem,",
        f"    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"    BytesAt mem (BitVec.ofNat 64 (bias+{address})) readerMemcpyBytes := by",
        f"  have loaded := symbol_loads image {name} {indexes} {record} bias env memcpy_placement",
        "  simpa only [memcpy_code] using loaded",
    ]
    body = [
        f"  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 36",
        "    d.dmem memcpy_placement text (by decide)",
        f"  have code : BytesAt d.dmem {base}.toBitVec readerMemcpyBytes := by",
        "    simpa only [Int64.toBitVec_ofNat',memcpy_code] using loaded",
        f"  exact reader_memcpy_returns owned source d {base} stop code codeOwned sourceOwned stackOwned",
        "    disjoint outside readable writable returnWord",
    ]
    arguments = ("owned source bias d stop text codeOwned sourceOwned stackOwned "
                 "disjoint outside readable writable returnWord")
    names = ("memcpy_complete_loaded", "memcpy_safe_loaded", "memcpy_witness_loaded")
    lines += execution_lines(names, parameters, arguments, "(MemcpyReturn owned d source)",
                             "(5*d.regs.rdx.toNat+7)", base, body)
    changed = list(data[offset:offset + 36])
    changed[-1] ^= 1
    lines += [
        f"theorem memcpy_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem memcpy_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f"theorem memcpy_reject_byte : image.slice {offset} 36 ≠ {changed} := by decide",
    ]
    return lines



def memset_certificate_lines(hint, program_count, data):
    placement = hint["placement"]
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 207:
        raise SystemExit("reader memset symbol length differs")
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    name = str(list(b"memset"))
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f"(Int64.ofNat (bias+{address}))"
    lines = [
        f"theorem memset_placement : locateSymbol image {name} {indexes}=some {record} := by decide",
        f"theorem memset_code : image.slice {offset} 207=readerMemsetBytes := by decide",
        "theorem memset_loads (bias : Nat) (env : DataMem) : ∃ mem,",
        f"    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"    BytesAt mem (BitVec.ofNat 64 (bias+{address})) readerMemsetBytes := by",
        f"  have loaded := symbol_loads image {name} {indexes} {record} bias env memset_placement",
        "  simpa only [memset_code] using loaded",
    ]
    parameters = [
        "    (owned : BitVec 64 → Prop) (bias : Nat) (d : MachineData) (stop : Int64)",
        f"    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (codeOwned : ∀ offset, offset < readerMemsetBytes.length →",
        f"      owned ({base}.toBitVec+BitVec.ofNat 64 offset))",
        "    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))",
        "    (disjoint : ∀ address, owned address → ∀ offset, offset < d.regs.rdx.toNat →",
        "      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)",
        f"    (outside : ∀ offset : Nat, offset < 207 → {base}+.ofNat offset ≠ stop)",
        "    (writable : ∀ offset, offset < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem",
        "      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)",
        "    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)",
    ]
    post = "(MemcpyReturn owned d (fun _ => d.regs.rsi.toUInt8))"
    engine = "(stepFillUsing fetchFillScalar)"
    steps = "(5*d.regs.rdx.toNat+100)"
    arguments = "owned bias d stop text codeOwned stackOwned disjoint outside writable returnWord"
    lines += [
        "theorem memset_complete_loaded", *parameters,
        f"    : runsWith {engine} stop {post} {steps} ⟨d,{base}⟩ := by",
        f"  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 207",
        "    d.dmem memset_placement text (by decide)",
        f"  have code : BytesAt d.dmem {base}.toBitVec readerMemsetBytes := by",
        "    simpa only [Int64.toBitVec_ofNat',memset_code] using loaded",
        f"  exact reader_memset_runs owned d {base} stop code codeOwned stackOwned disjoint outside writable returnWord",
        "theorem memset_safe_loaded", *parameters,
        f"    : ∀ count, safeForWith {engine} stop count ⟨d,{base}⟩ := by",
        f"  exact runsWith_safeFor {engine} stop {post} {steps} ⟨d,{base}⟩",
        f"    (memset_complete_loaded {arguments})",
        "theorem memset_witness_loaded", *parameters,
        f"    : ∃ final, final.pc=stop ∧ {post} final := by",
        f"  exact runsWith_witness {engine} stop {post} {steps} ⟨d,{base}⟩",
        f"    (memset_complete_loaded {arguments})",
    ]
    changed = list(data[offset:offset+207])
    changed[-1] ^= 1
    lines += [
        f"theorem memset_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem memset_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f"theorem memset_reject_byte : image.slice {offset} 207 ≠ {changed} := by decide",
    ]
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    image = args.elf.resolve()
    data = image.read_bytes()
    symbols = [symbol for symbol, _, _ in SYMBOLS.values()] + ["memcpy", "memset"]
    hints, program_count = search_hints(data, symbols)
    lines = [
        "import MochiMread", "import MochiMmap.ElfText", "import MochiMmap.Safety", "",
        "namespace Mochi.Machine.Mread.Artifact",
        "open Mochi.Machine.Mmap Mochi.Machine.Mmap.Elf",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 2000000",
        "attribute [local irreducible] returns returnsWith runsWith safeForWith stepFillUsing",
        f"noncomputable def image : Input := elfInput({json.dumps(str(image))})",
        f"theorem image_size : image.size={len(data)} := rfl",
        "theorem image_storage : image.Valid := by constructor <;> decide",
    ]
    for stem, (symbol, _, _) in SYMBOLS.items():
        lines += symbol_lines(stem, hints[symbol], program_count, data)
    lines += full_cell_certificate_lines(hints)
    lines += memcpy_certificate_lines(hints["memcpy"], program_count, data)
    lines += memset_certificate_lines(hints["memset"], program_count, data)
    lines += ["end Mochi.Machine.Mread.Artifact", ""]
    lines += ["#print axioms Mochi.Machine.Mread.Artifact." + name for name in REPORTS]
    args.output.write_text("\n".join(lines) + "\n")
    print(f"Reader ELF SHA-256 {hashlib.sha256(data).hexdigest()}")
    print(f"Prepared {len(REPORTS)} whole-ELF reader reports")


if __name__ == "__main__":
    main()
