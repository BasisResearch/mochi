#!/usr/bin/env python3
"""Emit a Lean-checked whole-ELF certificate for the first mread helpers."""

import argparse
import hashlib
import json
import struct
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

REPORTS += ["rows_placement", "rows_code", "rows_loads", "rows_helper_target",
            "rows_refines_loaded", "rows_safe_loaded", "rows_witness_loaded",
            "rows_reject_symbol", "rows_reject_load", "rows_reject_byte"]
REPORTS += [f"{stem}_reader_{suffix}"
            for stem in ["memcpy", "memset"]
            for suffix in ["complete_loaded", "safe_loaded", "witness_loaded"]]

REPORTS += ["word_reader_complete_loaded", "word_reader_safe_loaded", "word_reader_witness_loaded",
            "word_reader_refines_loaded", "word_reader_refines_safe_loaded", "word_reader_refines_witness_loaded"]


REPORTS += ["cell_reader_refines_loaded", "cell_reader_safe_loaded", "cell_reader_witness_loaded"]
REPORTS += ["need_count_placement", "need_count_code", "need_count_loads", "need_count_helper_target",
            "need_count_refines_loaded", "need_count_safe_loaded", "need_count_witness_loaded",
            "need_count_reject_symbol", "need_count_reject_load", "need_count_reject_byte"]
REPORTS += ["line_placement", "line_code", "line_loads", "line_helper_target",
            "line_refines_loaded", "line_safe_loaded", "line_witness_loaded",
            "line_reject_symbol", "line_reject_load", "line_reject_byte"]
REPORTS += [f"parse_{suffix}" for suffix in
            ("placement", "code", "loads", "complete_loaded", "safe_loaded",
             "witness_loaded", "reject_symbol", "reject_load", "reject_byte")]

REPORTS += [f"flush_{suffix}" for suffix in
            ("placement", "code", "loads", "complete_loaded", "safe_loaded", "witness_loaded",
             "refines_loaded", "reject_symbol", "reject_load", "reject_byte")]


REPORTS += [f"put_char_{suffix}" for suffix in
            ("placement", "code", "loads", "complete_loaded", "safe_loaded", "witness_loaded",
             "refines_loaded", "frame_loaded", "reject_symbol", "reject_load", "reject_byte")]


REPORTS += [f"put_string_{suffix}" for suffix in
            ("placement", "code", "loads", "complete_loaded", "safe_loaded", "witness_loaded",
             "refines_loaded", "utf8_refines_loaded", "frame_loaded", "reject_symbol", "reject_load", "reject_byte")]


REPORTS += [f"put_number_{suffix}" for suffix in
            ("placement", "code", "loads", "complete_loaded", "safe_loaded", "witness_loaded",
             "refines_loaded", "frame_loaded", "reject_symbol", "reject_load", "reject_byte")]



REPORTS += [f"span_{suffix}" for suffix in
            ("placement", "code", "helper_target", "loads", "refines_loaded", "safe_loaded",
             "witness_loaded", "reject_symbol", "reject_load", "reject_byte")]

REPORTS += [
    'die3_placement',
    'die3_code',
    'die3_loads',
    'die3_reject_symbol',
    'die3_reject_load',
    'die3_reject_byte',
    'die_placement',
    'die_code',
    'die_loads',
    'die_reject_symbol',
    'die_reject_load',
    'die_reject_byte',
    'damaged_placement',
    'damaged_code',
    'damaged_loads',
    'damaged_reject_symbol',
    'damaged_reject_load',
    'damaged_reject_byte',
    'damaged_die_target',
    'damaged_die3_target',
    'die3_flush_target',
    'die3_string_target',
    'die3_byte_target',
    'damaged_handler_loads',
    'diagnostic_segment',
    'diagnostic_code',
    'diagnostic_loads',
    'diagnostic_loaded',
    'diagnostic_reject_byte',
    'die3_complete_loaded',
    'die3_safe_loaded',
    'die3_witness_loaded',
    'damaged_complete_loaded',
    'damaged_safe_loaded',
    'damaged_witness_loaded',
    'damaged_refines_loaded',
]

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


def reader_execution_lines(names, parameters, arguments, post, steps, base, body):
    complete, safe, witness = names
    return [
        f"theorem {complete}", *parameters,
        f"    : runsWith stepReader stop {post} {steps} ⟨d,{base}⟩ := by", *body,
        f"theorem {safe}", *parameters,
        f"    : ∀ count, safeForWith stepReader stop count ⟨d,{base}⟩ := by",
        f"  exact runsWith_safeFor stepReader stop {post} {steps} ⟨d,{base}⟩",
        f"    ({complete} {arguments})",
        f"theorem {witness}", *parameters,
        f"    : ∃ final, final.pc=stop ∧ {post} final := by",
        f"  exact runsWith_witness stepReader stop {post} {steps} ⟨d,{base}⟩",
        f"    ({complete} {arguments})",
    ]


REPORTS += [
    'damaged_initial_complete_loaded',
    'damaged_initial_safe_loaded',
    'damaged_initial_witness_loaded',
    'rows_damage_target',
    'need_count_damage_target',
    'span_damage_target',
    'rows_complete_world_loaded',
    'rows_complete_safe_loaded',
    'rows_complete_witness_loaded',
    'need_count_complete_world_loaded',
    'need_count_complete_safe_loaded',
    'need_count_complete_witness_loaded',
    'span_complete_world_loaded',
    'span_complete_safe_loaded',
    'span_complete_witness_loaded',
]

REPORTS += ['line_damage_target', 'line_complete_world_loaded', 'line_complete_safe_loaded', 'line_complete_witness_loaded', 'slice_placement', 'slice_code', 'slice_loads', 'slice_damage_target', 'slice_reject_symbol', 'slice_reject_load', 'slice_reject_byte', 'slice_damage_world_loaded', 'slice_damage_safe_loaded', 'slice_damage_witness_loaded', 'slice_damage_refines_loaded', 'slice_damage_native_spec_loaded', 'slice_zero_world_loaded', 'slice_zero_safe_loaded', 'slice_zero_witness_loaded', 'slice_zero_refines_loaded']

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
    if stem == "word":
        body = loaded_code + [
            f"  exact reader_word_returns_exec stepReader ReaderScalarExecutor.reader d {base} stop value code outside readable returnWord",
        ]
        names = ("word_reader_complete_loaded", "word_reader_safe_loaded", "word_reader_witness_loaded")
        lines += reader_execution_lines(names, parameters, arguments, post, steps, base, body)
        reference_body = loaded_code + [
            f"  exact reader_word_refines_exec stepReader ReaderScalarExecutor.reader bytes d {base} stop code outside bounded readable returnWord",
        ]
        names = ("word_reader_refines_loaded", "word_reader_refines_safe_loaded", "word_reader_refines_witness_loaded")
        lines += reader_execution_lines(names, reference_parameters, reference_arguments, reference_post, steps, base, reference_body)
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
    loaded_code = []
    for stem, hint, placement, length, constant, pc in [
        ("cell", cell, cell_placement, 35, "cellPartBytes", cell_pc),
        ("word", word, word_placement, 5, "readWordBytes", word_pc),
    ]:
        symbol = SYMBOLS[stem][0]
        name = str(list(symbol.encode("ascii")))
        record = "⟨" + ",".join(map(str, placement)) + "⟩"
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        code_lines = [
            f"  have loaded_{stem} := symbol_prefix_loaded image {name} {indexes} {record} bias {length}",
            f"    d.dmem {stem}_placement text (by decide)",
            f"  have code_{stem} : BytesAt d.dmem {pc}.toBitVec {constant} := by",
            f"    simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded_{stem}",
        ]
        lines += code_lines
        loaded_code += code_lines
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
    reader_body = loaded_code + [
        f"  exact cell_part_refines_exec stepReader ReaderScalarExecutor.reader bytes d payload mapped {cell_pc} stop {word_pc} code_cell code_word",
        "    (cell_helper_target bias) outside helperOutside guard returnWord",
    ]
    names = ("cell_reader_refines_loaded", "cell_reader_safe_loaded", "cell_reader_witness_loaded")
    lines += reader_execution_lines(names, parameters, application, post, "11", cell_pc, reader_body)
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
    reader_body = body[:-2] + [
        f"  exact reader_memcpy_runs_exec stepReader ReaderScalarExecutor.reader owned source d {base} stop",
        "    code codeOwned sourceOwned stackOwned disjoint outside readable writable returnWord",
    ]
    names = ("memcpy_reader_complete_loaded", "memcpy_reader_safe_loaded", "memcpy_reader_witness_loaded")
    lines += reader_execution_lines(names, parameters, arguments, "(MemcpyReturn owned d source)",
                                    "(5*d.regs.rdx.toNat+7)", base, reader_body)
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
    reader_body = [
        "  exact runsWith_engine_refinement (stepFillUsing fetchFillScalar) stepReader stepReader_extends_fill",
        f"    stop {post} {steps} ⟨d,{base}⟩ (memset_complete_loaded {arguments})",
    ]
    names = ("memset_reader_complete_loaded", "memset_reader_safe_loaded", "memset_reader_witness_loaded")
    lines += reader_execution_lines(names, parameters, arguments, post, steps, base, reader_body)
    return lines



def rows_certificate_lines(hints, program_count, data):
    hint = hints["rows"]
    placement = hint["placement"]
    word_hint = hints["rd_u64.part.0.isra.0"]
    word_placement = word_hint["placement"]
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 56 or address - word_placement[1] != 880:
        raise SystemExit("reader rows size or linked helper distance differs")
    if placement[4:7] != word_placement[4:7]:
        raise SystemExit("expected rows and its word helper in the same text section")
    name = str(list(b"rows"))
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f"(Int64.ofNat (bias+{address}))"
    helper = f"(Int64.ofNat (bias+{word_placement[1]}))"
    lines = [
        f"theorem rows_placement : locateSymbol image {name} {indexes}=some {record} := by decide",
        f"theorem rows_code : image.slice {offset} 56=readerRowsBytes := by decide",
        "theorem rows_loads (bias : Nat) (env : DataMem) : ∃ mem,",
        f"    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"    BytesAt mem (BitVec.ofNat 64 (bias+{address})) readerRowsBytes := by",
        f"  have loaded := symbol_loads image {name} {indexes} {record} bias env rows_placement",
        "  simpa only [rows_code] using loaded",
        "theorem rows_helper_target (bias : Nat) :",
        f"    {helper}={base}-880 := by",
        f"  have target : Int64.ofNat {word_placement[1]}=Int64.ofNat {address}+Int64.ofInt (-880) := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc,Int64.sub_eq_add_neg,",
        "    show (Int64.ofInt (-880) : Int64)= -880 by decide] using",
        "    congrArg (fun address : Int64 => Int64.ofNat bias+address) target",
    ]
    parameters = [
        "    (owned : BitVec 64 → Prop) (bias : Nat) (d : MachineData) (stop : Int64)",
        "    (bytes output : ByteArray) (payload : UInt64) (old : Int)",
        "    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes)",
        f"    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (codeOwned : ∀ offset, offset < readerRowsBytes.length →",
        f"      owned ({base}.toBitVec+BitVec.ofNat 64 offset))",
        "    (helperOwned : ∀ offset, offset < readWordBytes.length →",
        f"      owned ({helper}.toBitVec+BitVec.ofNat 64 offset))",
        "    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))",
        "    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))",
        "    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →",
        "      address ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)",
        f"    (outside : ∀ offset : Nat, offset < 56 → {base}+.ofNat offset ≠ stop)",
        f"    (helperOutside : {helper} ≠ stop ∧ {helper}+4 ≠ stop)",
        "    (positive : 0 < d.regs.rsi.toNat)",
        "    (countValid : Mochi.Disk.rdU64 bytes 8 ≤ if bytes.size < 16 then 0 else (bytes.size-16)/8)",
        "    (slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some old)",
        "    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)",
    ]
    post = ("(fun final => ∃ result : Nat,\n"
            "      (Mochi.Disk.R2.Read.rows bytes d.regs.rsi.toNat).run output=(Except.ok result,output) ∧\n"
            f"      U8Result {{d with dmem := if 16 ≤ bytes.size then (nearCallData d ({base}+34)).dmem else d.dmem}}\n"
            "        result.toUInt64 final)")
    body = []
    for stem, entry, place, count, constant, pc in [
        ("rows", hint, placement, 56, "readerRowsBytes", base),
        ("word", word_hint, word_placement, 5, "readWordBytes", helper),
    ]:
        symbol = "rows" if stem == "rows" else "rd_u64.part.0.isra.0"
        symbol_name = str(list(symbol.encode("ascii")))
        symbol_record = "⟨" + ",".join(map(str, place)) + "⟩"
        symbol_indexes = f"{entry['symtab']} {entry['symbol']} {entry['load']}"
        body += [
            f"  have loaded_{stem} := symbol_prefix_loaded image {symbol_name} {symbol_indexes} {symbol_record} bias {count}",
            f"    d.dmem {stem}_placement text (by decide)",
            f"  have code_{stem} : BytesAt d.dmem {pc}.toBitVec {constant} := by",
            f"    simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded_{stem}",
        ]
    body += [
        f"  exact reader_rows_reader_refines owned d {base} stop bytes output payload old mapped code_rows",
        "    (by simpa only [rows_helper_target bias] using code_word) codeOwned",
        "    (by simpa only [rows_helper_target bias] using helperOwned) headerOwned stackOwned disjoint outside",
        "    (by simpa only [rows_helper_target bias] using helperOutside) positive countValid slot returnWord",
    ]
    arguments = ("owned bias d stop bytes output payload old mapped text codeOwned helperOwned headerOwned "
                 "stackOwned disjoint outside helperOutside positive countValid slot returnWord")
    names = ("rows_refines_loaded", "rows_safe_loaded", "rows_witness_loaded")
    lines += reader_execution_lines(names, parameters, arguments, post, "16", base, body)
    changed = list(data[offset:offset+56])
    changed[43] ^= 3
    lines += [
        f"theorem rows_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem rows_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f"theorem rows_reject_byte : image.slice {offset} 56 ≠ {changed} := by decide",
    ]
    return lines


def need_count_certificate_lines(hints, program_count, data):
    hint = hints["need_count"]
    placement = hint["placement"]
    word_hint = hints["rd_u64.part.0.isra.0"]
    word_placement = word_hint["placement"]
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 42 or address - word_placement[1] != 832:
        raise SystemExit("reader need_count size or linked helper distance differs")
    if placement[4:7] != word_placement[4:7]:
        raise SystemExit("expected need_count and its word helper in the same text section")
    name = str(list(b"need_count"))
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f"(Int64.ofNat (bias+{address}))"
    helper = f"(Int64.ofNat (bias+{word_placement[1]}))"
    lines = [
        f"theorem need_count_placement : locateSymbol image {name} {indexes}=some {record} := by decide",
        f"theorem need_count_code : image.slice {offset} 42=readerNeedCountBytes := by decide",
        "theorem need_count_loads (bias : Nat) (env : DataMem) : ∃ mem,",
        f"    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"    BytesAt mem (BitVec.ofNat 64 (bias+{address})) readerNeedCountBytes := by",
        f"  have loaded := symbol_loads image {name} {indexes} {record} bias env need_count_placement",
        "  simpa only [need_count_code] using loaded",
        "theorem need_count_helper_target (bias : Nat) :",
        f"    {helper}={base}-832 := by",
        f"  have target : Int64.ofNat {word_placement[1]}=Int64.ofNat {address}+Int64.ofInt (-832) := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc,Int64.sub_eq_add_neg,",
        "    show (Int64.ofInt (-832) : Int64)= -832 by decide] using",
        "    congrArg (fun address : Int64 => Int64.ofNat bias+address) target",
    ]
    parameters = [
        "    (owned : BitVec 64 → Prop) (bias : Nat) (d : MachineData) (stop : Int64)",
        "    (bytes output : ByteArray) (payload : UInt64) (old : Int)",
        "    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes)",
        f"    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (codeOwned : ∀ offset, offset < readerNeedCountBytes.length →",
        f"      owned ({base}.toBitVec+BitVec.ofNat 64 offset))",
        "    (helperOwned : ∀ offset, offset < readWordBytes.length →",
        f"      owned ({helper}.toBitVec+BitVec.ofNat 64 offset))",
        "    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))",
        "    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))",
        "    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →",
        "      address ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)",
        f"    (outside : ∀ offset : Nat, offset < 42 → {base}+.ofNat offset ≠ stop)",
        f"    (helperOutside : {helper} ≠ stop ∧ {helper}+4 ≠ stop)",
        "    (countValid : Mochi.Disk.rdU64 bytes 8 ≤ if bytes.size < 16 then 0 else (bytes.size-16)/8)",
        "    (slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some old)",
        "    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)",
    ]
    post = ("(fun final =>\n"
            "      (Mochi.Disk.R2.Read.rows bytes 1).run output=(Except.ok (Mochi.Disk.rdU64 bytes 8),output) ∧\n"
            f"      ∃ value, U8Result {{d with dmem := if 16 ≤ bytes.size then (nearCallData d ({base}+31)).dmem else d.dmem}}\n"
            "        value final)")
    body = []
    for stem, entry, place, count, constant, pc in [
        ("need_count", hint, placement, 42, "readerNeedCountBytes", base),
        ("word", word_hint, word_placement, 5, "readWordBytes", helper),
    ]:
        symbol = "need_count" if stem == "need_count" else "rd_u64.part.0.isra.0"
        symbol_name = str(list(symbol.encode("ascii")))
        symbol_record = "⟨" + ",".join(map(str, place)) + "⟩"
        symbol_indexes = f"{entry['symtab']} {entry['symbol']} {entry['load']}"
        body += [
            f"  have loaded_{stem} := symbol_prefix_loaded image {symbol_name} {symbol_indexes} {symbol_record} bias {count}",
            f"    d.dmem {stem}_placement text (by decide)",
            f"  have code_{stem} : BytesAt d.dmem {pc}.toBitVec {constant} := by",
            f"    simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded_{stem}",
        ]
    body += [
        f"  exact need_count_refines_exec stepReader ReaderScalarExecutor.reader owned d {base} stop bytes output payload old mapped code_need_count",
        "    (by simpa only [need_count_helper_target bias] using code_word) codeOwned",
        "    (by simpa only [need_count_helper_target bias] using helperOwned) headerOwned stackOwned disjoint outside",
        "    (by simpa only [need_count_helper_target bias] using helperOutside) countValid slot returnWord",
    ]
    arguments = ("owned bias d stop bytes output payload old mapped text codeOwned helperOwned headerOwned "
                 "stackOwned disjoint outside helperOutside countValid slot returnWord")
    names = ("need_count_refines_loaded", "need_count_safe_loaded", "need_count_witness_loaded")
    lines += reader_execution_lines(names, parameters, arguments, post, "13", base, body)
    changed = list(data[offset:offset+42])
    changed[35] ^= 1
    lines += [
        f"theorem need_count_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem need_count_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f"theorem need_count_reject_byte : image.slice {offset} 42 ≠ {changed} := by decide",
    ]
    return lines


def line_certificate_lines(hints, program_count, data):
    hint = hints["line_of"]
    placement = hint["placement"]
    word_hint = hints["rd_u64.part.0.isra.0"]
    word_placement = word_hint["placement"]
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 194 or address - word_placement[1] != 1696:
        raise SystemExit("reader line helper size or linked word distance differs")
    if placement[4:7] != word_placement[4:7]:
        raise SystemExit("expected line helper and word callee in the same text section")
    name = str(list(b"line_of"))
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f"(Int64.ofNat (bias+{address}))"
    helper = f"(Int64.ofNat (bias+{word_placement[1]}))"
    lines = [
        f"theorem line_placement : locateSymbol image {name} {indexes}=some {record} := by decide",
        f"theorem line_code : image.slice {offset} 194=readerLineBytes := by decide",
        "theorem line_loads (bias : Nat) (env : DataMem) : ∃ mem,",
        f"    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"    BytesAt mem (BitVec.ofNat 64 (bias+{address})) readerLineBytes := by",
        f"  have loaded := symbol_loads image {name} {indexes} {record} bias env line_placement",
        "  simpa only [line_code] using loaded",
        "theorem line_helper_target (bias : Nat) :",
        f"    {helper}={base}-1696 := by",
        f"  have target : Int64.ofNat {word_placement[1]}=Int64.ofNat {address}+Int64.ofInt (-1696) := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc,Int64.sub_eq_add_neg,",
        "    show (Int64.ofInt (-1696) : Int64)= -1696 by decide] using",
        "    congrArg (fun address : Int64 => Int64.ofNat bias+address) target",
    ]
    parameters = [
        f'    (bias : Nat) (owned : BitVec 64 → Prop)',
        f'    (tables : Mochi.Disk.R2.Read.T) (output : ByteArray) (payload : UInt64)',
        f'    (d : MachineData) (stop : Int64) (oldStart oldEnd oldSlot : Int)',
        f'    (mapped : MappedBuffer d.dmem (UInt64.ofBitVec ({base}+2115584).toBitVec) payload tables.chg)',
        f'    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)',
        f'    (codeOwned : ∀ index, index < readerLineBytes.length → owned ({base}.toBitVec+BitVec.ofNat 64 index))',
        f'    (helperOwned : ∀ index, index < readWordBytes.length → owned (({base}-1696).toBitVec+BitVec.ofNat 64 index))',
        f'    (stackOwned : ∀ index, index < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 index))',
        f'    (structureOwned : ∀ index, index < 16 → owned (({base}+2115584).toBitVec+BitVec.ofNat 64 index))',
        f'    (payloadOwned : ∀ index, index < tables.chg.size → owned (payload.toBitVec+BitVec.ofNat 64 index))',
        f'    (startDisjoint : ∀ address, owned address → ∀ index, index < 8 →',
        f'      address ≠ d.regs.rsi.toBitVec+BitVec.ofNat 64 index)',
        f'    (endDisjoint : ∀ address, owned address → ∀ index, index < 8 →',
        f'      address ≠ d.regs.rdx.toBitVec+BitVec.ofNat 64 index)',
        f'    (slotDisjoint : ∀ address, owned address → ∀ index, index < 8 →',
        f'      address ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)',
        f'    (outputDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →',
        f'      d.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ d.regs.rdx.toBitVec+BitVec.ofNat 64 second)',
        f'    (startSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →',
        f'      d.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)',
        f'    (endSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →',
        f'      d.regs.rdx.toBitVec+BitVec.ofNat 64 first ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)',
        f'    (outside : ∀ pc : Nat, pc < 194 → {base}+.ofNat pc ≠ stop)',
        f'    (helperOutside : {base}-1696 ≠ stop ∧ ({base}-1696)+4 ≠ stop)',
        f'    (bounded : 5*d.regs.rdi.toNat ≤ (2^64-1-16)/8)',
        f'    (ordered : (if d.regs.rdi.toNat == 0 then 0 else Mochi.Disk.R2.Read.cell tables.chg (5*(d.regs.rdi.toNat-1))) ≤',
        f'      Mochi.Disk.R2.Read.cell tables.chg (5*d.regs.rdi.toNat))',
        f'    (startWritable : Mem.loadInt d.dmem d.regs.rsi.toBitVec 8=some oldStart)',
        f'    (endWritable : Mem.loadInt d.dmem d.regs.rdx.toBitVec 8=some oldEnd)',
        f'    (slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldSlot)',
        f'    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)',
    ]
    post = '(fun final =>\n      LineReturn owned d ((if d.regs.rdi.toNat == 0 then 0 else Mochi.Disk.R2.Read.cell tables.chg (5*(d.regs.rdi.toNat-1))))\n        (Mochi.Disk.R2.Read.cell tables.chg (5*d.regs.rdi.toNat)) final ∧\n      (Mochi.Disk.R2.Read.lineOf tables d.regs.rdi.toNat).run output=\n        (Except.ok ((if d.regs.rdi.toNat == 0 then 0 else Mochi.Disk.R2.Read.cell tables.chg (5*(d.regs.rdi.toNat-1))),\n          Mochi.Disk.R2.Read.cell tables.chg (5*d.regs.rdi.toNat)),output))'
    body = []
    for stem, entry, place, count, constant, pc in [
        ("line", hint, placement, 194, "readerLineBytes", base),
        ("word", word_hint, word_placement, 5, "readWordBytes", helper),
    ]:
        symbol = "line_of" if stem == "line" else "rd_u64.part.0.isra.0"
        symbol_name = str(list(symbol.encode("ascii")))
        symbol_record = "⟨" + ",".join(map(str, place)) + "⟩"
        symbol_indexes = f"{entry['symtab']} {entry['symbol']} {entry['load']}"
        body += [
            f"  have loaded_{stem} := symbol_prefix_loaded image {symbol_name} {symbol_indexes} {symbol_record} bias {count}",
            f"    d.dmem {stem}_placement text (by decide)",
            f"  have code_{stem} : BytesAt d.dmem {pc}.toBitVec {constant} := by",
            f"    simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded_{stem}",
        ]
    body += [
        f'  exact reader_line_refines_exec stepReader ReaderScalarExecutor.reader owned tables output payload d {base} stop oldStart oldEnd oldSlot mapped code_line',
        "    (by simpa only [line_helper_target bias] using code_word)",
        f'    codeOwned helperOwned stackOwned structureOwned payloadOwned startDisjoint endDisjoint slotDisjoint',
        f'    outputDisjoint startSlotDisjoint endSlotDisjoint outside helperOutside bounded ordered',
        f'    startWritable endWritable slot returnWord',
    ]
    arguments = ("bias owned tables output payload d stop oldStart oldEnd oldSlot mapped text "
                 "codeOwned helperOwned stackOwned structureOwned payloadOwned startDisjoint endDisjoint slotDisjoint "
                 "outputDisjoint startSlotDisjoint endSlotDisjoint outside helperOutside bounded ordered "
                 "startWritable endWritable slot returnWord")
    names = ("line_refines_loaded", "line_safe_loaded", "line_witness_loaded")
    lines += reader_execution_lines(names, parameters, arguments, post, "44", base, body)
    changed = list(data[offset:offset+194])
    changed[68] ^= 1
    lines += [
        f"theorem line_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem line_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f"theorem line_reject_byte : image.slice {offset} 194 ≠ {changed} := by decide",
    ]
    return lines


def put_char_certificate_lines(hint, program_count, data):
    placement = hint['placement']
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 118:
        raise SystemExit('reader character helper size differs')
    name = str(list(b'put_ch'))
    record = '⟨' + ','.join(map(str, placement)) + '⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f'(Int64.ofNat (bias+{address}))'
    start = f'⟨⟨d,{base}⟩,⟨initial,none⟩⟩'
    post = f'(Syscall.PutCharResult owned d {base} stop initial payload d.regs.rdi.toUInt8)'
    parameters = [
        '    (bias : Nat) (owned : BitVec 64 → Prop) (d : MachineData) (stop : Int64)',
        '    (initial : Syscall.OutputWorld) (payload : ByteArray) (oldByte : Int)',
        f'    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)',
        f'    (payloadRead : BytesAt d.dmem ({base}+2121216).toBitVec payload.toList)',
        '    (limit : payload.size ≤ 65536)',
        f'    (codeOwned : ∀ index, index < Syscall.putCharBytes.length → owned ({base}.toBitVec+BitVec.ofNat 64 index))',
        '    (stackOwned : ∀ index, index < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 index))',
        f'    (byteDisjoint : ∀ address, owned address → address ≠ Syscall.putCharSlot {base} payload.size)',
        '    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →',
        f'      address ≠ ({base}+2121184).toBitVec+BitVec.ofNat 64 index)',
        f'    (byteSlot : Mem.loadInt d.dmem (Syscall.putCharSlot {base} payload.size) 1=some oldByte)',
        f'    (countWord : Mem.loadInt d.dmem ({base}+2121184).toBitVec 8=some (payload.size : Int))',
        '    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)',
        f'    (outside : ∀ offset : Nat, offset < 118 → {base}+Int64.ofNat offset ≠ stop)',
        '    (config : Syscall.Config)',
        '    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧',
        '      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)',
        '    (target : config.lstar.toNat < 2^47 ∨ 2^64-2^47 ≤ config.lstar.toNat)',
        f'    (user : ∀ offset : Nat, offset ∈ [67,114] → 0 ≤ ({base}+Int64.ofNat offset).toInt ∧',
        f'      ({base}+Int64.ofNat offset).toInt+2 < 2^47)',
    ]
    arguments = ('bias owned d stop initial payload oldByte text payloadRead limit codeOwned stackOwned '
                 'byteDisjoint countDisjoint byteSlot countWord returnWord outside config mode target user')
    lines = [
        f'theorem put_char_placement : locateSymbol image {name} {indexes}=some {record} := by decide',
        f'theorem put_char_code : image.slice {offset} 118=Syscall.putCharBytes := by decide',
        'theorem put_char_loads (bias : Nat) (env : DataMem) : ∃ mem,',
        f'    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧',
        f'    BytesAt mem (BitVec.ofNat 64 (bias+{address})) Syscall.putCharBytes := by',
        f'  have loaded := symbol_loads image {name} {indexes} {record} bias env put_char_placement',
        '  simpa only [put_char_code] using loaded',
        'theorem put_char_complete_loaded', *parameters,
        f'    : Eventually Syscall.outputMachine {post} {start} := by',
        f'  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 118',
        '    d.dmem put_char_placement text (by decide)',
        f'  have code : BytesAt d.dmem {base}.toBitVec Syscall.putCharBytes := by',
        "    simpa only [Int64.toBitVec_ofNat',put_char_code] using loaded",
        f'  apply Syscall.put_char_complete_world owned d initial payload {base} stop oldByte',
        '  refine ⟨code,payloadRead,limit,codeOwned,stackOwned,byteDisjoint,countDisjoint,byteSlot,',
        '    countWord,returnWord,outside,?_⟩',
        '  intro current output offset member',
        f'  exact Syscall.output_admission ⟨current,{base}+Int64.ofNat offset⟩ output config mode',
        '    (user offset member) target',
        'theorem put_char_safe_loaded', *parameters,
        f'    : ∀ count, safePrefix Syscall.outputMachine {post} count {start} := by',
        f'  exact eventually_safe_prefixes (put_char_complete_loaded {arguments})',
        'theorem put_char_witness_loaded', *parameters,
        f'    : ∃ final, {post} final := by',
        f'  exact Syscall.output_eventually_witness _ _ (put_char_complete_loaded {arguments})',
        'theorem put_char_refines_loaded', *parameters,
        '    (final : WorldState Syscall.ProcessWorld)',
        f'    (result : {post} final) (live : final.world.status=none)',
        '    : ∃ pending : ByteArray, pending.size ≤ 65536 ∧',
        f'        Mem.loadInt final.cpu.data.dmem ({base}+2121184).toBitVec 8=some (pending.size : Int) ∧',
        f'        BytesAt final.cpu.data.dmem ({base}+2121216).toBitVec pending.toList ∧',
        '        (Mochi.Disk.R2.Read.put ⟨#[d.regs.rdi.toUInt8]⟩).run (initial.stdout++payload)=',
        '          (Except.ok (),final.world.output.stdout++pending) := by',
        f'  exact (Syscall.put_char_result_refines owned d {base} stop initial payload d.regs.rdi.toUInt8 final result live).2.2',
        'theorem put_char_frame_loaded', *parameters,
        '    (final : WorldState Syscall.ProcessWorld)',
        f'    (result : {post} final) (live : final.world.status=none)',
        '    : (∃ value : UInt8, ByteReturn owned d value final.cpu) ∧ final.cpu.data.zmms=d.zmms := by',
        f'  exact Syscall.put_char_result_frame owned d {base} stop initial payload d.regs.rdi.toUInt8 final result live',
    ]
    changed = list(data[offset:offset+118])
    changed[115] ^= 1
    lines += [
        f"theorem put_char_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem put_char_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f'theorem put_char_reject_byte : image.slice {offset} 118 ≠ {changed} := by decide',
    ]
    return lines


def put_string_certificate_lines(hint, program_count, data):
    placement = hint['placement']
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 148:
        raise SystemExit('reader string helper size differs')
    name = str(list(b'put_str'))
    record = '⟨' + ','.join(map(str, placement)) + '⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f'(Int64.ofNat (bias+{address}))'
    start = f'⟨⟨d,{base}⟩,⟨initial,none⟩⟩'
    post = (f'(StringResult owned d {base} stop initial.stderr '
            '(initial.stdout.toList++payload.toList++stringText.toList))')
    parameters = [
        '    (bias : Nat) (owned : BitVec 64 → Prop) (d : MachineData) (stop : Int64)',
        '    (initial : Syscall.OutputWorld) (payload stringText : ByteArray)',
        f'    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)',
        f'    (payloadRead : BytesAt d.dmem ({base}+2121648).toBitVec payload.toList)',
        '    (limit : payload.size ≤ 65536)',
        f'    (codeOwned : ∀ index, index < putStringBytes.length → owned ({base}.toBitVec+BitVec.ofNat 64 index))',
        '    (stackOwned : ∀ index, index < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 index))',
        '    (bufferDisjoint : ∀ address, owned address → ∀ index, index < 65536 →',
        f'      address ≠ ({base}+2121648).toBitVec+BitVec.ofNat 64 index)',
        '    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →',
        f'      address ≠ ({base}+2121616).toBitVec+BitVec.ofNat 64 index)',
        '    (bufferMapped : ∀ index, index < 65536 → ∃ value : UInt8,',
        f'      d.dmem.get? (({base}+2121648).toBitVec+BitVec.ofNat 64 index)=some value)',
        f'    (countWord : Mem.loadInt d.dmem ({base}+2121616).toBitVec 8=some (payload.size : Int))',
        '    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)',
        f'    (outside : ∀ offset : Nat, offset < 148 → {base}+Int64.ofNat offset ≠ stop)',
        '    (source : BytesAt d.dmem d.regs.rdi.toBitVec (stringText.toList++[0]))',
        '    (sourceOwned : ∀ index, index < (stringText.toList++[0]).length →',
        '      owned (d.regs.rdi.toBitVec+BitVec.ofNat 64 index))',
        '    (nonzero : ∀ byte, byte ∈ stringText.toList → byte ≠ 0)',
        '    (config : Syscall.Config)',
        '    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧',
        '      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)',
        '    (target : config.lstar.toNat < 2^47 ∨ 2^64-2^47 ≤ config.lstar.toNat)',
        f'    (user : ∀ offset : Nat, offset ∈ [99,144] → 0 ≤ ({base}+Int64.ofNat offset).toInt ∧',
        f'      ({base}+Int64.ofNat offset).toInt+2 < 2^47)',
    ]
    arguments = ('bias owned d stop initial payload stringText text payloadRead limit codeOwned stackOwned '
                 'bufferDisjoint countDisjoint bufferMapped countWord returnWord outside '
                 'source sourceOwned nonzero config mode target user')
    result_parameters = [
        '    (final : WorldState Syscall.ProcessWorld)',
        f'    (result : {post} final) (live : final.world.status=none)',
    ]
    lines = [
        f'theorem put_string_placement : locateSymbol image {name} {indexes}=some {record} := by decide',
        f'theorem put_string_code : image.slice {offset} 148=putStringBytes := by decide',
        'theorem put_string_loads (bias : Nat) (env : DataMem) : ∃ mem,',
        f'    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧',
        f'    BytesAt mem (BitVec.ofNat 64 (bias+{address})) putStringBytes := by',
        f'  have loaded := symbol_loads image {name} {indexes} {record} bias env put_string_placement',
        '  simpa only [put_string_code] using loaded',
        'theorem put_string_complete_loaded', *parameters,
        f'    : Eventually stringMachine {post} {start} := by',
        f'  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 148',
        '    d.dmem put_string_placement text (by decide)',
        f'  have code : BytesAt d.dmem {base}.toBitVec putStringBytes := by',
        "    simpa only [Int64.toBitVec_ofNat',put_string_code] using loaded",
        f'  have resources : StringResources owned d {base} stop := by',
        '    refine ⟨code,codeOwned,stackOwned,bufferDisjoint,countDisjoint,returnWord,outside,?_⟩',
        '    intro current output offset member',
        f'    exact Syscall.output_admission ⟨current,{base}+Int64.ofNat offset⟩ output config mode',
        '      (user offset member) target',
        f'  have pending : StringPending owned d {base} payload d :=',
        '    ⟨StringFrame.refl owned d,limit,countWord,payloadRead,bufferMapped⟩',
        f'  exact put_string_world owned d {base} stop resources stringText.toList payload initial',
        '    pending source sourceOwned nonzero',
        'theorem put_string_safe_loaded', *parameters,
        f'    : ∀ count, safePrefix stringMachine {post} count {start} := by',
        f'  exact eventually_safe_prefixes (put_string_complete_loaded {arguments})',
        'theorem put_string_witness_loaded', *parameters,
        f'    : ∃ final, {post} final := by',
        f'  exact string_eventually_witness _ _ (put_string_complete_loaded {arguments})',
        'theorem put_string_refines_loaded', *parameters, *result_parameters,
        '    : ∃ pending : ByteArray, pending.size ≤ 65536 ∧',
        f'        Mem.loadInt final.cpu.data.dmem ({base}+2121616).toBitVec 8=some (pending.size : Int) ∧',
        f'        BytesAt final.cpu.data.dmem ({base}+2121648).toBitVec pending.toList ∧',
        '        (Mochi.Disk.R2.Read.put stringText).run (initial.stdout++payload)=',
        '          (Except.ok (),final.world.output.stdout++pending) := by',
        f'  exact (put_string_result_refines owned d {base} stop initial payload stringText final result live).2.2',
        'theorem put_string_utf8_refines_loaded', *parameters, *result_parameters,
        '    (leanText : String) (encoding : stringText=leanText.toUTF8)',
        '    : ∃ pending : ByteArray, pending.size ≤ 65536 ∧',
        f'        Mem.loadInt final.cpu.data.dmem ({base}+2121616).toBitVec 8=some (pending.size : Int) ∧',
        f'        BytesAt final.cpu.data.dmem ({base}+2121648).toBitVec pending.toList ∧',
        '        (Mochi.Disk.R2.Read.putS leanText).run (initial.stdout++payload)=',
        '          (Except.ok (),final.world.output.stdout++pending) := by',
        '  subst stringText',
        f'  exact put_string_result_refines_string owned d {base} stop initial payload leanText final result live',
        'theorem put_string_frame_loaded', *parameters, *result_parameters,
        '    : (∃ value : UInt8, ByteReturn owned d value final.cpu) ∧ final.cpu.data.zmms=d.zmms := by',
        f'  exact put_string_result_frame owned d {base} stop initial payload stringText final result live',
    ]
    changed = list(data[offset:offset+148])
    changed[145] ^= 1
    lines += [
        f"theorem put_string_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem put_string_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f'theorem put_string_reject_byte : image.slice {offset} 148 ≠ {changed} := by decide',
    ]
    return lines


def put_number_certificate_lines(hint, program_count, data):
    placement = hint['placement']
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 270:
        raise SystemExit('reader numeric helper size differs')
    name = str(list(b'put_u64'))
    record = '⟨' + ','.join(map(str, placement)) + '⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f'(Int64.ofNat (bias+{address}))'
    start = f'⟨⟨d,{base}⟩,⟨initial,none⟩⟩'
    post = (f'(NumberResult callerOwned d {base} stop initial.stderr '
            '(initial.stdout.toList++payload.toList++(toString d.regs.rdi.toNat).toUTF8.toList))')
    parameters = [
        '    (bias : Nat) (callerOwned generationOwned outputOwned : BitVec 64 → Prop)',
        '    (d : MachineData) (stop : Int64) (initial : Syscall.OutputWorld) (payload : ByteArray)',
        f'    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)',
        f'    (codeOwned : ∀ index, index < putNumberBytes.length → callerOwned ({base}.toBitVec+BitVec.ofNat 64 index))',
        '    (protectedGeneration : ∀ address, callerOwned address → generationOwned address)',
        '    (protectedOutput : ∀ address, callerOwned address → outputOwned address)',
        '    (protectedSaveDisjoint : ∀ address, callerOwned address → ∀ index, index < 8 →',
        '      address ≠ numberSavedSlot d+BitVec.ofNat 64 index)',
        '    (savedGeneration : ∀ index, index < 8 → generationOwned (numberSavedSlot d+BitVec.ofNat 64 index))',
        '    (savedOutput : ∀ index, index < 8 → outputOwned (numberSavedSlot d+BitVec.ofNat 64 index))',
        '    (scratchOutput : ∀ index, index < 20 → outputOwned (numberScratch d+BitVec.ofNat 64 index))',
        '    (generationSeparate : ∀ address, generationOwned address → ∀ index, index < 20 →',
        '      address ≠ numberScratch d+BitVec.ofNat 64 index)',
        '    (bufferGeneration : ∀ index, index < 65536 →',
        f'      generationOwned (({base}+2121488).toBitVec+BitVec.ofNat 64 index))',
        '    (countGeneration : ∀ index, index < 8 →',
        f'      generationOwned (({base}+2121456).toBitVec+BitVec.ofNat 64 index))',
        '    (outputByteDisjoint : ∀ address, outputOwned address → ∀ index, index < 65536 →',
        f'      address ≠ ({base}+2121488).toBitVec+BitVec.ofNat 64 index)',
        '    (outputCountDisjoint : ∀ address, outputOwned address → ∀ index, index < 8 →',
        f'      address ≠ ({base}+2121456).toBitVec+BitVec.ofNat 64 index)',
        '    (savedMapped : ∃ old : Int, Mem.loadInt d.dmem (numberSavedSlot d) 8=some old)',
        '    (scratchMapped : ∀ index, index < 20 → ∃ byte,',
        '      d.dmem.get? (numberScratch d+BitVec.ofNat 64 index)=some byte)',
        '    (bufferMapped : ∀ index, index < 65536 → ∃ byte,',
        f'      d.dmem.get? (({base}+2121488).toBitVec+BitVec.ofNat 64 index)=some byte)',
        f'    (bufferBytes : BytesAt d.dmem ({base}+2121488).toBitVec payload.toList)',
        f'    (countWord : Mem.loadInt d.dmem ({base}+2121456).toBitVec 8=some (payload.size : Int))',
        '    (capacity : payload.size ≤ 65536)',
        '    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)',
        '    (returnOwned : ∀ index, index < 8 → callerOwned (d.regs.rsp.toBitVec+BitVec.ofNat 64 index))',
        f'    (returnOutside : {base}+195 ≠ stop ∧ {base}+196 ≠ stop)',
        '    (config : Syscall.Config)',
        '    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧',
        '      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)',
        '    (target : config.lstar.toNat < 2^47 ∨ 2^64-2^47 ≤ config.lstar.toNat)',
        f'    (user : ∀ offset : Nat, offset ∈ [227,266] → 0 ≤ ({base}+Int64.ofNat offset).toInt ∧',
        f'      ({base}+Int64.ofNat offset).toInt+2 < 2^47)',
    ]
    arguments = ('bias callerOwned generationOwned outputOwned d stop initial payload text codeOwned '
                 'protectedGeneration protectedOutput protectedSaveDisjoint savedGeneration savedOutput '
                 'scratchOutput generationSeparate bufferGeneration countGeneration outputByteDisjoint '
                 'outputCountDisjoint savedMapped scratchMapped bufferMapped bufferBytes countWord '
                 'capacity returnWord returnOwned returnOutside config mode target user')
    result_parameters = [
        '    (final : WorldState Syscall.ProcessWorld)',
        f'    (result : {post} final) (live : final.world.status=none)',
    ]
    lines = [
        f'theorem put_number_placement : locateSymbol image {name} {indexes}=some {record} := by decide',
        f'theorem put_number_code : image.slice {offset} 270=putNumberBytes := by decide',
        'theorem put_number_loads (bias : Nat) (env : DataMem) : ∃ mem,',
        f'    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧',
        f'    BytesAt mem (BitVec.ofNat 64 (bias+{address})) putNumberBytes := by',
        f'  have loaded := symbol_loads image {name} {indexes} {record} bias env put_number_placement',
        '  simpa only [put_number_code] using loaded',
        'theorem put_number_complete_loaded', *parameters,
        f'    : Eventually numberMachine {post} {start} := by',
        f'  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 270',
        '    d.dmem put_number_placement text (by decide)',
        f'  have code : BytesAt d.dmem {base}.toBitVec putNumberBytes := by',
        "    simpa only [Int64.toBitVec_ofNat',put_number_code] using loaded",
        f'  have resources : NumberNativeResources callerOwned generationOwned outputOwned d {base} stop payload := by',
        '    refine ⟨code,codeOwned,protectedGeneration,protectedOutput,protectedSaveDisjoint,',
        '      savedGeneration,savedOutput,scratchOutput,generationSeparate,bufferGeneration,countGeneration,',
        '      outputByteDisjoint,outputCountDisjoint,savedMapped,scratchMapped,bufferMapped,bufferBytes,',
        '      countWord,capacity,returnWord,returnOwned,returnOutside,?_⟩',
        '    intro current output offset member',
        f'    exact Syscall.output_admission ⟨current,{base}+Int64.ofNat offset⟩ output config mode',
        '      (user offset member) target',
        f'  exact put_number_world callerOwned generationOwned outputOwned d {base} stop payload initial resources',
        'theorem put_number_safe_loaded', *parameters,
        f'    : ∀ count, safePrefix numberMachine {post} count {start} := by',
        f'  exact eventually_safe_prefixes (put_number_complete_loaded {arguments})',
        'theorem put_number_witness_loaded', *parameters,
        f'    : ∃ final, {post} final := by',
        f'  exact number_eventually_witness _ _ (put_number_complete_loaded {arguments})',
        'theorem put_number_refines_loaded', *parameters, *result_parameters,
        '    : ∃ pending : ByteArray, pending.size ≤ 65536 ∧',
        f'        Mem.loadInt final.cpu.data.dmem ({base}+2121456).toBitVec 8=some (pending.size : Int) ∧',
        f'        BytesAt final.cpu.data.dmem ({base}+2121488).toBitVec pending.toList ∧',
        '        (Mochi.Disk.R2.Read.putS (toString d.regs.rdi.toNat)).run (initial.stdout++payload)=',
        '          (Except.ok (),final.world.output.stdout++pending) := by',
        f'  exact (put_number_result_refines callerOwned d {base} stop initial payload final result live).2.2',
        'theorem put_number_frame_loaded', *parameters, *result_parameters,
        '    : (∃ value : UInt8, ByteReturn callerOwned d value final.cpu) ∧ final.cpu.data.zmms=d.zmms := by',
        f'  exact put_number_result_frame callerOwned d {base} stop initial payload final result live',
    ]
    changed = list(data[offset:offset+270])
    changed[89] ^= 1
    lines += [
        f"theorem put_number_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem put_number_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f'theorem put_number_reject_byte : image.slice {offset} 270 ≠ {changed} := by decide',
    ]
    return lines


def span_certificate_lines(hints, program_count, data):
    hint = hints['span_of.part.0']
    word = hints['rd_u64.part.0.isra.0']
    placement = hint['placement']
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 189:
        raise SystemExit('reader escaped-span helper size differs')
    name = str(list(b'span_of.part.0'))
    word_name = str(list(b'rd_u64.part.0.isra.0'))
    record = '⟨' + ','.join(map(str, placement)) + '⟩'
    word_record = '⟨' + ','.join(map(str, word['placement'])) + '⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    word_indexes = f"{word['symtab']} {word['symbol']} {word['load']}"
    base = f'(Int64.ofNat (bias+{address}))'
    parameters = [
        '    (owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)',
        '    (output : ByteArray) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)',
        '    (oldSlot oldOffset oldLength : Int)',
        f'    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec ({base}+2115808).toBitVec) payload tables.big)',
        f'    (text : TextLoaded image {text_offset} {text_address} {text_size} bias data.dmem)',
        f'    (codeOwned : ∀ index, index<readerSpanBytes.length → owned ({base}.toBitVec+BitVec.ofNat 64 index))',
        f'    (helperOwned : ∀ index, index<readWordBytes.length → owned (({base}-1504).toBitVec+BitVec.ofNat 64 index))',
        '    (stackOwned : ∀ index, index<8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))',
        f'    (structureOwned : ∀ index, index<16 → owned (({base}+2115808).toBitVec+BitVec.ofNat 64 index))',
        '    (payloadOwned : ∀ index, index<tables.big.size → owned (payload.toBitVec+BitVec.ofNat 64 index))',
        '    (slotDisjoint : ∀ address, owned address → ∀ index, index<8 →',
        '      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)',
        '    (offsetDisjoint : ∀ address, owned address → ∀ index, index<8 →',
        '      address≠data.regs.rsi.toBitVec+BitVec.ofNat 64 index)',
        '    (lengthDisjoint : ∀ address, owned address → ∀ index, index<8 →',
        '      address≠data.regs.rdx.toBitVec+BitVec.ofNat 64 index)',
        '    (outputDisjoint : ∀ first, first<8 → ∀ last, last<8 →',
        '      data.regs.rsi.toBitVec+BitVec.ofNat 64 first≠data.regs.rdx.toBitVec+BitVec.ofNat 64 last)',
        '    (offsetSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →',
        '      data.regs.rsi.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)',
        '    (lengthSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →',
        '      data.regs.rdx.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)',
        f'    (outside : ∀ pc : Nat, pc<189 → {base}+Int64.ofNat pc≠stop)',
        f'    (helperOutside : {base}-1504≠stop ∧ ({base}-1504)+4≠stop)',
        '    (offsetWritable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some oldOffset)',
        '    (lengthWritable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some oldLength)',
        '    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)',
        '    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)',
        '    (escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1)',
        '    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)',
        '    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)',
    ]
    arguments = ('owned tables output payload data ' + base +
                 ' stop oldSlot oldOffset oldLength mapped code helper codeOwned helperOwned stackOwned '
                 'structureOwned payloadOwned slotDisjoint offsetDisjoint lengthDisjoint outputDisjoint '
                 'offsetSlotDisjoint lengthSlotDisjoint outside helperOutside offsetWritable lengthWritable '
                 'slot returnWord escaped countValid rowValid')
    post = '((fun final => ∃ offset length flag,\n      (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=(Except.ok (offset,length,flag),output) ∧\n      SpanReturn owned data offset length flag.toNat.toUInt64 final))'
    lines = [
        f'theorem span_placement : locateSymbol image {name} {indexes}=some {record} := by decide',
        f'theorem span_code : image.slice {offset} 189=readerSpanBytes := by decide',
        'theorem span_helper_target (bias : Nat) :',
        f"    Int64.ofNat (bias+{word['placement'][1]})={base}-1504 := by",
        f"  have target : Int64.ofNat {word['placement'][1]}=Int64.ofNat {address}+Int64.ofInt (-1504) := by decide",
        '  simpa only [Int64.ofNat_add,Int64.add_assoc,Int64.sub_eq_add_neg,',
        '    show (Int64.ofInt (-1504) : Int64)= -1504 by decide] using',
        '    congrArg (fun address : Int64 => Int64.ofNat bias+address) target',
        'theorem span_loads (bias : Nat) (env : DataMem) : ∃ mem,',
        f'    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧',
        f'    BytesAt mem {base}.toBitVec readerSpanBytes ∧',
        f'    BytesAt mem ({base}-1504).toBitVec readWordBytes := by',
        f'  obtain ⟨mem,text,loaded⟩ := symbol_loads image {name} {indexes} {record} bias env span_placement',
        f'  have helper := symbol_prefix_loaded image {word_name} {word_indexes} {word_record} bias 5',
        '    mem word_placement text (by decide)',
        '  refine ⟨mem,text,?_,?_⟩',
        "  · simpa only [Int64.toBitVec_ofNat',span_code] using loaded",
        '  · rw [←span_helper_target bias]',
        "    simpa only [Int64.toBitVec_ofNat',word_code] using helper",
    ]
    statements = [
        ('span_refines_loaded', 'span_refines_exec',
         f'runsWith (optionalCpuEngine spanCpu) stop {post} 47 ⟨data,{base}⟩'),
        ('span_safe_loaded', 'span_refines_safe',
         f'∀ count, safeForWith (optionalCpuEngine spanCpu) stop count ⟨data,{base}⟩'),
        ('span_witness_loaded', 'span_refines_witness',
         f'∃ final, final.pc=stop ∧ {post} final'),
    ]
    for target, theorem, conclusion in statements:
        lines += [
            f'theorem {target}', *parameters, f'    : {conclusion} := by',
            f'  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 189',
            '    data.dmem span_placement text (by decide)',
            f'  have code : BytesAt data.dmem {base}.toBitVec readerSpanBytes := by',
            "    simpa only [Int64.toBitVec_ofNat',span_code] using loaded",
            f'  have helperLoaded := symbol_prefix_loaded image {word_name} {word_indexes} {word_record} bias 5',
            '    data.dmem word_placement text (by decide)',
            f'  have helper : BytesAt data.dmem ({base}-1504).toBitVec readWordBytes := by',
            '    rw [←span_helper_target bias]',
            "    simpa only [Int64.toBitVec_ofNat',word_code] using helperLoaded",
            f'  exact {theorem} {arguments}',
        ]
    changed = list(data[offset:offset+189])
    changed[-1] ^= 1
    lines += [
        f"theorem span_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem span_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f'theorem span_reject_byte : image.slice {offset} 189≠{changed} := by decide',
    ]
    return lines


def flush_certificate_lines(hint, program_count, data):
    placement = hint['placement']
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 84:
        raise SystemExit('reader flush helper size differs')
    name = str(list(b'flush_out'))
    record = '⟨' + ','.join(map(str, placement)) + '⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f'(Int64.ofNat (bias+{address}))'
    start = f'⟨⟨d,{base}⟩,⟨initial,none⟩⟩'
    post = f'(Syscall.FlushResult owned d {base} stop initial payload)'
    lines = [
        f'theorem flush_placement : locateSymbol image {name} {indexes}=some {record} := by decide',
        f'theorem flush_code : image.slice {offset} 84=Syscall.flushBytes := by decide',
        'theorem flush_loads (bias : Nat) (env : DataMem) : ∃ mem,',
        f'    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧',
        f'    BytesAt mem (BitVec.ofNat 64 (bias+{address})) Syscall.flushBytes := by',
        f'  have loaded := symbol_loads image {name} {indexes} {record} bias env flush_placement',
        '  simpa only [flush_code] using loaded',
    ]
    parameters = [
        '    (bias : Nat) (owned : BitVec 64 → Prop) (d : MachineData) (stop : Int64)',
        '    (initial : Syscall.OutputWorld) (payload : ByteArray)',
        f'    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)',
        f'    (payloadRead : BytesAt d.dmem ({base}+2121920).toBitVec payload.toList)',
        '    (limit : payload.size ≤ 65536)',
        f'    (codeOwned : ∀ index, index < Syscall.flushBytes.length → owned ({base}.toBitVec+BitVec.ofNat 64 index))',
        '    (stackOwned : ∀ index, index < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 index))',
        '    (disjoint : ∀ address, owned address → ∀ index, index < 8 →',
        f'      address ≠ ({base}+2121888).toBitVec+BitVec.ofNat 64 index)',
        f'    (countWord : Mem.loadInt d.dmem ({base}+2121888).toBitVec 8=some (payload.size : Int))',
        '    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)',
        f'    (outside : ∀ offset : Nat, offset < 84 → {base}+Int64.ofNat offset ≠ stop)',
        '    (config : Syscall.Config)',
        '    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧',
        '      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)',
        '    (target : config.lstar.toNat < 2^47 ∨ 2^64-2^47 ≤ config.lstar.toNat)',
        f'    (user : ∀ offset : Nat, offset ∈ [43,65] → 0 ≤ ({base}+Int64.ofNat offset).toInt ∧',
        f'      ({base}+Int64.ofNat offset).toInt+2 < 2^47)',
    ]
    arguments = ('bias owned d stop initial payload text payloadRead limit codeOwned stackOwned '
                 'disjoint countWord returnWord outside config mode target user')
    lines += [
        'theorem flush_complete_loaded', *parameters,
        f'    : Eventually Syscall.outputMachine {post} {start} := by',
        f'  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 84',
        '    d.dmem flush_placement text (by decide)',
        f'  have code : BytesAt d.dmem {base}.toBitVec Syscall.flushBytes := by',
        "    simpa only [Int64.toBitVec_ofNat',flush_code] using loaded",
        f'  apply Syscall.flush_complete_world owned d initial payload {base} stop',
        '  refine ⟨code,payloadRead,limit,codeOwned,stackOwned,disjoint,countWord,returnWord,outside,?_⟩',
        '  intro current output offset member',
        f'  exact Syscall.output_admission ⟨current,{base}+Int64.ofNat offset⟩ output config mode',
        '    (user offset member) target',
        'theorem flush_safe_loaded', *parameters,
        f'    : ∀ count, safePrefix Syscall.outputMachine {post} count {start} := by',
        f'  exact eventually_safe_prefixes (flush_complete_loaded {arguments})',
        'theorem flush_witness_loaded', *parameters,
        f'    : ∃ final, {post} final := by',
        f'  exact Syscall.output_eventually_witness _ _ (flush_complete_loaded {arguments})',
        'theorem flush_refines_loaded', *parameters,
        '    (final : WorldState Syscall.ProcessWorld)',
        f'    (result : {post} final) (live : final.world.status=none)',
        '    : (Mochi.Disk.R2.Read.put payload).run initial.stdout=',
        '        (Except.ok (),final.world.output.stdout) := by',
        f'  exact (Syscall.flush_result_refines owned d {base} stop initial payload final result live).2.1',
    ]
    changed = list(data[offset:offset+84])
    changed[44] ^= 1
    lines += [
        f"theorem flush_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem flush_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f'theorem flush_reject_byte : image.slice {offset} 84 ≠ {changed} := by decide',
    ]
    return lines


def parse_certificate_lines(hint, program_count, data):
    placement = hint["placement"]
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 101:
        raise SystemExit("reader decimal parser length differs")
    name = str(list(b"parse_u64.part.0"))
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    base = f"(Int64.ofNat (bias+{address}))"
    lines = [
        f"theorem parse_placement : locateSymbol image {name} {indexes}=some {record} := by decide",
        f"theorem parse_code : image.slice {offset} 101=readerParseBytes := by decide",
        "theorem parse_loads (bias : Nat) (env : DataMem) : ∃ mem,",
        f"    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"    BytesAt mem (BitVec.ofNat 64 (bias+{address})) readerParseBytes := by",
        f"  have loaded := symbol_loads image {name} {indexes} {record} bias env parse_placement",
        "  simpa only [parse_code] using loaded",
    ]
    parameters = [
        "    (owned : BitVec 64 → Prop) (bias : Nat) (d : MachineData) (stop : Int64)",
        "    (bytes : List UInt8) (old : Int)",
        f"    (text : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        f"    (codeOwned : ∀ index, index < readerParseBytes.length → owned ({base}.toBitVec+BitVec.ofNat 64 index))",
        "    (stackOwned : ∀ index, index < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 index))",
        "    (disjoint : ∀ address, owned address → ∀ index, index < 8 →",
        "      address ≠ d.regs.rsi.toBitVec+BitVec.ofNat 64 index)",
        f"    (outside : ∀ index : Nat, index < 101 → {base}+.ofNat index ≠ stop)",
        "    (readable : ∀ index, index ≤ bytes.length → Mem.loadInt d.dmem",
        "      (d.regs.rdi.toBitVec+BitVec.ofNat 64 index) 1=some ((bytes[index]?.getD 0).toNat : Int))",
        "    (nonempty : bytes ≠ [])",
        "    (nonzero : ∀ byte, byte ∈ bytes → byte ≠ 0)",
        "    (writable : Mem.loadInt d.dmem d.regs.rsi.toBitVec 8=some old)",
        "    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt)",
    ]
    arguments = ("owned bias d stop bytes old text codeOwned stackOwned disjoint "
                 "outside readable nonempty nonzero writable returnWord")
    post = "(DecimalResult d (decimalParse 0 bytes))"
    steps = "(19*bytes.length+10)"
    state = f"⟨d,{base}⟩"
    lines += [
        "theorem parse_complete_loaded", *parameters,
        f"    : returnsWith fetchParserScalar stop {post} {steps} {state} := by",
        f"  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias 101",
        "    d.dmem parse_placement text (by decide)",
        f"  have code : BytesAt d.dmem {base}.toBitVec readerParseBytes := by",
        "    simpa only [Int64.toBitVec_ofNat',parse_code] using loaded",
        f"  exact reader_parse_complete owned d {base} stop bytes old code codeOwned stackOwned disjoint",
        "    outside readable nonempty nonzero writable returnWord",
        "theorem parse_safe_loaded", *parameters,
        f"    : ∀ count, safeForWith (stepWith fetchParserScalar) stop count {state} := by",
        f"  apply runsWith_safeFor (stepWith fetchParserScalar) stop {post} {steps} {state}",
        "  rw [runsWith_base]",
        f"  exact parse_complete_loaded {arguments}",
        "theorem parse_witness_loaded", *parameters,
        f"    : ∃ final, final.pc=stop ∧ {post} final := by",
        f"  apply runsWith_witness (stepWith fetchParserScalar) stop {post} {steps} {state}",
        "  rw [runsWith_base]",
        f"  exact parse_complete_loaded {arguments}",
    ]
    changed = list(data[offset:offset + length])
    changed[-1] ^= 1
    lines += [
        f"theorem parse_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
        f"theorem parse_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
        f"theorem parse_reject_byte : image.slice {offset} 101 ≠ {changed} := by decide",
    ]
    return lines


def error_certificate_lines(hints, program_count, data):
    functions = {
        'die3': ('die3', 152, 'readerDie3Bytes'),
        'die': ('die', 9, 'readerDieBytes'),
        'damaged': ('damaged', 19, 'readerDamagedBytes'),
    }
    lines = []
    for stem, (symbol, length, constant) in functions.items():
        hint = hints[symbol]
        placement = hint['placement']
        offset, address, actual_length, _, text_offset, text_address, text_size, *_ = placement
        if actual_length != length:
            raise ValueError(f'reader {symbol} symbol size differs')
        name = str(list(symbol.encode('ascii')))
        record = '⟨' + ','.join(map(str, placement)) + '⟩'
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        base = f'(Int64.ofNat (bias+{address}))'
        changed = list(data[offset:offset+length])
        changed[-1] ^= 1
        lines += [
            f'theorem {stem}_placement : locateSymbol image {name} {indexes}=some {record} := by decide',
            f'theorem {stem}_code : image.slice {offset} {length}={constant} := by decide',
            f'theorem {stem}_loads (bias : Nat) (env : DataMem) : ∃ mem,',
            f'    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧',
            f'    BytesAt mem {base}.toBitVec {constant} := by',
            f'  obtain ⟨mem,text,loaded⟩ := symbol_loads image {name} {indexes} {record} bias env {stem}_placement',
            f"  exact ⟨mem,text,by simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded⟩",
            f"theorem {stem}_reject_symbol : locateSymbol image {name} {hint['symtab']} 0 {hint['load']}=none := by decide",
            f"theorem {stem}_reject_load : locateSymbol image {name} {hint['symtab']} {hint['symbol']} {program_count}=none := by decide",
            f'theorem {stem}_reject_byte : image.slice {offset} {length}≠{changed} := by decide',
        ]

    for name, source, target, displacement in [
        ('damaged_die_target', 'damaged', 'die', -16),
        ('damaged_die3_target', 'damaged', 'die3', -176),
        ('die3_flush_target', 'die3', 'flush_out', -832),
        ('die3_string_target', 'die3', 'put_str', -560),
        ('die3_byte_target', 'die3', 'put_ch', -128),
    ]:
        source_address = hints[source]['placement'][1]
        target_address = hints[target]['placement'][1]
        lines += [
            f'theorem {name} (bias : Nat) :',
            f'    Int64.ofNat (bias+{target_address})=Int64.ofNat (bias+{source_address})+Int64.ofInt ({displacement}) := by',
            f'  have target : Int64.ofNat {target_address}=Int64.ofNat {source_address}+Int64.ofInt ({displacement}) := by decide',
            '  simpa only [Int64.ofNat_add,Int64.add_assoc] using',
            '    congrArg (fun address : Int64 => Int64.ofNat bias+address) target',
        ]

    damaged = hints['damaged']
    placement = damaged['placement']
    _, address, _, _, text_offset, text_address, text_size, *_ = placement
    base = f'(Int64.ofNat (bias+{address}))'
    lines += [
        'theorem damaged_handler_loads (bias : Nat) (env : DataMem) : ∃ mem,',
        f'    TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧',
        f'    BytesAt mem {base}.toBitVec readerDamagedBytes ∧',
        f'    BytesAt mem ({base}+Int64.ofInt (-16)).toBitVec readerDieBytes ∧',
        f'    BytesAt mem ({base}+Int64.ofInt (-176)).toBitVec readerDie3Bytes := by',
        '  obtain ⟨mem,text,damaged⟩ := damaged_loads bias env',
    ]
    for stem, length, constant, displacement in [
        ('die', 9, 'readerDieBytes', -16),
        ('die3', 152, 'readerDie3Bytes', -176),
    ]:
        hint = hints[stem]
        name = str(list(stem.encode('ascii')))
        record = '⟨' + ','.join(map(str, hint['placement'])) + '⟩'
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        lines += [
            f'  have {stem} := symbol_prefix_loaded image {name} {indexes} {record} bias {length}',
            f'    mem {stem}_placement text (by decide)',
        ]
    lines += [
        '  refine ⟨mem,text,damaged,?_,?_⟩',
        '  · rw [←damaged_die_target bias]',
        "    simpa only [Int64.toBitVec_ofNat',die_code] using die",
        '  · rw [←damaged_die3_target bias]',
        "    simpa only [Int64.toBitVec_ofNat',die3_code] using die3",
    ]

    header = struct.unpack_from('<16sHHIQQQIHHHHHH', data)
    diagnostic_address = address + 14992
    segments = [struct.unpack_from('<IIQQQQQQ', data, header[5]+56*index)
                for index in range(header[10])]
    candidates = [(index, segment) for index, segment in enumerate(segments)
                  if segment[0] == 1 and segment[1] == 4 and segment[3] <= diagnostic_address
                  and diagnostic_address+54 <= segment[3]+segment[5]]
    if len(candidates) != 1:
        raise ValueError('expected one file-backed read-only diagnostic segment')
    index, segment = candidates[0]
    diagnostic_offset = segment[2]+diagnostic_address-segment[3]
    ph = header[5]+56*index
    changed = list(data[diagnostic_offset:diagnostic_offset+54])
    changed[0] ^= 1
    lines += [
        'theorem diagnostic_segment : headerOK image=true ∧',
        f'    {index}<image.word 56 2 ∧ image.word 32 8={header[5]} ∧',
        f'    image.word {ph} 4=1 ∧ image.word {ph+4} 4=4 ∧',
        f'    image.word {ph+8} 8={segment[2]} ∧ image.word {ph+16} 8={segment[3]} ∧',
        f'    image.word {ph+32} 8={segment[5]} ∧ image.word {ph+40} 8={segment[6]} ∧',
        f'    {segment[2]}+{segment[5]}≤image.size ∧ {segment[5]}≤{segment[6]} ∧',
        f'    {segment[3]}+{segment[6]}≤2^64 ∧ {segment[3]}≤{diagnostic_address} ∧',
        f'    {diagnostic_address}+54≤{segment[3]}+{segment[5]} ∧',
        f'    {diagnostic_offset}={segment[2]}+({diagnostic_address}-{segment[3]}) := by decide',
        f'theorem diagnostic_code : image.slice {diagnostic_offset} 54=errorDiagnosticBytes++[0] := by decide',
        'theorem diagnostic_loads (bias : Nat) (env : DataMem) : ∃ mem,',
        f'    TextLoaded image {diagnostic_offset} {diagnostic_address} 54 bias mem ∧',
        f'    BytesAt mem (BitVec.ofNat 64 (bias+{diagnostic_address})) (errorDiagnosticBytes++[0]) := by',
        f'  obtain ⟨mem,loaded,bytes⟩ := error_readonly_loads image {diagnostic_offset} {diagnostic_address} 54 bias env',
        '    (by decide) (by decide)',
        '  exact ⟨mem,loaded,by simpa only [diagnostic_code] using bytes⟩',
        'theorem diagnostic_loaded (bias : Nat) (mem : DataMem)',
        f'    (loaded : TextLoaded image {diagnostic_offset} {diagnostic_address} 54 bias mem) :',
        f'    BytesAt mem (BitVec.ofNat 64 (bias+{diagnostic_address})) (errorDiagnosticBytes++[0]) := by',
        f'  have bytes := error_readonly_loaded image {diagnostic_offset} {diagnostic_address} 54 bias mem loaded (by decide)',
        '  simpa only [diagnostic_code] using bytes',
        f'theorem diagnostic_reject_byte : image.slice {diagnostic_offset} 54≠{changed} := by decide',
    ]

    for stem, input_type, input_parameters, post, theorem, safe, witness in [
        ('die3', 'ErrorInitialFixedInputs', 'payload text',
         '(ErrorFixedResult (die3PrologueData data) initial payload text)',
         'die3_initial_fixed_world', 'die3_initial_fixed_safe', 'die3_initial_fixed_witness'),
        ('damaged', 'DamagedResources', 'payload', '(ErrorDamagedResult initial payload)',
         'damaged_world', 'damaged_safe', 'damaged_witness'),
    ]:
        hint = hints[stem]
        _, address, _, _, text_offset, text_address, text_size, *_ = hint['placement']
        base = f'(Int64.ofNat (bias+{address}))'
        parameters = [
            '    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)',
            '    (payload : ByteArray) (initial : OutputWorld)' + (' (text : List UInt8)' if stem == 'die3' else ''),
            f'    (resources : {input_type} owned data {base} {input_parameters})',
        ]
        initial_state = f'⟨⟨data,{base}⟩,⟨initial,none⟩⟩'
        arguments = f'owned data {base} {input_parameters} initial resources'
        if stem == 'damaged':
            arguments = f'owned data {base} payload initial resources'
        for suffix, application, conclusion in [
            ('complete_loaded', theorem, f'Eventually errorMachine {post} {initial_state}'),
            ('safe_loaded', safe, f'∀ count, safePrefix errorMachine {post} count {initial_state}'),
            ('witness_loaded', witness, f'∃ final, {post} final'),
        ]:
            lines += [f'theorem {stem}_{suffix}', *parameters, f'    : {conclusion} := by',
                      f'  exact {application} {arguments}']
    lines += [
        'theorem damaged_refines_loaded (α : Type) (initial : OutputWorld) (payload : ByteArray)',
        '    (final : WorldState ProcessWorld) (result : ErrorDamagedResult initial payload final)',
        '    (status : final.world.status=some 4) :',
        '    (Mochi.Disk.R2.Read.damaged (α := α)).run (initial.stdout++payload)=',
        '      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++payload) ∧',
        '    final.world.output.stdout.toList=(initial.stdout++payload).toList ∧',
        '    final.world.output.stderr.toList=',
        '      initial.stderr.toList++(Mochi.Disk.R2.Read.damagedMsg.toUTF8.toList++[10]) :=',
        '  damaged_native_spec α initial payload final result status',
    ]
    return lines

def caller_certificate_lines(hints):
    lines = """theorem damaged_initial_complete_loaded
    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data (Int64.ofNat (bias+4199792)) payload)
    : Eventually errorMachine (ErrorDamagedResult initial payload) ⟨⟨data,(Int64.ofNat (bias+4199792))⟩,⟨initial,none⟩⟩ :=
  damaged_initial_world owned data (Int64.ofNat (bias+4199792)) payload initial resources

theorem damaged_initial_safe_loaded
    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data (Int64.ofNat (bias+4199792)) payload)
    : ∀ count, safePrefix errorMachine (ErrorDamagedResult initial payload) count ⟨⟨data,(Int64.ofNat (bias+4199792))⟩,⟨initial,none⟩⟩ :=
  damaged_initial_safe owned data (Int64.ofNat (bias+4199792)) payload initial resources

theorem damaged_initial_witness_loaded
    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data (Int64.ofNat (bias+4199792)) payload)
    : ∃ final, (ErrorDamagedResult initial payload) final :=
  damaged_initial_witness owned data (Int64.ofNat (bias+4199792)) payload initial resources
""".splitlines()
    damaged_address = hints['damaged']['placement'][1]
    for stem, symbol, displacement in [
        ('rows', 'rows', -80),
        ('need_count', 'need_count', -32),
        ('span', 'span_of.part.0', -704),
    ]:
        address = hints[symbol]['placement'][1]
        lines += [
            f'theorem {stem}_damage_target (bias : Nat) :',
            f'    Int64.ofNat (bias+{damaged_address})=Int64.ofNat (bias+{address})+Int64.ofInt ({displacement}) := by',
            f'  have target : Int64.ofNat {damaged_address}=Int64.ofNat {address}+Int64.ofInt ({displacement}) := by decide',
            '  simpa only [Int64.ofNat_add,Int64.add_assoc] using',
            '    congrArg (fun address : Int64 => Int64.ofNat bias+address) target',
        ]

    for stem, symbol, length, constant, input_type, result_type in [
        ('rows', 'rows', 56, 'readerRowsBytes', 'RowsWorldInputs', 'RowsWorldResult'),
        ('need_count', 'need_count', 42, 'readerNeedCountBytes', 'NeedCountWorldInputs', 'NeedCountWorldResult'),
        ('span', 'span_of.part.0', 189, 'readerSpanBytes', 'SpanWorldInputs', 'SpanWorldResult'),
    ]:
        hint = hints[symbol]
        _, address, _, _, text_offset, text_address, text_size, *_ = hint['placement']
        base = f'(Int64.ofNat (bias+{address}))'
        name = str(list(symbol.encode('ascii')))
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        record = '⟨'+','.join(map(str, hint['placement']))+'⟩'
        if stem == 'span':
            arguments = f'retained owned tables tablePointer data {base} stop pending'
            parameters = [
                '    (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)',
                '    (tablePointer : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)',
                '    (pending : ByteArray) (initial : OutputWorld)',
            ]
            post = f'({result_type} retained tables data stop pending initial)'
            engine = 'spanErrorMachine'
        else:
            arguments = f'retained owned data {base} stop bytes tablePointer pending'
            parameters = [
                '    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)',
                '    (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray) (initial : OutputWorld)',
            ]
            post = f'({result_type} data stop bytes pending initial {base})'
            engine = 'errorMachine'
        parameters += [
            f'    (text : TextLoaded image {text_offset} {text_address} {text_size} bias data.dmem)',
            f'    (resources : {input_type} {arguments})',
        ]
        initial_state = f'⟨⟨data,{base}⟩,⟨initial,none⟩⟩'
        for suffix, conclusion in [
            ('world', f'Eventually {engine} {post} {initial_state}'),
            ('safe', f'∀ count, safePrefix {engine} {post} count {initial_state}'),
            ('witness', f'∃ final, {post} final'),
        ]:
            lines += [
                f'theorem {stem}_complete_{suffix}_loaded', *parameters,
                f'    : {conclusion} := by',
                f'  have loaded := symbol_prefix_loaded image {name} {indexes} {record} bias {length}',
                f'    data.dmem {stem}_placement text (by decide)',
                f'  have code : BytesAt data.dmem {base}.toBitVec {constant} := by',
                f"    simpa only [Int64.toBitVec_ofNat',{stem}_code] using loaded",
                f'  exact {stem}_complete_{suffix} {arguments} initial {{resources with code := code}}',
            ]
    return lines


def line_complete_certificate_lines(hints, program_count, data):
    hint = hints['line_of']
    offset, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 194:
        raise ValueError("unexpected line_of size")
    record = "⟨" + ",".join(map(str, hint['placement'])) + "⟩"
    name = str(list('line_of'.encode('ascii')))
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    changed = list(data[offset:offset+length])
    changed[0] ^= 1
    template = """theorem line_damage_target (bias : Nat) :
    Int64.ofNat (bias+@DAMAGED@)=Int64.ofNat (bias+@ADDRESS@)-896 := by
  have target : Int64.ofNat @DAMAGED@=Int64.ofNat @ADDRESS@-896 := by decide
  simpa only [Int64.ofNat_add,Int64.sub_eq_add_neg,Int64.add_assoc] using
    congrArg (fun address : Int64 => Int64.ofNat bias+address) target
theorem line_complete_world_loaded
    (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : LineWorldInputs retained owned tables payload data (Int64.ofNat (bias+@ADDRESS@)) stop pending)
    : Eventually errorMachine (LineWorldResult retained tables data stop pending initial) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 194
    data.dmem line_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerLineBytes := by
    simpa only [Int64.toBitVec_ofNat',line_code] using loaded
  exact line_complete_world retained owned tables payload data (Int64.ofNat (bias+@ADDRESS@)) stop pending initial {resources with code := code}
theorem line_complete_safe_loaded
    (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : LineWorldInputs retained owned tables payload data (Int64.ofNat (bias+@ADDRESS@)) stop pending)
    : ∀ count, safePrefix errorMachine (LineWorldResult retained tables data stop pending initial) count ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 194
    data.dmem line_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerLineBytes := by
    simpa only [Int64.toBitVec_ofNat',line_code] using loaded
  exact line_complete_safe retained owned tables payload data (Int64.ofNat (bias+@ADDRESS@)) stop pending initial {resources with code := code}
theorem line_complete_witness_loaded
    (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : LineWorldInputs retained owned tables payload data (Int64.ofNat (bias+@ADDRESS@)) stop pending)
    : ∃ final, (LineWorldResult retained tables data stop pending initial) final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 194
    data.dmem line_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerLineBytes := by
    simpa only [Int64.toBitVec_ofNat',line_code] using loaded
  exact line_complete_witness retained owned tables payload data (Int64.ofNat (bias+@ADDRESS@)) stop pending initial {resources with code := code}
"""
    values = {
        '@PLACEMENT@': record,
        '@NAME_INDEXES@': name+' '+indexes,
        '@BAD_SYMBOL@': f"{name} {hint['symtab']} 0 {hint['load']}",
        '@BAD_LOAD@': f"{name} {hint['symtab']} {hint['symbol']} {program_count}",
        '@CHANGED@': str(changed),
        '@ADDRESS@': str(address),
        '@OFFSET@': str(offset),
        '@DAMAGED@': str(hints['damaged']['placement'][1]),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker, value)
    return template.splitlines()


def slice_certificate_lines(hints, program_count, data):
    hint = hints['put_slice.isra.0']
    offset, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 837:
        raise ValueError("unexpected put_slice.isra.0 size")
    record = "⟨" + ",".join(map(str, hint['placement'])) + "⟩"
    name = str(list('put_slice.isra.0'.encode('ascii')))
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    changed = list(data[offset:offset+length])
    changed[0] ^= 1
    template = """theorem slice_placement : locateSymbol image @NAME_INDEXES@=some @PLACEMENT@ := by decide
theorem slice_code : image.slice @OFFSET@ 837=readerPutSliceBytes := by decide
theorem slice_loads (bias : Nat) (env : DataMem) : ∃ mem,
    TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias mem ∧
    BytesAt mem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
  obtain ⟨mem,text,bytes⟩ := symbol_loads image @NAME_INDEXES@ @PLACEMENT@ bias env slice_placement
  exact ⟨mem,text,by simpa only [Int64.toBitVec_ofNat',slice_code] using bytes⟩
theorem slice_damage_target (bias : Nat) :
    Int64.ofNat (bias+@DAMAGED@)=Int64.ofNat (bias+@ADDRESS@)-1104 := by
  have target : Int64.ofNat @DAMAGED@=Int64.ofNat @ADDRESS@-1104 := by decide
  simpa only [Int64.ofNat_add,Int64.sub_eq_add_neg,Int64.add_assoc] using
    congrArg (fun address : Int64 => Int64.ofNat bias+address) target
theorem slice_reject_symbol : locateSymbol image @BAD_SYMBOL@=none := by decide
theorem slice_reject_load : locateSymbol image @BAD_LOAD@=none := by decide
theorem slice_reject_byte : image.slice @OFFSET@ 837≠@CHANGED@ := by decide
theorem slice_damage_world_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceDamageInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending)
    : Eventually errorMachine (ErrorDamagedResult initial pending) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_damage_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending initial {resources with code := code}
theorem slice_damage_safe_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceDamageInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending)
    : ∀ steps, safePrefix errorMachine (ErrorDamagedResult initial pending) steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_damage_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending initial {resources with code := code}
theorem slice_damage_witness_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceDamageInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending)
    : ∃ final, ErrorDamagedResult initial pending final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_damage_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending initial {resources with code := code}
theorem slice_damage_refines_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceDamageInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending)
    (bytes : ByteArray) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    Eventually errorMachine (fun final =>
      (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
          (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
      ErrorDamagedResult initial pending final) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_damage_refines_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending bytes initial
    {resources with code := code} sizeEq
theorem slice_damage_native_spec_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceDamageInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending)
    (bytes : ByteArray) (sizeEq : bytes.size=data.regs.rsi.toNat)
    (final : WorldState ProcessWorld) (result : ErrorDamagedResult initial pending final)
    (status : final.world.status=some 4) :
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
        (initial.stdout++pending)=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    final.world.output.stdout.toList=(initial.stdout++pending).toList ∧
    final.world.output.stderr.toList=
      initial.stderr.toList++(Mochi.Disk.R2.Read.damagedMsg.toUTF8.toList++[10]) := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_damage_native_spec retained owned data (Int64.ofNat (bias+@ADDRESS@)) pending bytes initial
    {resources with code := code} sizeEq final result status
theorem slice_zero_world_loaded
    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceZeroInputs owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter)
    (sizeEq : bytes.size=data.regs.rsi.toNat)
    : Eventually errorMachine (fun final => final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧
        final.cpu.data.zmms=data.zmms) ∧ final.world=⟨initial,none⟩) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_zero_world owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter bytes output initial {resources with code := code} sizeEq
theorem slice_zero_safe_loaded
    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceZeroInputs owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter)
    (sizeEq : bytes.size=data.regs.rsi.toNat)
    : ∀ steps, safePrefix errorMachine (fun final => final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧
        final.cpu.data.zmms=data.zmms) ∧ final.world=⟨initial,none⟩) steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_zero_safe owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter bytes output initial {resources with code := code} sizeEq
theorem slice_zero_witness_loaded
    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceZeroInputs owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter)
    (sizeEq : bytes.size=data.regs.rsi.toNat)
    : ∃ final : WorldState ProcessWorld, final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧
        final.cpu.data.zmms=data.zmms) ∧ final.world=⟨initial,none⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_zero_witness owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter bytes output initial {resources with code := code} sizeEq
theorem slice_zero_refines_loaded
    (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceZeroInputs owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter)
    (sizeEq : bytes.size=data.regs.rsi.toNat)
    : runsWith (optionalCpuEngine errorCpu) stop (fun final =>
      (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final ∧
        final.data.zmms=data.zmms) 27 ⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_zero_refines_exec owned data (Int64.ofNat (bias+@ADDRESS@)) stop counter bytes output {resources with code := code} sizeEq
"""
    values = {
        '@PLACEMENT@': record,
        '@NAME_INDEXES@': name+' '+indexes,
        '@BAD_SYMBOL@': f"{name} {hint['symtab']} 0 {hint['load']}",
        '@BAD_LOAD@': f"{name} {hint['symtab']} {hint['symbol']} {program_count}",
        '@CHANGED@': str(changed),
        '@ADDRESS@': str(address),
        '@OFFSET@': str(offset),
        '@DAMAGED@': str(hints['damaged']['placement'][1]),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker, value)
    return template.splitlines()


REPORTS += ['slice_small_complete_world_loaded', 'slice_small_complete_safe_loaded', 'slice_small_complete_witness_loaded', 'slice_small_refines_world_loaded', 'slice_small_refines_safe_loaded', 'slice_small_refines_witness_loaded']

def slice_small_certificate_lines(hints):
    hint = hints['put_slice.isra.0']
    _, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 837:
        raise ValueError("unexpected put_slice size")
    template = """theorem slice_small_complete_world_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceSmallInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    : Eventually errorMachine (fun final => final.cpu.pc=stop ∧ PutSliceSmallReturn retained data (Int64.ofNat (bias+@ADDRESS@)) bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_small_complete_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial {resources with code := code}
theorem slice_small_complete_safe_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceSmallInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    : ∀ steps, safePrefix errorMachine (fun final => final.cpu.pc=stop ∧ PutSliceSmallReturn retained data (Int64.ofNat (bias+@ADDRESS@)) bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_small_complete_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial {resources with code := code}
theorem slice_small_complete_witness_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceSmallInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    : ∃ final : WorldState ProcessWorld, final.cpu.pc=stop ∧ PutSliceSmallReturn retained data (Int64.ofNat (bias+@ADDRESS@)) bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_small_complete_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial {resources with code := code}
theorem slice_small_refines_world_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceSmallInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    : Eventually errorMachine (fun final => (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run (initial.stdout++pending)=
        (Except.ok (),final.world.output.stdout++
          (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))) ∧
      final.cpu.pc=stop ∧ PutSliceSmallReturn retained data (Int64.ofNat (bias+@ADDRESS@)) bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_small_refines_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial {resources with code := code}
theorem slice_small_refines_safe_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceSmallInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    : ∀ steps, safePrefix errorMachine (fun final => (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run (initial.stdout++pending)=
        (Except.ok (),final.world.output.stdout++
          (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))) ∧
      final.cpu.pc=stop ∧ PutSliceSmallReturn retained data (Int64.ofNat (bias+@ADDRESS@)) bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_small_refines_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial {resources with code := code}
theorem slice_small_refines_witness_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (resources : PutSliceSmallInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    : ∃ final : WorldState ProcessWorld, (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run (initial.stdout++pending)=
        (Except.ok (),final.world.output.stdout++
          (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))) ∧
      final.cpu.pc=stop ∧ PutSliceSmallReturn retained data (Int64.ofNat (bias+@ADDRESS@)) bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_small_refines_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial {resources with code := code}
"""
    values = {
        '@PLACEMENT@': "⟨"+",".join(map(str,hint['placement']))+"⟩",
        '@NAME_INDEXES@': str(list(b'put_slice.isra.0'))+f" {hint['symtab']} {hint['symbol']} {hint['load']}",
        '@ADDRESS@': str(address),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker,value)
    return template.splitlines()


REPORTS += ['slice_full_world_loaded', 'slice_full_safe_loaded', 'slice_full_witness_loaded', 'slice_full_refines_loaded', 'slice_filling_world_loaded', 'slice_filling_safe_loaded', 'slice_filling_witness_loaded', 'slice_filling_refines_loaded', 'slice_bounded_world_loaded', 'slice_bounded_safe_loaded', 'slice_bounded_witness_loaded']

def slice_buffered_certificate_lines(hints):
    hint = hints['put_slice.isra.0']
    _, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 837:
        raise ValueError("unexpected put_slice size")
    template = """theorem slice_full_world_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually errorMachine (FullBufferSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial) ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_full_buffer_complete_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} full admission
theorem slice_full_safe_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix errorMachine (FullBufferSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial) steps ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_full_buffer_complete_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} full admission
theorem slice_full_witness_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final, FullBufferSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial final := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_full_buffer_complete_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} full admission
theorem slice_full_refines_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually errorMachine (fun final =>
      FullBufferSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial final ∧
      (final.world.status=none →
        (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
          (initial.stdout++pending)=
          (Except.ok (),final.world.output.stdout++
            bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))))
      ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by
  have native := slice_full_world_loaded retained owned data bias stop bytes pending counter initial text inputs full admission
  apply eventually_weaken errorMachine _ _ _ ?_ native
  intro final result
  exact ⟨result,fun live => full_buffer_slice_refines_old inputs.lengthAdmitted inputs.offsetAdmitted result live⟩
theorem slice_filling_world_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually errorMachine (FlushCopySliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop (pending++(bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size)) ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract (65536-pending.size) (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size) (counter.toNat+data.regs.rcx.toNat) initial) ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_filling_complete_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate short overflow admission
theorem slice_filling_safe_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix errorMachine (FlushCopySliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop (pending++(bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size)) ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract (65536-pending.size) (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size) (counter.toNat+data.regs.rcx.toNat) initial) steps ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_filling_complete_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate short overflow admission
theorem slice_filling_witness_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final, FlushCopySliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop (pending++(bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size)) ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract (65536-pending.size) (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size) (counter.toNat+data.regs.rcx.toNat) initial final := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_filling_complete_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate short overflow admission
theorem slice_filling_refines_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually errorMachine (fun final =>
      FlushCopySliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop (pending++(bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size)) ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract (65536-pending.size) (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size) (counter.toNat+data.regs.rcx.toNat) initial final ∧
      (final.world.status=none →
        (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
          (initial.stdout++pending)=
          (Except.ok (),final.world.output.stdout++((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract (65536-pending.size) (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size))))
      ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by
  have native := slice_filling_world_loaded retained owned data bias stop bytes pending counter initial text inputs separate short overflow admission
  apply eventually_weaken errorMachine _ _ _ ?_ native
  intro final result
  exact ⟨result,fun live => filling_slice_refines_old (counter := counter) inputs.lengthAdmitted inputs.offsetAdmitted result live⟩
theorem slice_bounded_world_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually errorMachine (BoundedSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial) ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_bounded_complete_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate admission
theorem slice_bounded_safe_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix errorMachine (BoundedSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial) steps ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_bounded_complete_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate admission
theorem slice_bounded_witness_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final, BoundedSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial final := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_bounded_complete_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate admission

"""
    values = {
        '@PLACEMENT@': "⟨"+",".join(map(str,hint['placement']))+"⟩",
        '@NAME_INDEXES@': str(list(b'put_slice.isra.0'))+f" {hint['symtab']} {hint['symbol']} {hint['load']}",
        '@ADDRESS@': str(address),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker,value)
    return template.splitlines()


REPORTS += ['slice_wide_large_world_loaded', 'slice_wide_large_safe_loaded', 'slice_wide_large_witness_loaded']

def slice_large_certificate_lines(hints):
    hint = hints['put_slice.isra.0']
    _, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 837:
        raise ValueError("unexpected put_slice size")
    template = """theorem slice_wide_large_world_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceLargeInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[707,729,793,828] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually wideErrorMachine (LargeSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial) ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_wide_large_complete_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate admission
theorem slice_wide_large_safe_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceLargeInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[707,729,793,828] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix wideErrorMachine (LargeSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial) steps ⟨⟨data,Int64.ofNat (bias+@ADDRESS@)⟩,⟨initial,none⟩⟩ := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_wide_large_complete_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate admission
theorem slice_wide_large_witness_loaded
    (retained owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceLargeInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[707,729,793,828] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final, LargeSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial final := by

  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_wide_large_complete_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial
    {inputs with code := code} separate admission

"""
    values = {
        '@PLACEMENT@': "⟨"+",".join(map(str,hint['placement']))+"⟩",
        '@NAME_INDEXES@': str(list(b'put_slice.isra.0'))+f" {hint['symtab']} {hint['symbol']} {hint['load']}",
        '@ADDRESS@': str(address),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker,value)
    return template.splitlines()


REPORTS += ['slice_advice_world_loaded', 'slice_advice_safe_loaded', 'slice_advice_witness_loaded', 'slice_tick_world_loaded', 'slice_tick_safe_loaded', 'slice_tick_witness_loaded', 'slice_dispatch_world_loaded', 'slice_dispatch_safe_loaded', 'slice_dispatch_witness_loaded']

def slice_advice_certificate_lines(hints):
    hint = hints['put_slice.isra.0']
    _, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 837:
        raise ValueError("unexpected put_slice size")
    template = """theorem slice_advice_world_loaded
    (data : MachineData) (bias : Nat) (world : OutputWorld) (count : Nat) (old : Int)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (maps : PutSliceAdviceMaps data.dmem (Int64.ofNat (bias+@ADDRESS@)) count)
    (writable : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=some old)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (PutSliceAdviceComplete data (Int64.ofNat (bias+@ADDRESS@)) count world) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))+153⟩,⟨world,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advice_complete_world data (Int64.ofNat (bias+@ADDRESS@)) world count old code maps writable admission

theorem slice_advice_safe_loaded
    (data : MachineData) (bias : Nat) (world : OutputWorld) (count : Nat) (old : Int)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (maps : PutSliceAdviceMaps data.dmem (Int64.ofNat (bias+@ADDRESS@)) count)
    (writable : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=some old)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (PutSliceAdviceComplete data (Int64.ofNat (bias+@ADDRESS@)) count world) steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))+153⟩,⟨world,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advice_complete_safe data (Int64.ofNat (bias+@ADDRESS@)) world count old code maps writable admission

theorem slice_advice_witness_loaded
    (data : MachineData) (bias : Nat) (world : OutputWorld) (count : Nat) (old : Int)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (maps : PutSliceAdviceMaps data.dmem (Int64.ofNat (bias+@ADDRESS@)) count)
    (writable : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=some old)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, PutSliceAdviceComplete data (Int64.ofNat (bias+@ADDRESS@)) count world final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advice_complete_witness data (Int64.ofNat (bias+@ADDRESS@)) world count old code maps writable admission

theorem slice_tick_world_loaded
    (data : MachineData) (bias : Nat) (world : OutputWorld) (counter : UInt64) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=
      some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (PutSliceTickComplete data (Int64.ofNat (bias+@ADDRESS@)) counter world) ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))+128⟩,⟨world,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_tick_complete_world data (Int64.ofNat (bias+@ADDRESS@)) counter world count code counterWord maps admission

theorem slice_tick_safe_loaded
    (data : MachineData) (bias : Nat) (world : OutputWorld) (counter : UInt64) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=
      some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (PutSliceTickComplete data (Int64.ofNat (bias+@ADDRESS@)) counter world) steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))+128⟩,⟨world,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_tick_complete_safe data (Int64.ofNat (bias+@ADDRESS@)) counter world count code counterWord maps admission

theorem slice_tick_witness_loaded
    (data : MachineData) (bias : Nat) (world : OutputWorld) (counter : UInt64) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=
      some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, PutSliceTickComplete data (Int64.ofNat (bias+@ADDRESS@)) counter world final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_tick_complete_witness data (Int64.ofNat (bias+@ADDRESS@)) counter world count code counterWord maps admission

theorem slice_dispatch_world_loaded (owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (counter : UInt64) (world : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned ((Int64.ofNat (bias+@ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (PutSliceDispatchComplete data (Int64.ofNat (bias+@ADDRESS@)) counter world)
      ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨world,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_dispatch_complete_world owned data (Int64.ofNat (bias+@ADDRESS@)) counter world count code codeOwned counterOwned separate slots counterWord lengthBound offsetBound small maps admission

theorem slice_dispatch_safe_loaded (owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (counter : UInt64) (world : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned ((Int64.ofNat (bias+@ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (PutSliceDispatchComplete data (Int64.ofNat (bias+@ADDRESS@)) counter world)
      steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨world,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_dispatch_complete_safe owned data (Int64.ofNat (bias+@ADDRESS@)) counter world count code codeOwned counterOwned separate slots counterWord lengthBound offsetBound small maps admission

theorem slice_dispatch_witness_loaded (owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (counter : UInt64) (world : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned ((Int64.ofNat (bias+@ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Syscall.Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@ADDRESS@))+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, PutSliceDispatchComplete data (Int64.ofNat (bias+@ADDRESS@)) counter world final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_dispatch_complete_witness owned data (Int64.ofNat (bias+@ADDRESS@)) counter world count code codeOwned counterOwned separate slots counterWord lengthBound offsetBound small maps admission

"""
    values = {
        '@PLACEMENT@': "⟨"+",".join(map(str,hint['placement']))+"⟩",
        '@NAME_INDEXES@': str(list(b'put_slice.isra.0'))+f" {hint['symtab']} {hint['symbol']} {hint['load']}",
        '@ADDRESS@': str(address),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker,value)
    return template.splitlines()


REPORTS += ['slice_advised_positive_complete_world_loaded', 'slice_advised_positive_complete_safe_loaded', 'slice_advised_positive_complete_witness_loaded', 'slice_advised_positive_canonical_world_loaded', 'slice_advised_positive_canonical_safe_loaded', 'slice_advised_positive_canonical_witness_loaded']

def slice_maintained_positive_certificate_lines(hints):
    hint = hints['put_slice.isra.0']
    _, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 837:
        raise ValueError("unexpected put_slice size")
    template = """theorem slice_advised_positive_complete_world_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,707,729,751,793,828] →
      ∃ input : Syscall.Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (AdvisedBoundedSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial)
      ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advised_positive_complete_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial count
    (inputs.elim (fun resources => Or.inl {resources with code := code})
      (fun resources => Or.inr {resources with code := code})) separate maps admission

theorem slice_advised_positive_complete_safe_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,707,729,751,793,828] →
      ∃ input : Syscall.Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (AdvisedBoundedSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial)
      steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advised_positive_complete_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial count
    (inputs.elim (fun resources => Or.inl {resources with code := code})
      (fun resources => Or.inr {resources with code := code})) separate maps admission

theorem slice_advised_positive_complete_witness_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,707,729,751,793,828] →
      ∃ input : Syscall.Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, AdvisedBoundedSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advised_positive_complete_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial count
    (inputs.elim (fun resources => Or.inl {resources with code := code})
      (fun resources => Or.inr {resources with code := code})) separate maps admission

theorem slice_advised_positive_canonical_world_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ 0 data.dmem)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat @ADDRESS@) bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat @ADDRESS@)+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat @ADDRESS@) count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    Eventually adviceMachine (AdvisedBoundedSliceResult retained data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial)
      ⟨⟨data,(Int64.ofNat @ADDRESS@)⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ 0 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (0+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advised_positive_canonical_world retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial count
    (inputs.elim (fun resources => Or.inl {resources with code := code})
      (fun resources => Or.inr {resources with code := code})) separate maps config mode (by decide) target

theorem slice_advised_positive_canonical_safe_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ 0 data.dmem)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat @ADDRESS@) bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat @ADDRESS@)+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat @ADDRESS@) count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∀ steps, safePrefix adviceMachine (AdvisedBoundedSliceResult retained data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial)
      steps ⟨⟨data,(Int64.ofNat @ADDRESS@)⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ 0 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (0+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advised_positive_canonical_safe retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial count
    (inputs.elim (fun resources => Or.inl {resources with code := code})
      (fun resources => Or.inr {resources with code := code})) separate maps config mode (by decide) target

theorem slice_advised_positive_canonical_witness_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ 0 data.dmem)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat @ADDRESS@) bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat @ADDRESS@)+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) (Int64.ofNat @ADDRESS@) count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∃ final, AdvisedBoundedSliceResult retained data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ 0 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (0+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_advised_positive_canonical_witness retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial count
    (inputs.elim (fun resources => Or.inl {resources with code := code})
      (fun resources => Or.inr {resources with code := code})) separate maps config mode (by decide) target

"""
    values = {
        '@PLACEMENT@': "⟨"+",".join(map(str,hint['placement']))+"⟩",
        '@NAME_INDEXES@': str(list(b'put_slice.isra.0'))+f" {hint['symtab']} {hint['symbol']} {hint['load']}",
        '@ADDRESS@': str(address),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker,value)
    return template.splitlines()


REPORTS += ['slice_chunks_original_complete_world_loaded', 'slice_chunks_original_complete_safe_loaded', 'slice_chunks_original_complete_witness_loaded', 'slice_chunks_original_canonical_world_loaded', 'slice_chunks_original_canonical_safe_loaded', 'slice_chunks_original_canonical_witness_loaded']

def slice_chunks_original_certificate_lines(hints):
    hint = hints['put_slice.isra.0']
    _, address, length, _, text_offset, text_address, text_size, *_ = hint['placement']
    if length != 837:
        raise ValueError("unexpected put_slice size")
    template = """theorem slice_chunks_original_complete_world_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceChunkOriginalInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119776).toBitVec 8 0)
        ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8 value) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Syscall.Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (ChunkOriginalSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending initial)
      ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_chunks_original_complete_world retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial count
    {inputs with code := code} separate maps admission

theorem slice_chunks_original_complete_safe_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceChunkOriginalInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119776).toBitVec 8 0)
        ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8 value) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Syscall.Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (ChunkOriginalSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending initial)
      steps ⟨⟨data,(Int64.ofNat (bias+@ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_chunks_original_complete_safe retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial count
    {inputs with code := code} separate maps admission

theorem slice_chunks_original_complete_witness_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ bias data.dmem)
    (inputs : PutSliceChunkOriginalInputs retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat (bias+@ADDRESS@)) bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat (bias+@ADDRESS@))+2119776).toBitVec 8 0)
        ((Int64.ofNat (bias+@ADDRESS@))+2119552).toBitVec 8 value) (Int64.ofNat (bias+@ADDRESS@)) count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Syscall.Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, ChunkOriginalSliceResult retained data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending initial final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ bias 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_chunks_original_complete_witness retained owned data (Int64.ofNat (bias+@ADDRESS@)) stop bytes pending counter initial count
    {inputs with code := code} separate maps admission

theorem slice_chunks_original_canonical_world_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ 0 data.dmem)
    (inputs : PutSliceChunkOriginalInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat @ADDRESS@) bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat @ADDRESS@)+2119776).toBitVec 8 0)
        ((Int64.ofNat @ADDRESS@)+2119552).toBitVec 8 value) (Int64.ofNat @ADDRESS@) count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    Eventually adviceMachine (ChunkOriginalSliceResult retained data (Int64.ofNat @ADDRESS@) stop bytes pending initial)
      ⟨⟨data,(Int64.ofNat @ADDRESS@)⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ 0 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (0+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_chunks_original_canonical_world retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial count
    {inputs with code := code} separate maps config mode (by decide) target

theorem slice_chunks_original_canonical_safe_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ 0 data.dmem)
    (inputs : PutSliceChunkOriginalInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat @ADDRESS@) bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat @ADDRESS@)+2119776).toBitVec 8 0)
        ((Int64.ofNat @ADDRESS@)+2119552).toBitVec 8 value) (Int64.ofNat @ADDRESS@) count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∀ steps, safePrefix adviceMachine (ChunkOriginalSliceResult retained data (Int64.ofNat @ADDRESS@) stop bytes pending initial)
      steps ⟨⟨data,(Int64.ofNat @ADDRESS@)⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ 0 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (0+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_chunks_original_canonical_safe retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial count
    {inputs with code := code} separate maps config mode (by decide) target

theorem slice_chunks_original_canonical_witness_loaded (retained owned : BitVec 64 → Prop) (data : MachineData)
    (stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_OFFSET@ @TEXT_ADDRESS@ @TEXT_SIZE@ 0 data.dmem)
    (inputs : PutSliceChunkOriginalInputs retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data (Int64.ofNat @ADDRESS@) bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem ((Int64.ofNat @ADDRESS@)+2119776).toBitVec 8 0)
        ((Int64.ofNat @ADDRESS@)+2119552).toBitVec 8 value) (Int64.ofNat @ADDRESS@) count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∃ final, ChunkOriginalSliceResult retained data (Int64.ofNat @ADDRESS@) stop bytes pending initial final := by
  have loaded := symbol_prefix_loaded image @NAME_INDEXES@ @PLACEMENT@ 0 837
    data.dmem slice_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (0+@ADDRESS@)).toBitVec readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using loaded
  exact put_slice_chunks_original_canonical_witness retained owned data (Int64.ofNat @ADDRESS@) stop bytes pending counter initial count
    {inputs with code := code} separate maps config mode (by decide) target

"""
    values = {
        '@PLACEMENT@': "⟨"+",".join(map(str,hint['placement']))+"⟩",
        '@NAME_INDEXES@': str(list(b'put_slice.isra.0'))+f" {hint['symtab']} {hint['symbol']} {hint['load']}",
        '@ADDRESS@': str(address),
        '@TEXT_OFFSET@': str(text_offset),
        '@TEXT_ADDRESS@': str(text_address),
        '@TEXT_SIZE@': str(text_size),
    }
    for marker, value in values.items():
        template = template.replace(marker,value)
    return template.splitlines()



REPORTS += ['text_placement', 'text_code', 'text_loads', 'text_instruction_table_loaded', 'text_bit_effect_loaded', 'text_packed_raw_loaded', 'text_latin_ascii_loaded', 'text_latin_extended_loaded', 'text_latin_byte_loaded', 'text_latin_byte_complete_loaded', 'text_latin_byte_safe_loaded', 'text_latin_byte_witness_loaded', 'text_helper_symbols']
REPORTS += ['text_latin_flush_complete_loaded', 'text_latin_flush_safe_loaded', 'text_latin_flush_witness_loaded']
REPORTS += ['text_latin_complete_loaded_world', 'text_latin_complete_loaded_safe', 'text_latin_complete_loaded_witness']
REPORTS += ['text_latin_prefix_loaded_world', 'text_latin_prefix_loaded_safe', 'text_latin_prefix_loaded_witness', 'text_latin_span_loaded_world', 'text_latin_span_loaded_safe', 'text_latin_span_loaded_witness']
REPORTS += ['text_packed_latin_loaded_world', 'text_packed_latin_loaded_safe', 'text_packed_latin_loaded_witness', 'text_escaped_loaded_codes', 'text_escaped_encoding_loaded_world', 'text_escaped_encoding_loaded_safe', 'text_escaped_encoding_loaded_witness', 'text_escaped_latin_loaded_world', 'text_escaped_latin_loaded_safe', 'text_escaped_latin_loaded_witness']
REPORTS += ['text_packed_raw_positive_loaded_world', 'text_packed_raw_positive_loaded_safe', 'text_packed_raw_positive_loaded_witness', 'text_packed_raw_chunks_loaded_world', 'text_packed_raw_chunks_loaded_safe', 'text_packed_raw_chunks_loaded_witness', 'text_packed_raw_zero_loaded_world', 'text_packed_raw_zero_loaded_safe', 'text_packed_raw_zero_loaded_witness', 'text_escaped_raw_prefix_loaded_world', 'text_escaped_raw_prefix_loaded_safe', 'text_escaped_raw_prefix_loaded_witness', 'text_escaped_raw_zero_loaded_world', 'text_escaped_raw_zero_loaded_safe', 'text_escaped_raw_zero_loaded_witness', 'text_escaped_raw_positive_loaded_world', 'text_escaped_raw_positive_loaded_safe', 'text_escaped_raw_positive_loaded_witness', 'text_escaped_raw_chunks_loaded_world', 'text_escaped_raw_chunks_loaded_safe', 'text_escaped_raw_chunks_loaded_witness']
REPORTS += ['text_escaped_decode_loaded_world', 'text_escaped_decode_loaded_safe', 'text_escaped_decode_loaded_witness', 'text_packed_latin_rejected_loaded_world', 'text_packed_latin_rejected_loaded_safe', 'text_packed_latin_rejected_loaded_witness', 'text_escaped_latin_rejected_loaded_world', 'text_escaped_latin_rejected_loaded_safe', 'text_escaped_latin_rejected_loaded_witness', 'text_slice_loaded_code', 'text_packed_raw_rejected_loaded_world', 'text_packed_raw_rejected_loaded_safe', 'text_packed_raw_rejected_loaded_witness', 'text_escaped_raw_rejected_loaded_world', 'text_escaped_raw_rejected_loaded_safe', 'text_escaped_raw_rejected_loaded_witness']


def text_certificate_lines(hints):
    hint = hints['put_text']
    placement = hint['placement']
    offset, address, length, _, text_offset, text_address, text_size, *_ = placement
    if length != 447:
        raise ValueError('unexpected put_text size')
    helper_claims = []
    for symbol, relative in [('span_of.part.0', -1968), ('put_slice.isra.0', -1568), ('damaged', -2672)]:
        helper = hints[symbol]
        record = '⟨' + ','.join(map(str, helper['placement'])) + '⟩'
        indexes = f"{helper['symtab']} {helper['symbol']} {helper['load']}"
        helper_claims.append(f"    locateSymbol image {list(symbol.encode('ascii'))} {indexes}=some {record}")
        helper_claims.append(f"    Int64.ofNat {helper['placement'][1]}=Int64.ofNat {address}+Int64.ofInt ({relative})")
    helpers = 'theorem text_helper_symbols :\n' + ' ∧\n'.join(helper_claims) + ' := by decide\n'
    replacements = {
        '@TEXT_INDEXES@': str(list(b'put_text')) + f" {hint['symtab']} {hint['symbol']} {hint['load']}",
        '@TEXT_PLACEMENT@': '⟨' + ','.join(map(str, placement)) + '⟩',
        '@TEXT_SEGMENT@': f'{text_offset} {text_address} {text_size}',
        '@TEXT_ADDRESS@': str(address),
        '@TEXT_OFFSET@': str(offset),
        '@HELPERS@': helpers,
    }
    for prefix, symbol in [('TEXT_SPAN','span_of.part.0'), ('TEXT_WORD','rd_u64.part.0.isra.0')]:
        helper = hints[symbol]
        replacements[f'@{prefix}_INDEXES@'] = str(list(symbol.encode('ascii'))) + f" {helper['symtab']} {helper['symbol']} {helper['load']}"
        replacements[f'@{prefix}_PLACEMENT@'] = '⟨' + ','.join(map(str,helper['placement'])) + '⟩'
        replacements[f'@{prefix}_ADDRESS@'] = str(helper['placement'][1])
    source = r"""theorem text_placement : locateSymbol image @TEXT_INDEXES@=some @TEXT_PLACEMENT@ := by decide
theorem text_code : image.slice @TEXT_OFFSET@ 447=readerPutTextBytes := by decide
theorem text_loads (bias : Nat) (env : DataMem) : ∃ mem,
    TextLoaded image @TEXT_SEGMENT@ bias mem ∧
    BytesAt mem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
  obtain ⟨mem,text,bytes⟩ := symbol_loads image @TEXT_INDEXES@ @TEXT_PLACEMENT@ bias env text_placement
  exact ⟨mem,text,by simpa only [Int64.toBitVec_ofNat',text_code] using bytes⟩

/-- ELF-loaded bytes select all109 checked native instruction and syscall dispatches. -/
theorem text_instruction_table_loaded (data : MachineData) (bias : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem) :
    TextInstructionTable data (Int64.ofNat (bias+@TEXT_ADDRESS@)) := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@ @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_instruction_table data _ code

/-- The loaded register BT retains RAM, vectors, registers and ZF and copies the selected bit into CF. -/
theorem text_bit_effect_loaded (data : MachineData) (bias : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem) :
    (optionalCpuEngine textCpu ⟨data,Int64.ofNat (bias+@TEXT_ADDRESS@)+6⟩).All
      (fun final => final.pc=Int64.ofNat (bias+@TEXT_ADDRESS@)+6+5 ∧
        final.data.dmem=data.dmem ∧ final.data.zmms=data.zmms ∧ final.data.regs=data.regs ∧
        final.data.status.cf=data.regs.rdi.toBitVec.getLsbD 62 ∧ final.data.status.zf=data.status.zf) := by
  rw [(text_instruction_table_loaded data bias text).bit_6]
  exact text_bit_test_effect data _

@HELPERS@


theorem text_packed_raw_loaded (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (tables : Mochi.Disk.R2.Read.T) (size payload : UInt64) (oldOffset oldLength : Int) (fuel : Nat) (post : MachineState → Prop)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some oldLength)
    (outside : ∀ offset : Nat, offset∈[0,1,2,6,11,17,27,30,34,37,44,48,53,56,414,421,428,432,435,436,437] →
      (Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat offset≠stop)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (resume : ∀ current : MachineData, current.dmem=(textPackedData (textPrologueData data)).dmem →
      current.zmms=data.zmms → current.regs={data.regs with
        rdi := payload
        rsi := size
        rdx := (textPackedWordsData data).regs.rdx
        rcx := (textPackedWordsData data).regs.r9
        r9 := (textPackedWordsData data).regs.r9} →
      Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.putSlice tables.obj current.regs.rdx.toNat current.regs.rcx.toNat →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+21) ⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_packed_raw_refines_old owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop tables size payload
    oldOffset oldLength fuel post code codeOwned sizeWord pointerWord sizeOwned pointerOwned
    savesSeparate slots localsSeparate offsetWritable lengthWritable outside packed raw resume

theorem text_latin_ascii_loaded (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset∈[239,243,245,247,254] → (Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat offset≠stop)
    (shortBuffer : length.toNat<65536)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (byteSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
    (byteSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec)
    (ascii : byte<0x80)
    (resume : ∀ current : MachineData, current.dmem=textLatinAsciiMemory data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)) length byte →
      current.zmms=data.zmms → current.regs={data.regs with rax := byte.toUInt64} →
      BytesAt current.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec (textLatinStep pending byte).toList →
      Mem.loadInt current.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some ((pending.size+1 : Nat) : Int) →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,(Int64.ofNat (bias+@TEXT_ADDRESS@))+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+5) ⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))+239⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_latin_ascii_refines_old_step owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop length pending byte
    oldByte oldCount fuel post code codeOwned countSeparate outside shortBuffer indexRegister countRegister
    bufferRegister readable byteSlot countSlot size pendingAt byteSeparate ascii resume

theorem text_latin_extended_loaded (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (oldFirst oldSecond oldCount : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset∈[280,283,286,290,294,298,305,308,311,315] →
      (Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat offset≠stop)
    (room : length.toNat≤65534)
    (character : data.regs.rax=byte.toUInt64)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
    (extended : ¬byte<0x80)
    (resume : ∀ current : MachineData,
      current.dmem=textLatinExtendedMemory data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)) length byte → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((byte.toBitVec.setWidth 32 &&& 63#32) ||| BitVec.ofInt 32 (-128)).setWidth 64)
        rdx := length+2} →
      BytesAt current.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec (textLatinStep pending byte).toList →
      Mem.loadInt current.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some ((pending.size+2 : Nat) : Int) →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,(Int64.ofNat (bias+@TEXT_ADDRESS@))+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+10) ⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))+280⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_latin_extended_refines_old_step owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop length pending byte
    oldFirst oldSecond oldCount fuel post code codeOwned sourceOwned firstSeparate secondSeparate countSeparate
    outside room character indexRegister countRegister bufferRegister readable firstSlot secondSlot countSlot
    size pendingAt extended resume

theorem text_latin_byte_loaded (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (oldFirst oldSecond oldCount : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset∈[239,243,245,247,254,280,283,286,290,294,298,305,308,311,315] →
      (Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat offset≠stop)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
    (resume : ∀ current : MachineData, TextLatinByteResult owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) length pending byte current →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,(Int64.ofNat (bias+@TEXT_ADDRESS@))+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+13) ⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))+239⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_latin_byte_exec owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop length pending byte oldFirst oldSecond
    oldCount fuel post code codeOwned sourceOwned firstSeparate secondSeparate countSeparate outside room
    indexRegister countRegister bufferRegister readable firstSlot secondSlot countSlot size pendingAt resume

theorem text_latin_byte_complete_loaded (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond oldCount : Int)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
 :
    Eventually textMachine
      (fun final => final.cpu.pc=(Int64.ofNat (bias+@TEXT_ADDRESS@))+258 ∧
        TextLatinByteResult owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) length pending byte final.cpu.data ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))+239⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_latin_byte_world owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) length pending byte initial
    oldFirst oldSecond oldCount code codeOwned sourceOwned firstSeparate secondSeparate countSeparate room
    indexRegister countRegister bufferRegister readable firstSlot secondSlot countSlot size pendingAt

theorem text_latin_byte_safe_loaded (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond oldCount : Int)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
 :
    ∀ steps, safePrefix textMachine
      (fun final => final.cpu.pc=(Int64.ofNat (bias+@TEXT_ADDRESS@))+258 ∧
        TextLatinByteResult owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) length pending byte final.cpu.data ∧ final.world=⟨initial,none⟩)
      steps ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))+239⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_latin_byte_safe owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) length pending byte initial
    oldFirst oldSecond oldCount code codeOwned sourceOwned firstSeparate secondSeparate countSeparate room
    indexRegister countRegister bufferRegister readable firstSlot secondSlot countSlot size pendingAt

theorem text_latin_byte_witness_loaded (owned : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond oldCount : Int)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
 :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=(Int64.ofNat (bias+@TEXT_ADDRESS@))+258 ∧
      TextLatinByteResult owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) length pending byte final.cpu.data ∧ final.world=⟨initial,none⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_latin_byte_witness owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) length pending byte initial
    oldFirst oldSecond oldCount code codeOwned sourceOwned firstSeparate secondSeparate countSeparate room
    indexRegister countRegister bufferRegister readable firstSlot secondSlot countSlot size pendingAt

theorem text_latin_flush_complete_loaded (caller : MachineData) (bias : Nat)
    (initial : OutputWorld) (payload : ByteArray)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (payloadRead : BytesAt caller.dmem
      (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec payload.toList)
    (bound : payload.size≤65536)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input)
    (positive : 0<payload.size) (count : caller.regs.rdx.toNat=payload.size)
    (descriptor : caller.regs.rdi=1) :
    Eventually textMachine (TextLatinFlushResult caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) initial payload)
      ⟨⟨caller,Int64.ofNat (bias+@TEXT_ADDRESS@)+320⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    caller.dmem text_placement text (by decide)
  have code : BytesAt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  exact text_latin_flush_complete_world caller initial payload (Int64.ofNat (bias+@TEXT_ADDRESS@))
    ⟨code,payloadRead,bound,admission⟩ positive count descriptor

theorem text_latin_flush_safe_loaded (caller : MachineData) (bias : Nat)
    (initial : OutputWorld) (payload : ByteArray)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (payloadRead : BytesAt caller.dmem
      (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec payload.toList)
    (bound : payload.size≤65536)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input)
    (positive : 0<payload.size) (count : caller.regs.rdx.toNat=payload.size)
    (descriptor : caller.regs.rdi=1) :
    ∀ steps, safePrefix textMachine (TextLatinFlushResult caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) initial payload)
      steps ⟨⟨caller,Int64.ofNat (bias+@TEXT_ADDRESS@)+320⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_flush_complete_loaded caller bias initial payload text payloadRead bound admission positive count descriptor)

theorem text_latin_flush_witness_loaded (caller : MachineData) (bias : Nat)
    (initial : OutputWorld) (payload : ByteArray)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (payloadRead : BytesAt caller.dmem
      (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec payload.toList)
    (bound : payload.size≤65536)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input)
    (positive : 0<payload.size) (count : caller.regs.rdx.toNat=payload.size)
    (descriptor : caller.regs.rdi=1) :
    ∃ final : WorldState ProcessWorld,
      TextLatinFlushResult caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) initial payload final :=
  text_eventually_witness _ _ (text_latin_flush_complete_loaded caller bias initial payload text payloadRead bound admission positive count descriptor)


theorem text_latin_complete_loaded_world (owned : BitVec 64 → Prop) (caller : MachineData) (bias : Nat) (stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (savedRbx savedRbp : UInt64)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length →
      owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (source : BytesAt caller.dmem origin.toBitVec bytes.toList)
    (sourceOwned : ∀ index, index<bytes.size → owned (origin.toBitVec+BitVec.ofNat 64 index))
    (sourceBound : bytes.size<2^64)
    (bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
      address≠(Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec+BitVec.ofNat 64 index)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(Int64.ofNat (bias+@TEXT_ADDRESS@)+2118208).toBitVec+BitVec.ofNat 64 index)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@))) (bound : pending.size≤65536)
    (stackOwned : ∀ offset : Nat, offset∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] →
      Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset≠stop) :
    Eventually textMachine
      (TextLatinCompleteResult owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop origin bytes initial pending savedRbx savedRbp)
      ⟨⟨caller,Int64.ofNat (bias+@TEXT_ADDRESS@)+216⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    caller.dmem text_placement text (by decide)
  have code : BytesAt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have resources : TextLatinStreamResources owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) origin bytes :=
    ⟨code,codeOwned,source,sourceOwned,sourceBound,bufferSeparate,countSeparate,admission⟩
  exact text_latin_complete_world owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop origin bytes initial pending
    savedRbx savedRbp resources positive sourceRegister endingRegister bufferRegister descriptor pendingAt
    countWord slots bound stackOwned rbxWord rbpWord returnWord outside

theorem text_latin_complete_loaded_safe (owned : BitVec 64 → Prop) (caller : MachineData) (bias : Nat) (stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (savedRbx savedRbp : UInt64)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length →
      owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (source : BytesAt caller.dmem origin.toBitVec bytes.toList)
    (sourceOwned : ∀ index, index<bytes.size → owned (origin.toBitVec+BitVec.ofNat 64 index))
    (sourceBound : bytes.size<2^64)
    (bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
      address≠(Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec+BitVec.ofNat 64 index)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(Int64.ofNat (bias+@TEXT_ADDRESS@)+2118208).toBitVec+BitVec.ofNat 64 index)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@))) (bound : pending.size≤65536)
    (stackOwned : ∀ offset : Nat, offset∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] →
      Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset≠stop) :
    ∀ steps, safePrefix textMachine
      (TextLatinCompleteResult owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop origin bytes initial pending savedRbx savedRbp)
      steps ⟨⟨caller,Int64.ofNat (bias+@TEXT_ADDRESS@)+216⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_complete_loaded_world owned caller bias stop origin bytes initial pending savedRbx savedRbp
    text codeOwned source sourceOwned sourceBound bufferSeparate countSeparate admission positive sourceRegister
    endingRegister bufferRegister descriptor pendingAt countWord slots bound stackOwned rbxWord rbpWord returnWord outside)

theorem text_latin_complete_loaded_witness (owned : BitVec 64 → Prop) (caller : MachineData) (bias : Nat) (stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (savedRbx savedRbp : UInt64)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length →
      owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (source : BytesAt caller.dmem origin.toBitVec bytes.toList)
    (sourceOwned : ∀ index, index<bytes.size → owned (origin.toBitVec+BitVec.ofNat 64 index))
    (sourceBound : bytes.size<2^64)
    (bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
      address≠(Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec+BitVec.ofNat 64 index)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(Int64.ofNat (bias+@TEXT_ADDRESS@)+2118208).toBitVec+BitVec.ofNat 64 index)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@))) (bound : pending.size≤65536)
    (stackOwned : ∀ offset : Nat, offset∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] →
      Int64.ofNat (bias+@TEXT_ADDRESS@)+Int64.ofNat offset≠stop) :
    ∃ final : WorldState ProcessWorld,
      TextLatinCompleteResult owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop origin bytes initial pending savedRbx savedRbp final :=
  text_eventually_witness _ _ (text_latin_complete_loaded_world owned caller bias stop origin bytes initial pending savedRbx savedRbp
    text codeOwned source sourceOwned sourceBound bufferSeparate countSeparate admission positive sourceRegister
    endingRegister bufferRegister descriptor pendingAt countWord slots bound stackOwned rbxWord rbpWord returnWord outside)


theorem text_latin_prefix_loaded_world (data : MachineData) (bias : Nat)
    (size offset pointer counter : UInt64) (count : Nat) (world : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-data.regs.r9.toNat)
    (maps : TextAdviceMaps
      (Mem.storeInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@TEXT_ADDRESS@))+160⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually textMachine (TextLatinPrefixResult data (Int64.ofNat (bias+@TEXT_ADDRESS@)) offset pointer counter world)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))+62⟩,⟨world,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have inputs : TextLatinPrefixInputs data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size offset pointer counter count :=
    ⟨code,sizeWord,offsetWord,pointerWord,counterWord,lengthBound,offsetBound,maps,admission⟩
  exact text_latin_prefix_world data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size offset pointer counter count world inputs

theorem text_latin_prefix_loaded_safe (data : MachineData) (bias : Nat)
    (size offset pointer counter : UInt64) (count : Nat) (world : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-data.regs.r9.toNat)
    (maps : TextAdviceMaps
      (Mem.storeInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@TEXT_ADDRESS@))+160⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (TextLatinPrefixResult data (Int64.ofNat (bias+@TEXT_ADDRESS@)) offset pointer counter world)
      steps ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))+62⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_prefix_loaded_world data bias size offset pointer counter count world
    text sizeWord offsetWord pointerWord counterWord lengthBound offsetBound maps admission)

theorem text_latin_prefix_loaded_witness (data : MachineData) (bias : Nat)
    (size offset pointer counter : UInt64) (count : Nat) (world : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (counterWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-data.regs.r9.toNat)
    (maps : TextAdviceMaps
      (Mem.storeInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@TEXT_ADDRESS@))+160⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld, TextLatinPrefixResult data (Int64.ofNat (bias+@TEXT_ADDRESS@)) offset pointer counter world final :=
  text_eventually_witness _ _ (text_latin_prefix_loaded_world data bias size offset pointer counter count world
    text sizeWord offsetWord pointerWord counterWord lengthBound offsetBound maps admission)

theorem text_latin_span_loaded_world (owned : BitVec 64 → Prop) (caller : MachineData) (bias : Nat) (stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (sizeWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (pointerWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (counterWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : caller.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-caller.regs.r9.toNat)
    (maps : TextAdviceMaps
      (Mem.storeInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (caller.regs.r9+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (adviceAdmission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@TEXT_ADDRESS@))+160⟩ ∧ input.pending=output ∧ Admitted input)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (source : BytesAt caller.dmem (pointer+offset).toBitVec bytes.toList)
    (sourceOwned : ∀ index, index<bytes.size → owned ((pointer+offset).toBitVec+BitVec.ofNat 64 index))
    (sourceBound : bytes.size<2^64)
    (bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+BitVec.ofNat 64 index)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (writeAdmission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input)
    (sourceSize : bytes.size=caller.regs.r9.toNat)
    (nonwrapping : (pointer+offset).toNat+bytes.size<18446744073709551616)
    (separate : ∀ address, owned address → ∀ slot, slot<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec+BitVec.ofNat 64 slot)
    (pendingAt : BytesAt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)))
    (bound : pending.size≤65536)
    (stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ position : Nat, position∈[267,271,272,273] → (Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat position≠stop) :
    Eventually textMachine (TextLatinCompleteResult owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+offset) bytes initial pending savedRbx savedRbp)
      ⟨⟨caller,(Int64.ofNat (bias+@TEXT_ADDRESS@))+62⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    caller.dmem text_placement text (by decide)
  have code : BytesAt caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have prefixInputs : TextLatinPrefixInputs caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) size offset pointer counter count :=
    ⟨code,sizeWord,offsetWord,pointerWord,counterWord,lengthBound,offsetBound,maps,adviceAdmission⟩
  have resources : TextLatinStreamResources owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) (pointer+offset) bytes :=
    ⟨code,codeOwned,source,sourceOwned,sourceBound,bufferSeparate,countSeparate,writeAdmission⟩
  have inputs : TextLatinSpanInputs owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size offset pointer counter count bytes pending savedRbx savedRbp :=
    ⟨prefixInputs,resources,sourceSize,nonwrapping,separate,pendingAt,countWord,slots,bound,stackOwned,rbxWord,rbpWord,returnWord,outside⟩
  exact text_latin_from_span_world owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size offset pointer counter count bytes pending
    savedRbx savedRbp initial inputs

theorem text_latin_span_loaded_safe (owned : BitVec 64 → Prop) (caller : MachineData) (bias : Nat) (stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (sizeWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (pointerWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (counterWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : caller.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-caller.regs.r9.toNat)
    (maps : TextAdviceMaps
      (Mem.storeInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (caller.regs.r9+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (adviceAdmission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@TEXT_ADDRESS@))+160⟩ ∧ input.pending=output ∧ Admitted input)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (source : BytesAt caller.dmem (pointer+offset).toBitVec bytes.toList)
    (sourceOwned : ∀ index, index<bytes.size → owned ((pointer+offset).toBitVec+BitVec.ofNat 64 index))
    (sourceBound : bytes.size<2^64)
    (bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+BitVec.ofNat 64 index)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (writeAdmission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input)
    (sourceSize : bytes.size=caller.regs.r9.toNat)
    (nonwrapping : (pointer+offset).toNat+bytes.size<18446744073709551616)
    (separate : ∀ address, owned address → ∀ slot, slot<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec+BitVec.ofNat 64 slot)
    (pendingAt : BytesAt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)))
    (bound : pending.size≤65536)
    (stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ position : Nat, position∈[267,271,272,273] → (Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat position≠stop) :
    ∀ steps, safePrefix textMachine (TextLatinCompleteResult owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+offset) bytes initial pending savedRbx savedRbp)
      steps ⟨⟨caller,(Int64.ofNat (bias+@TEXT_ADDRESS@))+62⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_span_loaded_world owned caller bias stop size offset pointer counter count bytes pending
    savedRbx savedRbp initial text sizeWord offsetWord pointerWord counterWord lengthBound offsetBound maps adviceAdmission codeOwned source sourceOwned sourceBound bufferSeparate countSeparate writeAdmission sourceSize nonwrapping separate pendingAt countWord slots bound stackOwned rbxWord rbpWord returnWord outside)

theorem text_latin_span_loaded_witness (owned : BitVec 64 → Prop) (caller : MachineData) (bias : Nat) (stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias caller.dmem)
    (sizeWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (pointerWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (counterWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : caller.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-caller.regs.r9.toNat)
    (maps : TextAdviceMaps
      (Mem.storeInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (caller.regs.r9+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (adviceAdmission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,(Int64.ofNat (bias+@TEXT_ADDRESS@))+160⟩ ∧ input.pending=output ∧ Admitted input)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (source : BytesAt caller.dmem (pointer+offset).toBitVec bytes.toList)
    (sourceOwned : ∀ index, index<bytes.size → owned ((pointer+offset).toBitVec+BitVec.ofNat 64 index))
    (sourceBound : bytes.size<2^64)
    (bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec+BitVec.ofNat 64 index)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec+BitVec.ofNat 64 index)
    (writeAdmission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input)
    (sourceSize : bytes.size=caller.regs.r9.toNat)
    (nonwrapping : (pointer+offset).toNat+bytes.size<18446744073709551616)
    (separate : ∀ address, owned address → ∀ slot, slot<8 →
      address≠((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec+BitVec.ofNat 64 slot)
    (pendingAt : BytesAt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)))
    (bound : pending.size≤65536)
    (stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ position : Nat, position∈[267,271,272,273] → (Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofNat position≠stop) :
    ∃ final : WorldState ProcessWorld, (TextLatinCompleteResult owned caller (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+offset) bytes initial pending savedRbx savedRbp) final :=
  text_eventually_witness _ _ (text_latin_span_loaded_world owned caller bias stop size offset pointer counter count bytes pending
    savedRbx savedRbp initial text sizeWord offsetWord pointerWord counterWord lengthBound offsetBound maps adviceAdmission codeOwned source sourceOwned sourceBound bufferSeparate countSeparate writeAdmission sourceSize nonwrapping separate pendingAt countWord slots bound stackOwned rbxWord rbpWord returnWord outside)


theorem text_packed_latin_loaded_world (retained : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ position : Nat, position∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (latin : data.regs.rdi.toBitVec.msb=true)
    (inputs : TextPackedLatinResources retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size offset pointer counter count bytes pending)
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset.toNat (offset.toNat+bytes.size)=bytes) :
    Eventually textMachine (fun final => TextPackedLatinResult retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes))
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have entry : TextPackedLatinEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,localsSeparate,offsetWritable,lengthWritable,packed,latin⟩
  exact text_packed_latin_refines_world retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size offset pointer counter count bytes pending
    initial tables entry inputs objectSize objectBytes

theorem text_packed_latin_loaded_safe (retained : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ position : Nat, position∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (latin : data.regs.rdi.toBitVec.msb=true)
    (inputs : TextPackedLatinResources retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size offset pointer counter count bytes pending)
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset.toNat (offset.toNat+bytes.size)=bytes) :
    ∀ steps, safePrefix textMachine (fun final => TextPackedLatinResult retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes)) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_latin_loaded_world retained data bias stop size offset pointer counter count bytes pending initial tables text codeOwned
    savesSeparate slots localsSeparate offsetWritable lengthWritable packed latin inputs objectSize objectBytes)

theorem text_packed_latin_loaded_witness (retained : BitVec 64 → Prop) (data : MachineData) (bias : Nat) (stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ position : Nat, position∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (latin : data.regs.rdi.toBitVec.msb=true)
    (inputs : TextPackedLatinResources retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size offset pointer counter count bytes pending)
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset.toNat (offset.toNat+bytes.size)=bytes) :
    ∃ final, TextPackedLatinResult retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+offset) bytes initial pending final ∧
      Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes) :=
  text_eventually_witness _ _ (text_packed_latin_loaded_world retained data bias stop size offset pointer counter count bytes pending initial tables text codeOwned
    savesSeparate slots localsSeparate offsetWritable lengthWritable packed latin inputs objectSize objectBytes)

theorem text_escaped_loaded_codes (retained : BitVec 64 → Prop) (data : MachineData) (bias : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index)) :
    BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes ∧
    BytesAt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec readerSpanBytes ∧
    BytesAt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec readWordBytes := by
  have textLoaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have spanLoaded := symbol_prefix_loaded image @TEXT_SPAN_INDEXES@
    @TEXT_SPAN_PLACEMENT@ bias 189
    data.dmem span_placement text (by decide)
  have wordLoaded := symbol_prefix_loaded image @TEXT_WORD_INDEXES@
    @TEXT_WORD_PLACEMENT@ bias 5
    data.dmem word_placement text (by decide)
  have spanTarget : Int64.ofNat @TEXT_SPAN_ADDRESS@=Int64.ofNat @TEXT_ADDRESS@+Int64.ofInt (-1968) := by decide
  have spanPointer : Int64.ofNat (bias+@TEXT_SPAN_ADDRESS@)=(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968) := by
    simpa only [Int64.ofNat_add,Int64.add_assoc] using
      congrArg (fun pc => Int64.ofNat bias+pc) spanTarget
  have wordTarget : Int64.ofNat @TEXT_WORD_ADDRESS@=Int64.ofNat @TEXT_SPAN_ADDRESS@-1504 := by decide
  have wordPointer : Int64.ofNat (bias+@TEXT_WORD_ADDRESS@)=(Int64.ofNat (bias+@TEXT_SPAN_ADDRESS@))-1504 := by
    simpa only [Int64.ofNat_add,Int64.sub_eq_add_neg,Int64.add_assoc] using
      congrArg (fun pc => Int64.ofNat bias+pc) wordTarget
  rw [spanPointer] at wordPointer
  have spanSource : BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec readerSpanBytes := by
    simpa only [←spanPointer,Int64.toBitVec_ofNat',span_code] using spanLoaded
  have wordSource : BytesAt data.dmem (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec readWordBytes := by
    simpa only [←wordPointer,Int64.toBitVec_ofNat',word_code] using wordLoaded
  have frame := text_escaped_call_memory retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) savesSeparate callSeparate
  refine ⟨?_,bytesAt_frame frame spanRetained spanSource,bytesAt_frame frame wordRetained wordSource⟩
  simpa only [Int64.toBitVec_ofNat',text_code] using textLoaded

theorem text_escaped_encoding_loaded_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index)) :
    Eventually textMachine (TextEscapedEncodingResult spanOwned tables data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  exact text_escaped_encoding_world retained spanOwned errorOwned tables payload data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial
    entry {spanInputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate textOwned

theorem text_escaped_encoding_loaded_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index)) :
    ∀ steps, safePrefix textMachine (TextEscapedEncodingResult spanOwned tables data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_encoding_loaded_world retained spanOwned errorOwned tables payload data bias pending initial text codeOwned savesSeparate slots
    callSlot escaped callSeparate spanRetained wordRetained spanInputs countValid rowValid textOwned)

theorem text_escaped_encoding_loaded_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index)) :
    ∃ final, (TextEscapedEncodingResult spanOwned tables data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial) final :=
  text_eventually_witness _ _ (text_escaped_encoding_loaded_world retained spanOwned errorOwned tables payload data bias pending initial text codeOwned savesSeparate slots
    callSlot escaped callSeparate spanRetained wordRetained spanInputs countValid rowValid textOwned)

theorem text_escaped_latin_loaded_world (retained spanOwned bodyOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (stop : Int64) (size pointer counter : UInt64) (count offset length : Nat) (bytes : ByteArray)
    (retainedSubset : ∀ address, retained address → bodyOwned address)
    (heap : TextEscapedLatinHeap spanOwned bodyOwned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size pointer counter count offset length bytes pending)
    (logicalSpan : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (objectSize : tables.obj.size=size.toNat) (objectBytes : tables.obj.extract offset (offset+length)=bytes) :
    Eventually textMachine (fun final => TextPackedLatinResult retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+UInt64.ofNat offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes))
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  exact text_escaped_latin_world retained spanOwned bodyOwned errorOwned tables payload data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop
    size pointer counter count offset length bytes pending initial entry
    {spanInputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate textOwned
    retainedSubset heap logicalSpan objectSize objectBytes

theorem text_escaped_latin_loaded_safe (retained spanOwned bodyOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (stop : Int64) (size pointer counter : UInt64) (count offset length : Nat) (bytes : ByteArray)
    (retainedSubset : ∀ address, retained address → bodyOwned address)
    (heap : TextEscapedLatinHeap spanOwned bodyOwned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size pointer counter count offset length bytes pending)
    (logicalSpan : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (objectSize : tables.obj.size=size.toNat) (objectBytes : tables.obj.extract offset (offset+length)=bytes) :
    ∀ steps, safePrefix textMachine (fun final => TextPackedLatinResult retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+UInt64.ofNat offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes)) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_latin_loaded_world retained spanOwned bodyOwned errorOwned tables payload data bias pending initial text codeOwned savesSeparate slots
    callSlot escaped callSeparate spanRetained wordRetained spanInputs countValid rowValid textOwned
    stop size pointer counter count offset length bytes retainedSubset heap logicalSpan objectSize objectBytes)

theorem text_escaped_latin_loaded_witness (retained spanOwned bodyOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (stop : Int64) (size pointer counter : UInt64) (count offset length : Nat) (bytes : ByteArray)
    (retainedSubset : ∀ address, retained address → bodyOwned address)
    (heap : TextEscapedLatinHeap spanOwned bodyOwned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop size pointer counter count offset length bytes pending)
    (logicalSpan : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (objectSize : tables.obj.size=size.toNat) (objectBytes : tables.obj.extract offset (offset+length)=bytes) :
    ∃ final, TextPackedLatinResult retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop (pointer+UInt64.ofNat offset) bytes initial pending final ∧
      Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes) :=
  text_eventually_witness _ _ (text_escaped_latin_loaded_world retained spanOwned bodyOwned errorOwned tables payload data bias pending initial text codeOwned savesSeparate slots
    callSlot escaped callSeparate spanRetained wordRetained spanInputs countValid rowValid textOwned
    stop size pointer counter count offset length bytes retainedSubset heap logicalSpan objectSize objectBytes)


theorem text_packed_raw_positive_loaded_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceAdvisedBufferedInputs retained owned (textPackedRawData data size payload)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textPackedRawData data size payload)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119552).toBitVec 8
        ((textPackedRawData data size payload).regs.rcx+counter).toBitVec.toInt)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually textMachine
      (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have entry : TextPackedRawEntryInputs owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size payload :=
    ⟨code,codeOwned,sizeWord,pointerWord,sizeOwned,pointerOwned,savesSeparate,slots,localsSeparate,offsetWritable,lengthWritable,packed,raw⟩
  exact text_packed_raw_positive_world retained owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop tables size payload counter pending initial count
    entry subset inputs separate maps admission

theorem text_packed_raw_positive_loaded_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceAdvisedBufferedInputs retained owned (textPackedRawData data size payload)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textPackedRawData data size payload)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119552).toBitVec 8
        ((textPackedRawData data size payload).regs.rcx+counter).toBitVec.toInt)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_raw_positive_loaded_world retained owned data bias stop tables size payload counter pending initial count
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw
    subset inputs separate maps admission)

theorem text_packed_raw_positive_loaded_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceAdvisedBufferedInputs retained owned (textPackedRawData data size payload)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textPackedRawData data size payload)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119552).toBitVec 8
        ((textPackedRawData data size payload).regs.rcx+counter).toBitVec.toInt)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld, (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) final :=
  text_eventually_witness _ _ (text_packed_raw_positive_loaded_world retained owned data bias stop tables size payload counter pending initial count
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw
    subset inputs separate maps admission)

theorem text_packed_raw_chunks_loaded_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceChunkOriginalInputs retained owned (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8 0)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119552).toBitVec 8 value)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually textMachine
      (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have entry : TextPackedRawEntryInputs owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size payload :=
    ⟨code,codeOwned,sizeWord,pointerWord,sizeOwned,pointerOwned,savesSeparate,slots,localsSeparate,offsetWritable,lengthWritable,packed,raw⟩
  exact text_packed_raw_chunks_world retained owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop tables size payload counter pending initial count
    entry subset inputs separate maps admission

theorem text_packed_raw_chunks_loaded_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceChunkOriginalInputs retained owned (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8 0)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119552).toBitVec 8 value)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_raw_chunks_loaded_world retained owned data bias stop tables size payload counter pending initial count
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw
    subset inputs separate maps admission)

theorem text_packed_raw_chunks_loaded_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceChunkOriginalInputs retained owned (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8 0)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119552).toBitVec 8 value)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld, (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) final :=
  text_eventually_witness _ _ (text_packed_raw_chunks_loaded_world retained owned data bias stop tables size payload counter pending initial count
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw
    subset inputs separate maps admission)

theorem text_packed_raw_zero_loaded_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceZeroInputs owned (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=(textPackedRawData data size payload).regs.rsi.toNat)
    (countOwned : ∀ index, index<8 →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textPackedRawData data size payload).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textPackedRawData data size payload).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    Eventually textMachine
      (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have entry : TextPackedRawEntryInputs owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size payload :=
    ⟨code,codeOwned,sizeWord,pointerWord,sizeOwned,pointerOwned,savesSeparate,slots,localsSeparate,offsetWritable,lengthWritable,packed,raw⟩
  exact text_packed_raw_zero_world retained owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop tables size payload counter pending initial
    entry subset inputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound

theorem text_packed_raw_zero_loaded_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceZeroInputs owned (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=(textPackedRawData data size payload).regs.rsi.toNat)
    (countOwned : ∀ index, index<8 →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textPackedRawData data size payload).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textPackedRawData data size payload).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∀ steps, safePrefix textMachine (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_raw_zero_loaded_world retained owned data bias stop tables size payload counter pending initial
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw
    subset inputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

theorem text_packed_raw_zero_loaded_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceZeroInputs owned (textPackedRawData data size payload)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=(textPackedRawData data size payload).regs.rsi.toNat)
    (countOwned : ∀ index, index<8 →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textPackedRawData data size payload).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textPackedRawData data size payload).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∃ final : WorldState ProcessWorld, (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) final :=
  text_eventually_witness _ _ (text_packed_raw_zero_loaded_world retained owned data bias stop tables size payload counter pending initial
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw
    subset inputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

theorem text_escaped_raw_prefix_loaded_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld) (size pointer : UInt64) (offset length : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output)) :
    Eventually textMachine (fun final => final.cpu.pc=(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568) ∧
      final.world=⟨initial,none⟩ ∧ StringFrame retained data final.cpu.data ∧
      final.cpu.data.regs.rdi=pointer ∧ final.cpu.data.regs.rsi=size ∧
      final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.rcx=UInt64.ofNat length ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.putSlice tables.obj offset length) ∧
      offset<2^64 ∧ length<2^64 ∧
      ∃ encoded : MachineData,
        SpanReturn spanOwned (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))) offset length 0 ⟨encoded,(Int64.ofNat (bias+@TEXT_ADDRESS@))+414⟩ ∧
        TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final.cpu)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  exact text_escaped_raw_prefix_world retained spanOwned errorOwned tables payload data
    (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial size pointer offset length entry
    {inputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate subset textOwned
    rbxOwned rbpOwned sizeOwned pointerOwned sizeWord pointerWord raw

theorem text_escaped_raw_prefix_loaded_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld) (size pointer : UInt64) (offset length : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output)) :
    ∀ steps, safePrefix textMachine (fun final => final.cpu.pc=(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568) ∧
      final.world=⟨initial,none⟩ ∧ StringFrame retained data final.cpu.data ∧
      final.cpu.data.regs.rdi=pointer ∧ final.cpu.data.regs.rsi=size ∧
      final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.rcx=UInt64.ofNat length ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.putSlice tables.obj offset length) ∧
      offset<2^64 ∧ length<2^64 ∧
      ∃ encoded : MachineData,
        SpanReturn spanOwned (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))) offset length 0 ⟨encoded,(Int64.ofNat (bias+@TEXT_ADDRESS@))+414⟩ ∧
        TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final.cpu) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_prefix_loaded_world retained spanOwned errorOwned tables payload data bias pending initial size pointer offset length
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained
    inputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw)

theorem text_escaped_raw_prefix_loaded_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld) (size pointer : UInt64) (offset length : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output)) :
    ∃ final : WorldState ProcessWorld, (fun final => final.cpu.pc=(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568) ∧
      final.world=⟨initial,none⟩ ∧ StringFrame retained data final.cpu.data ∧
      final.cpu.data.regs.rdi=pointer ∧ final.cpu.data.regs.rsi=size ∧
      final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.rcx=UInt64.ofNat length ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.putSlice tables.obj offset length) ∧
      offset<2^64 ∧ length<2^64 ∧
      ∃ encoded : MachineData,
        SpanReturn spanOwned (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))) offset length 0 ⟨encoded,(Int64.ofNat (bias+@TEXT_ADDRESS@))+414⟩ ∧
        TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final.cpu) final :=
  text_eventually_witness _ _ (text_escaped_raw_prefix_loaded_world retained spanOwned errorOwned tables payload data bias pending initial size pointer offset length
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained
    inputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw)

theorem text_escaped_raw_zero_loaded_world (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (retainedOwned : ∀ address, retained address → owned address)
    (heapOwned : ∀ address, owned address → spanOwned address)
    (sliceInputs : PutSliceZeroInputs owned (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=size.toNat)
    (countOwned : ∀ index, index<8 →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    Eventually textMachine
      (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  exact text_escaped_raw_zero_world retained owned spanOwned errorOwned tables payload data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop pending initial size pointer counter offset length
    entry {spanInputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw retainedOwned heapOwned sliceInputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound

theorem text_escaped_raw_zero_loaded_safe (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (retainedOwned : ∀ address, retained address → owned address)
    (heapOwned : ∀ address, owned address → spanOwned address)
    (sliceInputs : PutSliceZeroInputs owned (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=size.toNat)
    (countOwned : ∀ index, index<8 →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∀ steps, safePrefix textMachine (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_zero_loaded_world retained owned spanOwned errorOwned tables payload data bias stop pending initial size pointer counter offset length
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained spanInputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw retainedOwned heapOwned sliceInputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

theorem text_escaped_raw_zero_loaded_witness (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (retainedOwned : ∀ address, retained address → owned address)
    (heapOwned : ∀ address, owned address → spanOwned address)
    (sliceInputs : PutSliceZeroInputs owned (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=size.toNat)
    (countOwned : ∀ index, index<8 →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∃ final : WorldState ProcessWorld, (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending) final :=
  text_eventually_witness _ _ (text_escaped_raw_zero_loaded_world retained owned spanOwned errorOwned tables payload data bias stop pending initial size pointer counter offset length
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained spanInputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw retainedOwned heapOwned sliceInputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

theorem text_escaped_raw_positive_loaded_world (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceAdvisedBufferedInputs retained owned
        (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (advice : TextAdviceReadResources spanOwned
      (Mem.storeInt (putSlicePrologueData (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (UInt64.ofNat length+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually textMachine
      (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  exact text_escaped_raw_positive_world retained owned spanOwned errorOwned tables payload data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop pending initial size pointer counter offset length count
    entry {spanInputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw heapOwned sliceInputs separate advice admission

theorem text_escaped_raw_positive_loaded_safe (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceAdvisedBufferedInputs retained owned
        (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (advice : TextAdviceReadResources spanOwned
      (Mem.storeInt (putSlicePrologueData (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (UInt64.ofNat length+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_positive_loaded_world retained owned spanOwned errorOwned tables payload data bias stop pending initial size pointer counter offset length count
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained spanInputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw heapOwned sliceInputs separate advice admission)

theorem text_escaped_raw_positive_loaded_witness (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceAdvisedBufferedInputs retained owned
        (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (advice : TextAdviceReadResources spanOwned
      (Mem.storeInt (putSlicePrologueData (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 (UInt64.ofNat length+counter).toBitVec.toInt) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld, (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending) final :=
  text_eventually_witness _ _ (text_escaped_raw_positive_loaded_world retained owned spanOwned errorOwned tables payload data bias stop pending initial size pointer counter offset length count
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained spanInputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw heapOwned sliceInputs separate advice admission)

theorem text_escaped_raw_chunks_loaded_world (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceChunkOriginalInputs retained owned
      (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (advice : ∀ value : Int, TextAdviceReadResources spanOwned
      (Mem.storeInt (Mem.storeInt
        (putSlicePrologueData (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8 0) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 value) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually textMachine
      (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  exact text_escaped_raw_chunks_world retained owned spanOwned errorOwned tables payload data (Int64.ofNat (bias+@TEXT_ADDRESS@)) stop pending initial size pointer counter offset length count
    entry {spanInputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw heapOwned sliceInputs separate advice admission

theorem text_escaped_raw_chunks_loaded_safe (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceChunkOriginalInputs retained owned
      (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (advice : ∀ value : Int, TextAdviceReadResources spanOwned
      (Mem.storeInt (Mem.storeInt
        (putSlicePrologueData (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8 0) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 value) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_chunks_loaded_world retained owned spanOwned errorOwned tables payload data bias stop pending initial size pointer counter offset length count
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained spanInputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw heapOwned sliceInputs separate advice admission)

theorem text_escaped_raw_chunks_loaded_witness (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat) (stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceChunkOriginalInputs retained owned
      (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) tables.obj)
    (advice : ∀ value : Int, TextAdviceReadResources spanOwned
      (Mem.storeInt (Mem.storeInt
        (putSlicePrologueData (textEscapedRawData data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length)).dmem
        ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2118208).toBitVec 8 0) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2117984).toBitVec 8 value) (Int64.ofNat (bias+@TEXT_ADDRESS@)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,(Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld, (TextRawResult retained data ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) stop tables offset length initial pending) final :=
  text_eventually_witness _ _ (text_escaped_raw_chunks_loaded_world retained owned spanOwned errorOwned tables payload data bias stop pending initial size pointer counter offset length count
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained spanInputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw heapOwned sliceInputs separate advice admission)


theorem text_escaped_decode_loaded_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld) 
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending) :
    Eventually textMachine (TextEscapedDecodeResult spanOwned tables data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial)
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  exact text_escaped_decode_world retained spanOwned errorOwned tables payload data
    (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial entry {inputs with code := spanCode,helper := wordCode}

theorem text_escaped_decode_loaded_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld) 
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending) :
    ∀ steps, safePrefix textMachine (TextEscapedDecodeResult spanOwned tables data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_decode_loaded_world retained spanOwned errorOwned tables payload data bias pending initial
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained callSeparate inputs)

theorem text_escaped_decode_loaded_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (pending : ByteArray) (initial : OutputWorld) 
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending) :
    ∃ final : WorldState ProcessWorld, (TextEscapedDecodeResult spanOwned tables data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending initial) final :=
  text_eventually_witness _ _ (text_escaped_decode_loaded_world retained spanOwned errorOwned tables payload data bias pending initial
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained callSeparate inputs)

theorem text_packed_latin_rejected_loaded_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (tables : Mochi.Disk.R2.Read.T) 
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (latin : data.regs.rdi.toBitVec.msb=true)
    (resources : TextDamageResources owned (textPackedData (textPrologueData data)) (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sizeWord : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (invalid : size.toNat<(textPackedWordsData data).regs.r9.toNat ∨
      size.toNat-(textPackedWordsData data).regs.r9.toNat<(textPackedWordsData data).regs.rdx.toNat) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have entry : TextPackedLatinEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,localsSeparate,offsetWritable,lengthWritable,packed,latin⟩
  have afterCode : BytesAt (textPackedData (textPrologueData data)).dmem
      (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes :=
    bytesAt_frame (text_packed_entry_frame retained data savesSeparate localsSeparate) codeOwned code
  exact text_packed_latin_rejected_world retained owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size
    pending initial tables entry {resources with code := afterCode} sizeWord objectSize invalid

theorem text_packed_latin_rejected_loaded_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (tables : Mochi.Disk.R2.Read.T) 
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (latin : data.regs.rdi.toBitVec.msb=true)
    (resources : TextDamageResources owned (textPackedData (textPrologueData data)) (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sizeWord : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (invalid : size.toNat<(textPackedWordsData data).regs.r9.toNat ∨
      size.toNat-(textPackedWordsData data).regs.r9.toNat<(textPackedWordsData data).regs.rdx.toNat) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_latin_rejected_loaded_world retained owned data bias size pending initial tables text codeOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed latin
    resources sizeWord objectSize invalid)

theorem text_packed_latin_rejected_loaded_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (tables : Mochi.Disk.R2.Read.T) 
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (latin : data.regs.rdi.toBitVec.msb=true)
    (resources : TextDamageResources owned (textPackedData (textPrologueData data)) (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sizeWord : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (invalid : size.toNat<(textPackedWordsData data).regs.r9.toNat ∨
      size.toNat-(textPackedWordsData data).regs.r9.toNat<(textPackedWordsData data).regs.rdx.toNat) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_packed_latin_rejected_loaded_world retained owned data bias size pending initial tables text codeOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed latin
    resources sizeWord objectSize invalid)

theorem text_escaped_latin_rejected_loaded_world (retained spanOwned errorOwned owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (size : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  have afterCode : BytesAt (textEscapedReturnData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := entry.callCode callSeparate
  exact text_escaped_latin_rejected_world retained spanOwned errorOwned owned tables payload data
    (Int64.ofNat (bias+@TEXT_ADDRESS@)) size offset length pending initial entry
    {inputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate textOwned
    {heap with resources := {heap.resources with code := afterCode}} sizeOwned sizeWord objectSize decoded invalid

theorem text_escaped_latin_rejected_loaded_safe (retained spanOwned errorOwned owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (size : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_latin_rejected_loaded_world retained spanOwned errorOwned owned tables payload data bias size offset length pending initial
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained inputs countValid rowValid callSeparate textOwned
    heap sizeOwned sizeWord objectSize decoded invalid)

theorem text_escaped_latin_rejected_loaded_witness (retained spanOwned errorOwned owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (size : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_escaped_latin_rejected_loaded_world retained spanOwned errorOwned owned tables payload data bias size offset length pending initial
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained inputs countValid rowValid callSeparate textOwned
    heap sizeOwned sizeWord objectSize decoded invalid)

theorem text_slice_loaded_code (data : MachineData) (bias : Nat)
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem) :
    BytesAt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec readerPutSliceBytes := by
  have bytes := symbol_prefix_loaded image _ _ _ _ _ bias 837 data.dmem slice_placement text (by decide)
  have quoted : BytesAt data.dmem (BitVec.ofNat 64 (bias+(@TEXT_ADDRESS@-1568))) readerPutSliceBytes := by
    simpa only [Int64.toBitVec_ofNat',slice_code] using bytes
  have address : BitVec.ofNat 64 (bias+(@TEXT_ADDRESS@-1568))=
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec := by
    simp only [BitVec.ofNat_add,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc]
    rfl
  rw [←address]
  exact quoted

theorem text_packed_raw_rejected_loaded_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (tables : Mochi.Disk.R2.Read.T) (size pointer : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (sizeOwned : ∀ index, index<8 → retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (inputs : PutSliceDamageInputs retained owned (textPackedRawData data size pointer)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) pending)
    (objectSize : tables.obj.size=size.toNat) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  have loaded := symbol_prefix_loaded image @TEXT_INDEXES@
    @TEXT_PLACEMENT@ bias 447
    data.dmem text_placement text (by decide)
  have code : BytesAt data.dmem (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := by
    simpa only [Int64.toBitVec_ofNat',text_code] using loaded
  have entry : TextPackedRawEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer :=
    ⟨code,codeOwned,sizeWord,pointerWord,sizeOwned,pointerOwned,savesSeparate,slots,localsSeparate,
      offsetWritable,lengthWritable,packed,raw⟩
  have afterSlice : BytesAt (textPackedRawData data size pointer).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec readerPutSliceBytes :=
    bytesAt_frame (text_packed_entry_frame retained data savesSeparate localsSeparate)
      inputs.codeOwned (text_slice_loaded_code data bias text)
  exact text_packed_raw_rejected_world retained owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) tables size pointer
    pending initial entry {inputs with code := afterSlice} objectSize

theorem text_packed_raw_rejected_loaded_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (tables : Mochi.Disk.R2.Read.T) (size pointer : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (sizeOwned : ∀ index, index<8 → retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (inputs : PutSliceDamageInputs retained owned (textPackedRawData data size pointer)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) pending)
    (objectSize : tables.obj.size=size.toNat) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_raw_rejected_loaded_world retained owned data bias tables size pointer pending initial
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw inputs objectSize)

theorem text_packed_raw_rejected_loaded_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (bias : Nat) (tables : Mochi.Disk.R2.Read.T) (size pointer : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=some (pointer.toNat : Int))
    (sizeOwned : ∀ index, index<8 → retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old)
    (lengthWritable : ∃ old : Int,
      Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (inputs : PutSliceDamageInputs retained owned (textPackedRawData data size pointer)
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)) pending)
    (objectSize : tables.obj.size=size.toNat) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_packed_raw_rejected_loaded_world retained owned data bias tables size pointer pending initial
    text codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable lengthWritable packed raw inputs objectSize)

theorem text_escaped_raw_rejected_loaded_world (retained spanOwned errorOwned sliceRetained owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (size pointer : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (sliceRetainedAtCall : ∀ index, index<readerPutSliceBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sliceSpanOwned : ∀ index, index<readerPutSliceBytes.length →
      spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (sliceCodeOwned : ∀ index, index<readerPutSliceBytes.length →
      sliceRetained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (handlerOwned : ∀ address, DamagedInitialRead owned (putSliceDamageProjection data)
      (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568))-1104) address → sliceRetained address)
    (separate : ∀ address, sliceRetained address → ∀ position : Nat, position∈[8,16,24,32,40] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ := by
  obtain ⟨code,spanCode,wordCode⟩ := text_escaped_loaded_codes retained data bias text savesSeparate
    callSeparate spanRetained wordRetained
  have entry : TextEscapedEntryInputs retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) :=
    ⟨code,codeOwned,savesSeparate,slots,callSlot,escaped⟩
  have calledSlice : BytesAt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec readerPutSliceBytes :=
    bytesAt_frame (text_escaped_call_memory retained data (Int64.ofNat (bias+@TEXT_ADDRESS@)) savesSeparate callSeparate)
      sliceRetainedAtCall (text_slice_loaded_code data bias text)
  have afterCode : BytesAt (textEscapedReturnData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem
      (Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec readerPutTextBytes := entry.callCode callSeparate
  exact text_escaped_raw_rejected_world retained spanOwned errorOwned sliceRetained owned tables payload data
    (Int64.ofNat (bias+@TEXT_ADDRESS@)) size pointer offset length pending initial entry
    {inputs with code := spanCode,helper := wordCode} countValid rowValid callSeparate textOwned rbxOwned rbpOwned
    {heap with resources := {heap.resources with code := afterCode}} calledSlice sliceSpanOwned sliceCodeOwned
    handlerOwned separate sizeOwned pointerOwned sizeWord pointerWord objectSize decoded invalid

theorem text_escaped_raw_rejected_loaded_safe (retained spanOwned errorOwned sliceRetained owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (size pointer : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (sliceRetainedAtCall : ∀ index, index<readerPutSliceBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sliceSpanOwned : ∀ index, index<readerPutSliceBytes.length →
      spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (sliceCodeOwned : ∀ index, index<readerPutSliceBytes.length →
      sliceRetained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (handlerOwned : ∀ address, DamagedInitialRead owned (putSliceDamageProjection data)
      (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568))-1104) address → sliceRetained address)
    (separate : ∀ address, sliceRetained address → ∀ position : Nat, position∈[8,16,24,32,40] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) steps
      ⟨⟨data,(Int64.ofNat (bias+@TEXT_ADDRESS@))⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_rejected_loaded_world retained spanOwned errorOwned sliceRetained owned tables payload data bias size pointer offset length pending initial
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained sliceRetainedAtCall inputs countValid rowValid
    callSeparate textOwned rbxOwned rbpOwned heap sliceSpanOwned sliceCodeOwned handlerOwned separate
    sizeOwned pointerOwned sizeWord pointerWord objectSize decoded invalid)

theorem text_escaped_raw_rejected_loaded_witness (retained spanOwned errorOwned sliceRetained owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (bias : Nat)
    (size pointer : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    
    (text : TextLoaded image @TEXT_SEGMENT@ bias data.dmem)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (spanRetained : ∀ index, index<readerSpanBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)).toBitVec+BitVec.ofNat 64 index))
    (wordRetained : ∀ index, index<readWordBytes.length →
      retained ((((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968))-1504).toBitVec+BitVec.ofNat 64 index))
    (sliceRetainedAtCall : ∀ index, index<readerPutSliceBytes.length →
      retained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@)))
      ((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1968)) ((Int64.ofNat (bias+@TEXT_ADDRESS@))+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned ((Int64.ofNat (bias+@TEXT_ADDRESS@)).toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data (Int64.ofNat (bias+@TEXT_ADDRESS@)) pending)
    (sliceSpanOwned : ∀ index, index<readerPutSliceBytes.length →
      spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (sliceCodeOwned : ∀ index, index<readerPutSliceBytes.length →
      sliceRetained (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (handlerOwned : ∀ address, DamagedInitialRead owned (putSliceDamageProjection data)
      (((Int64.ofNat (bias+@TEXT_ADDRESS@))+Int64.ofInt (-1568))-1104) address → sliceRetained address)
    (separate : ∀ address, sliceRetained address → ∀ position : Nat, position∈[8,16,24,32,40] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (sizeOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned (((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data (Int64.ofNat (bias+@TEXT_ADDRESS@))).dmem ((Int64.ofNat (bias+@TEXT_ADDRESS@))+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_escaped_raw_rejected_loaded_world retained spanOwned errorOwned sliceRetained owned tables payload data bias size pointer offset length pending initial
    text codeOwned savesSeparate slots callSlot escaped spanRetained wordRetained sliceRetainedAtCall inputs countValid rowValid
    callSeparate textOwned rbxOwned rbpOwned heap sliceSpanOwned sliceCodeOwned handlerOwned separate
    sizeOwned pointerOwned sizeWord pointerWord objectSize decoded invalid)


"""
    for placeholder, value in replacements.items():
        source = source.replace(placeholder, value)
    if '@TEXT_' in source or '@HELPERS@' in source:
        raise ValueError('incomplete put_text certificate substitution')
    return source.splitlines()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    image = args.elf.resolve()
    data = image.read_bytes()
    symbols = [symbol for symbol, _, _ in SYMBOLS.values()] + [
        "memcpy", "memset", "rows", "need_count", "parse_u64.part.0", "line_of", "flush_out", "put_ch", "put_str", "put_u64", "span_of.part.0", "die3", "die", "damaged", "put_slice.isra.0", "put_text"]
    hints, program_count = search_hints(data, symbols)
    lines = [
        "import MochiMread", "import MochiMmap.ElfText", "import MochiMmap.Safety", "",
        "namespace Mochi.Machine.Mread.Artifact",
        "open Mochi.Machine.Mmap Mochi.Machine.Mmap.Elf Mochi.Machine.Mread.Syscall",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 2000000",
        "attribute [local irreducible] returns returnsWith runsWith safeForWith stepFillUsing stepReader",
        f"noncomputable def image : Input := elfInput({json.dumps(str(image))})",
        f"theorem image_size : image.size={len(data)} := rfl",
        "theorem image_storage : image.Valid := by constructor <;> decide",
    ]
    for stem, (symbol, _, _) in SYMBOLS.items():
        lines += symbol_lines(stem, hints[symbol], program_count, data)
    lines += full_cell_certificate_lines(hints)
    lines += memcpy_certificate_lines(hints["memcpy"], program_count, data)
    lines += memset_certificate_lines(hints["memset"], program_count, data)
    lines += rows_certificate_lines(hints, program_count, data)
    lines += need_count_certificate_lines(hints, program_count, data)
    lines += parse_certificate_lines(hints["parse_u64.part.0"], program_count, data)
    lines += line_certificate_lines(hints, program_count, data)
    lines += flush_certificate_lines(hints["flush_out"], program_count, data)
    lines += put_char_certificate_lines(hints["put_ch"], program_count, data)
    lines += put_string_certificate_lines(hints["put_str"], program_count, data)
    lines += put_number_certificate_lines(hints["put_u64"], program_count, data)
    lines += span_certificate_lines(hints, program_count, data)
    lines += error_certificate_lines(hints, program_count, data)
    lines += caller_certificate_lines(hints)
    lines += line_complete_certificate_lines(hints, program_count, data)
    lines += slice_certificate_lines(hints, program_count, data)
    lines += slice_small_certificate_lines(hints)
    lines += slice_buffered_certificate_lines(hints)
    lines += slice_large_certificate_lines(hints)
    lines += slice_advice_certificate_lines(hints)
    lines += slice_maintained_positive_certificate_lines(hints)
    lines += slice_chunks_original_certificate_lines(hints)
    lines += text_certificate_lines(hints)
    lines += ["end Mochi.Machine.Mread.Artifact", ""]
    lines += ["#print axioms Mochi.Machine.Mread.Artifact." + name for name in REPORTS]
    args.output.write_text("\n".join(lines) + "\n")
    print(f"Reader ELF SHA-256 {hashlib.sha256(data).hexdigest()}")
    print(f"Prepared {len(REPORTS)} whole-ELF reader reports")


if __name__ == "__main__":
    main()
