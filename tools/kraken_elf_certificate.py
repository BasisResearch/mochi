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

GLOBAL_SYMBOLS = {"map_class": 8, "map_once": 4}


def search_hints(data, symbols=None):
    """Search metadata only. Every proposed fact is checked by locateSymbol."""
    symbols = SYMBOLS if symbols is None else set(symbols)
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
            if name not in symbols:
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
    if set(found) != symbols:
        raise ValueError(f"missing function symbols {sorted(symbols - set(found))}")
    return found, phnum


def global_hints(data):
    """Propose BSS object indexes for the independent Lean zero-fill checker."""
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, header[6] + 64 * i)
                for i in range(header[12])]
    segments = [struct.unpack_from("<IIQQQQQQ", data, header[5] + 56 * i)
                for i in range(header[10])]
    found = {}
    for table_index, table in enumerate(sections):
        if table[1] != 2:
            continue
        strings = sections[table[6]]
        for symbol_index in range(table[5] // 24):
            name_offset, info, other, section_index, address, size = struct.unpack_from(
                "<IBBHQQ", data, table[4] + 24 * symbol_index)
            start = strings[4] + name_offset
            end = data.index(b"\0", start, strings[4] + strings[5])
            name = data[start:end].decode("ascii", errors="replace")
            if name not in GLOBAL_SYMBOLS:
                continue
            if name in found or info not in (1, 17) or other != 0 or size != GLOBAL_SYMBOLS[name]:
                raise ValueError(f"expected one sized local/global object for {name}")
            zero_section = sections[section_index]
            loads = [(i, segment) for i, segment in enumerate(segments)
                     if segment[0] == 1 and segment[3] + segment[5] <= address
                     and address + size <= segment[3] + segment[6]]
            if len(loads) != 1:
                raise ValueError(f"expected one zero-filled load segment for {name}")
            load_index, segment = loads[0]
            found[name] = {
                "symtab": table_index, "symbol": symbol_index, "load": load_index,
                "placement": [address, size, section_index, zero_section[3], zero_section[5],
                              segment[3], segment[5], segment[6]],
            }
    if set(found) != set(GLOBAL_SYMBOLS):
        raise ValueError(f"missing global objects {sorted(set(GLOBAL_SYMBOLS) - set(found))}")
    return found


def init_certificate_lines(data, hints, globals_found):
    '''Emit checked initializer bytes, linked targets and its complete execution.'''
    hint = hints["map_init"]
    placement = hint["placement"]
    offset, address, size, _, text_offset, text_address, text_size, *_ = placement
    code = data[offset:offset + 39]
    if len(code) != 39:
        raise ValueError("incomplete initializer instruction window")
    displacements = list(code[11:15] + code[18:22] + code[23:27] + code[30:34])
    byte_args = " ".join(map(str, displacements))
    init = f"(Int64.ofNat (bias+{address}))"
    targets = [
        ("foreach", hints["map_foreach"]["placement"][1], 15, displacements[:4]),
        ("finalizer", hints["map_finalize"]["placement"][1], 22, displacements[4:8]),
        ("registration", address + 27 + struct.unpack_from("<i", code, 23)[0],
         27, displacements[8:12]),
        ("class", globals_found["map_class"]["placement"][0], 34, displacements[12:]),
    ]
    lines = [
        f"theorem init_count : 39 ≤ {size} := by decide",
        f"theorem init_code : image.slice {offset} 39 = initBytes {byte_args} := by decide",
    ]
    reports = ["init_count", "init_code"]
    for name, target, following, raw in targets:
        relative = "rel32Offset " + " ".join(map(str, raw))
        lines.extend([
            f"theorem init_{name}_target (bias : Nat) :",
            f"    Int64.ofNat (bias+{target}) = {init}+{following}+{relative} := by",
            f"  have h : Int64.ofNat {target} = (Int64.ofNat {address})+{following}+{relative} := by decide",
            "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
            "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        ])
        reports.append("init_" + name + "_target")
    foreach, finalizer, entry, slot = [
        f"(Int64.ofNat (bias+{target}))" for _, target, _, _ in targets
    ]
    parameters = [
        "    (execute : MachineState → Effects)",
        "    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)",
        "    (runtime : MachineState → Effects) (d : MachineData) (bias : Nat) (stop : Int64)",
        "    (inputs : InitInputs execute callerOwned preserved preResources available runtime d",
        f"      {init} {foreach} {finalizer} {entry} {slot} stop)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
    ]
    post = (
        "(fun t => ∃ classPointer : UInt64,\n"
        "        ByteReturn callerOwned d classPointer.toUInt8 t ∧ t.data.regs.rax=classPointer ∧\n"
        f"        Mem.loadInt t.data.dmem {slot}.toBitVec 8=some classPointer.toNat ∧\n"
        f"        ExternalClassMemory t.data.dmem classPointer {finalizer}.toUInt64 {foreach}.toUInt64)"
    )
    encoded = str(list(b"map_init"))
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    arguments = "execute callerOwned preserved preResources available runtime d bias stop inputs hText"
    lines.extend([
        "attribute [local irreducible] runsWith",
        "theorem init_complete_loaded",
        *parameters,
        f"    : runsWith execute stop {post} 9 ⟨d,{init}⟩ := by",
        f"  exact init_from_elf image {encoded} {hint['symtab']} {hint['symbol']} {hint['load']} {record} bias",
        "    map_init_placement execute callerOwned preserved preResources available runtime d",
        f"    {init} {foreach} {finalizer} {entry} {slot} stop inputs",
        f"    {byte_args} rfl hText init_count init_code",
        "    (init_foreach_target bias) (init_finalizer_target bias)",
        "    (init_registration_target bias) (init_class_target bias)",
        "theorem init_safe_loaded",
        *parameters,
        f"    : ∀ count, safeForWith execute stop count ⟨d,{init}⟩ := by",
        f"  exact runsWith_safeFor execute stop {post} 9 ⟨d,{init}⟩",
        f"    (init_complete_loaded {arguments})",
        "theorem init_witness_loaded",
        *parameters,
        f"    : ∃ t, t.pc=stop ∧ {post} t := by",
        f"  exact runsWith_witness execute stop {post} 9 ⟨d,{init}⟩",
        f"    (init_complete_loaded {arguments})",
    ])
    reports.extend(["init_complete_loaded", "init_safe_loaded", "init_witness_loaded"])
    open_address, open_size = hints["mochi_mmap_open"]["placement"][1:3]
    open_base = f"(Int64.ofNat (bias+{open_address}+index))"
    lines.extend([
        f"theorem decoder_ranges_order : {address}+39 ≤ {open_address} := by decide",
        f"theorem decoder_ranges_bound : {open_address}+{open_size} ≤ 2^64 := by decide",
        "theorem initializer_scalar_selected (bias index : Nat) (hIndex : index < 39) :",
        f"    initializerScalar {init} ({init}+.ofNat index)=true := by",
        f"  exact initializerScalar_inside {init} index hIndex",
        f"theorem constructor_scalar_excluded (bias index : Nat) (hIndex : index < {open_size}) :",
        f"    initializerScalar {init} {open_base}=false := by",
        f"  exact initializerScalar_constructor bias {address} {open_address} {open_size} index",
        "    decoder_ranges_order decoder_ranges_bound hIndex",
    ])
    reports.extend([
        "decoder_ranges_order", "decoder_ranges_bound", "initializer_scalar_selected",
        "constructor_scalar_excluded",
    ])
    fixed_cpu = f"(shimCpu fsBase (initializerScalar {init}) isExternal native)"
    fixed_engine = f"(optionalCpuEngine {fixed_cpu})"
    fetched_parameters = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)",
        "    (runtime : MachineState → Effects) (d : MachineData) (bias : Nat) (stop : Int64)",
        "    (resources : InitRuntimeResources callerOwned preserved preResources available runtime d",
        f"      {init} {foreach} {finalizer} {entry} {slot} stop)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        f"    (hExternalEntry : isExternal {entry}=false)",
        f"    (hNativeEntry : native {entry}=some runtime)",
    ]
    fetched_arguments = (
        "fsBase isExternal native callerOwned preserved preResources available runtime d bias stop "
        "resources hText hExternalCode hNativeCode hExternalEntry hNativeEntry"
    )
    lines.extend([
        "theorem init_fetched_complete_loaded",
        *fetched_parameters,
        f"    : runsWith {fixed_engine} stop {post} 9 ⟨d,{init}⟩ := by",
        f"  exact InitRuntimeResources.from_elf image {encoded} {hint['symtab']} {hint['symbol']} {hint['load']} {record} bias",
        f"    fsBase (initializerScalar {init}) isExternal native",
        "    callerOwned preserved preResources available runtime d",
        f"    {init} {foreach} {finalizer} {entry} {slot} stop resources",
        f"    {byte_args} (by decide) map_init_placement rfl hText init_count init_code",
        "    (init_foreach_target bias) (init_finalizer_target bias)",
        "    (init_registration_target bias) (init_class_target bias)",
        "    (initializer_scalar_selected bias) hExternalCode hNativeCode hExternalEntry hNativeEntry",
        "theorem init_fetched_safe_loaded",
        *fetched_parameters,
        f"    : ∀ count, safeForWith {fixed_engine} stop count ⟨d,{init}⟩ := by",
        f"  exact runsWith_safeFor {fixed_engine} stop {post} 9 ⟨d,{init}⟩",
        f"    (init_fetched_complete_loaded {fetched_arguments})",
        "theorem init_fetched_witness_loaded",
        *fetched_parameters,
        f"    : ∃ t, t.pc=stop ∧ {post} t := by",
        f"  exact runsWith_witness {fixed_engine} stop {post} 9 ⟨d,{init}⟩",
        f"    (init_fetched_complete_loaded {fetched_arguments})",
    ])
    reports.extend([
        "init_fetched_complete_loaded", "init_fetched_safe_loaded", "init_fetched_witness_loaded",
    ])
    return lines, reports


def shim_scope_certificate_lines(hints):
    """Propose complete C ranges whose placement is already independently checked."""
    lines = []
    reports = []
    for name, hint in sorted(hints.items()):
        encoded_name = str(list(name.encode("ascii")))
        placement = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
        address, size = hint["placement"][1:3]
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        theorem = name + "_shim_span"
        lines.extend([
            f"theorem {theorem} (bias offset : Nat) (hOffset : offset < {size}) :",
            f"    ShimAddress image bias (Int64.ofNat (bias+{address}+offset)) := by",
            f"  exact shim_symbol_span image bias {encoded_name} {indexes} {placement}",
            f"    (by decide) {name}_placement offset hOffset",
        ])
        reports.append(theorem)
    return lines, reports


def prologue_certificate_lines(data, hints, globals_found):
    """Propose the emitted entry bytes and both actual linked LEA targets."""
    hint = hints["mochi_mmap_open"]
    offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    if data[offset + 20] not in (0xa8, 0xb8):
        raise ValueError("unsupported constructor frame in the entry prologue")
    large = "true" if data[offset + 20] == 0xb8 else "false"
    initializer_bytes = list(data[offset + 9:offset + 13])
    control_bytes = list(data[offset + 47:offset + 51])
    byte_values = initializer_bytes + control_bytes
    byte_arguments = " ".join(map(str, byte_values))
    fields = ["ia", "ib", "ic", "iz", "oa", "ob", "oc", "oz"]
    field_binding = " ∧ ".join(
        f"resources.{name}={value}" for name, value in zip(fields, byte_values))
    initializer_address = hints["map_init"]["placement"][1]
    control_address = globals_found["map_once"]["placement"][0]
    base = f"(Int64.ofNat (bias+{address}))"
    initializer = f"(Int64.ofNat (bias+{initializer_address}))"
    control = f"(Int64.ofNat (bias+{control_address}))"
    placement = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    lines = [
        f"theorem prologue_count : 51 ≤ {size} := by decide",
        f"theorem prologue_code : image.slice {offset} 51 = openPrologueBytes {large} {byte_arguments} := by decide",
    ]
    reports = ["prologue_count", "prologue_code"]
    targets = [
        ("init", initializer_address, 13, initializer_bytes),
        ("once", control_address, 51, control_bytes),
    ]
    for name, target, following, encoded in targets:
        relative = "rel32Offset " + " ".join(map(str, encoded))
        lines.extend([
            f"theorem prologue_{name}_target (bias : Nat) :",
            f"    Int64.ofNat (bias+{target}) = {base}+{following}+{relative} := by",
            f"  have h : Int64.ofNat {target} = (Int64.ofNat {address})+{following}+{relative} := by decide",
            "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
            "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        ])
        reports.append("prologue_" + name + "_target")
    parameters = [
        "    (cpuStep : MachineState → Option Effects) (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)",
        "    (fsBase : BitVec 64) (caller : MachineData) (bias : Nat) (stop : Int64) (canary : UInt64)",
        f"    (resources : OpenPrologueResources cpuStep callerOwned saveOwned prepareOwned {large} fsBase caller {base} stop canary)",
        f"    (hFields : {field_binding})",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias caller.dmem)",
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)",
    ]
    post = (
        f"(fun t => t.cpu.pc={base}+51 ∧\n"
        f"        OpenEntryReady callerOwned {large} fsBase caller {initializer} {control} stop canary t.cpu.data ∧\n"
        "        t.world=world)"
    )
    lines.extend([
        "theorem prologue_complete_loaded {World : Type}",
        *parameters,
        "    : Eventually (worldWithCpu cpuStep external)",
        f"      {post} ⟨⟨caller,{base}⟩,world⟩ := by",
        f"  apply prologue_from_elf image {list(b'mochi_mmap_open')} {hint['symtab']} {hint['symbol']} {hint['load']} {placement} bias",
        f"    mochi_mmap_open_placement cpuStep callerOwned saveOwned prepareOwned {large} fsBase caller",
        f"    {base} {initializer} {control} stop canary resources rfl hText prologue_count",
        "  · rcases hFields with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩",
        "    simpa only [h0,h1,h2,h3,h4,h5,h6,h7] using prologue_code",
        "  · rcases hFields with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩",
        "    simpa only [h0,h1,h2,h3] using prologue_init_target bias",
        "  · rcases hFields with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩",
        "    simpa only [h4,h5,h6,h7] using prologue_once_target bias",
        "theorem prologue_safe_loaded {World : Type}",
        *parameters,
        "    : ∀ count, safePrefix (worldWithCpu cpuStep external)",
        f"      {post} count ⟨⟨caller,{base}⟩,world⟩ := by",
        "  exact eventually_safe_prefixes (prologue_complete_loaded cpuStep callerOwned saveOwned prepareOwned",
        "    fsBase caller bias stop canary resources hFields hText external world)",
    ])
    reports.extend(["prologue_complete_loaded", "prologue_safe_loaded"])
    selector = f"(initializerScalar {initializer})"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    fetched_parameters = [
        "    (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)",
        "    (fsBase : BitVec 64) (caller : MachineData) (bias : Nat) (stop : Int64) (canary : UInt64)",
        f"    (resources : PrologueRuntimeResources callerOwned saveOwned prepareOwned {large} fsBase caller {base} stop canary)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias caller.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
    ]
    application = (
        "isExternal native callerOwned saveOwned prepareOwned fsBase caller bias stop canary "
        "resources hText hExternalCode hNativeCode"
    )
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines.extend([
        "theorem prologue_fetched_complete_loaded {World : Type}",
        *fetched_parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external)",
        f"      {post} ⟨⟨caller,{base}⟩,world⟩ := by",
        f"  apply PrologueRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {placement} bias",
        f"    {selector} isExternal native callerOwned saveOwned prepareOwned {large} fsBase caller",
        f"    {base} stop canary resources {byte_arguments} {initializer} {control}",
        "    (by decide) mochi_mmap_open_placement rfl hText prologue_count prologue_code",
        "    (prologue_init_target bias) (prologue_once_target bias) _ hExternalCode hNativeCode external world",
        "  intro index hIndex",
        "  have h := constructor_scalar_excluded bias index (by omega)",
        "  simpa only [Int64.ofNat_add, Int64.add_assoc] using h",
        "theorem prologue_fetched_safe_loaded {World : Type}",
        *fetched_parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external)",
        f"      {post} count ⟨⟨caller,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (prologue_fetched_complete_loaded {application} external world)",
        "theorem prologue_fetched_witness_loaded",
        *fetched_parameters,
        "    : ∃ final : MachineState,",
        f"      final.pc={base}+51 ∧",
        f"      OpenEntryReady callerOwned {large} fsBase caller {initializer} {control} stop canary final.data := by",
        f"  have hComplete := prologue_fetched_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        "  obtain ⟨final,hPC,hReady,_⟩ := eventually_world_witness",
        f"    {cpu} (fun (_ : WorldState Unit) _ => False)",
        "    (by intro s post h; exact False.elim h) _ _ hComplete",
        "  exact ⟨final.cpu,hPC,hReady⟩",
    ])
    reports.extend([
        "prologue_fetched_complete_loaded", "prologue_fetched_safe_loaded", "prologue_fetched_witness_loaded",
    ])
    return lines, reports


def mmap_certificate_lines(data, hints):
    """Propose the mmap instruction window and emit its checked execution results."""
    hint = hints["mochi_mmap_open"]
    placement = hint["placement"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = placement
    body = data[file_offset:file_offset + size]
    arguments = bytes([
        0x45, 0x31, 0xc9, 0x31, 0xff, 0x41, 0x89, 0xd8,
        0xb9, 1, 0, 0, 0, 0xba, 1, 0, 0, 0, 0x4c, 0x89, 0xe6,
    ])
    if body.count(arguments) != 1:
        raise ValueError("expected one mmap argument instruction window")
    args_offset = body.index(arguments)
    if args_offset + 36 > len(body) or body[args_offset + 21] != 0xe8:
        raise ValueError("incomplete mmap CALL and result window")
    if body[20] not in (0xa8, 0xb8):
        raise ValueError("unsupported constructor frame in the mmap result block")
    large = "true" if body[20] == 0xb8 else "false"
    encoded = list(body[args_offset + 22:args_offset + 26])
    target = address + args_offset + 26 + struct.unpack("<i", bytes(encoded))[0]
    base = f"(Int64.ofNat (bias+{address}+{args_offset}))"
    entry = f"(Int64.ofNat (bias+{target}))"
    record = "⟨" + ",".join(map(str, placement)) + "⟩"
    byte_arguments = " ".join(map(str, encoded))
    call_bytes = ",".join(map(str, encoded))
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem mmap_span : {args_offset}+36 ≤ {size} := by decide",
        f"theorem mmap_args_code : image.slice ({file_offset}+{args_offset}) 21=mmapArgsBytes := by decide",
        f"theorem mmap_call_code : image.slice ({file_offset}+({args_offset}+21)) 5=[0xe8,{call_bytes}] := by decide",
        f"theorem mmap_result_code : image.slice ({file_offset}+({args_offset}+26)) 10=mmapResultBytes {large} := by decide",
        "theorem mmap_native_target (bias : Nat) :",
        f"    {entry}={base}+26+rel32Offset {byte_arguments} := by",
        f"  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{args_offset})+26+rel32Offset {byte_arguments} := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
        "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
    ]
    reports = [
        "mmap_span", "mmap_args_code", "mmap_call_code", "mmap_result_code",
        "mmap_native_target",
    ]
    parameters = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (owned : BitVec 64 → Prop) (d : MachineData) (bias : Nat) (bytes : ByteArray) (fd : UInt32)",
        f"    (resources : MmapRuntimeResources owned d {base} bytes fd)",
        f"    (hEntry : resources.entry={entry})",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ address, ShimAddress image bias address → isExternal address=false)",
        "    (hNativeCode : ∀ address, ShimAddress image bias address → native address=none)",
        "    (hExternalEntry : isExternal resources.entry=false)",
        "    (hNativeEntry : native resources.entry=some resources.runtime)",
    ]
    result_pc = (
        "(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64 "
        f"then mmapResultTarget {large} ({base}+26) else {base}+36)"
    )
    post = (
        f"(fun t => ∃ af : Bool, t.cpu.pc={result_pc} ∧\n"
        "        LibcMmapReturn owned resources.live resources.errnoAddress bytes\n"
        f"          (nearCallData (mmapArgsData d af) ({base}+26)) t.cpu ∧\n"
        "        t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧\n"
        "        t.world=world)"
    )
    application = (
        "fsBase isExternal native owned d bias bytes fd resources hEntry hText "
        "hExternalCode hNativeCode hExternalEntry hNativeEntry"
    )
    initializer_address = hints["map_init"]["placement"][1]
    selector = f"(initializerScalar (Int64.ofNat (bias+{initializer_address})))"
    engines = [
        ("mmap", "(constructorCpu fsBase isExternal native)", "from_elf", "", ""),
        ("mmap_shim", f"(shimCpu fsBase {selector} isExternal native)",
         "shim_from_elf", selector + " ", "_ "),
    ]
    for prefix, cpu, refinement, scalar_argument, scalar_premise in engines:
        lines.extend([
            f"theorem {prefix}_complete_loaded {{World : Type}}",
            *parameters,
            "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
            f"    Eventually (worldWithCpu {cpu} external)",
            f"      {post} ⟨⟨d,{base}⟩,world⟩ := by",
            f"  apply MmapRuntimeResources.{refinement} image {list(b'mochi_mmap_open')} {indexes} {record} bias {args_offset}",
            f"    fsBase {scalar_argument}isExternal native owned {large} d {base} bytes fd resources {byte_arguments}",
            "    (by decide) mochi_mmap_open_placement hText rfl mmap_span mmap_args_code mmap_call_code mmap_result_code",
            f"    _ hExternalCode hNativeCode {scalar_premise}hExternalEntry hNativeEntry external world",
        ])
        if scalar_argument:
            lines.extend([
                "  · simpa only [hEntry] using mmap_native_target bias",
                "  · intro offset hOffset",
                f"    have h := constructor_scalar_excluded bias ({args_offset}+offset) (by omega)",
                "    simpa only [Int64.ofNat_add, Int64.add_assoc] using h",
            ])
        else:
            lines.append("  simpa only [hEntry] using mmap_native_target bias")
        lines.extend([
            f"theorem {prefix}_safe_loaded {{World : Type}}",
            *parameters,
            "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
            f"    ∀ count, safePrefix (worldWithCpu {cpu} external)",
            f"      {post} count ⟨⟨d,{base}⟩,world⟩ := by",
            f"  exact eventually_safe_prefixes ({prefix}_complete_loaded {application} external world)",
            f"theorem {prefix}_witness_loaded",
            *parameters,
            "    : ∃ final : MachineState, ∃ af : Bool,",
            f"      final.pc={result_pc.replace('t.cpu', 'final')} ∧",
            "      LibcMmapReturn owned resources.live resources.errnoAddress bytes",
            f"        (nearCallData (mmapArgsData d af) ({base}+26)) final ∧",
            "      final.data.status.zf=(final.data.regs.rax.toBitVec == 0xffffffffffffffff#64) := by",
            f"  have hComplete := {prefix}_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
            "  obtain ⟨final,af,hPC,hReturn,hZF,_⟩ := eventually_world_witness",
            f"    {cpu} (fun (_ : WorldState Unit) _ => False)",
            "    (by intro s post h; exact False.elim h) _ _ hComplete",
            "  exact ⟨final.cpu,af,hPC,hReturn,hZF⟩",
        ])
        reports.extend([prefix + "_complete_loaded", prefix + "_safe_loaded", prefix + "_witness_loaded"])
    return lines, reports


def once_certificate_lines(data, hints, globals_found):
    """Check the once CALL and execute either native outcome around the fetched callback."""
    open_hint = hints["mochi_mmap_open"]
    init_hint = hints["map_init"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = open_hint["placement"]
    init_offset, init_address, *_ = init_hint["placement"]
    call_offset = 51
    call_code = data[file_offset + call_offset:file_offset + call_offset + 5]
    if len(call_code) != 5 or call_code[0] != 0xe8:
        raise ValueError("unsupported pthread_once call window")
    encoded = list(call_code[1:])
    target = address + call_offset + 5 + struct.unpack("<i", bytes(encoded))[0]
    init_code = data[init_offset:init_offset + 39]
    init_bytes = list(init_code[11:15] + init_code[18:22] + init_code[23:27] + init_code[30:34])
    registration_address = init_address + 27 + struct.unpack_from("<i", init_code, 23)[0]
    init = f"(Int64.ofNat (bias+{init_address}))"
    call = f"(Int64.ofNat (bias+{address}+{call_offset}))"
    entry = f"(Int64.ofNat (bias+{target}))"
    foreach = f"(Int64.ofNat (bias+{hints['map_foreach']['placement'][1]}))"
    finalizer = f"(Int64.ofNat (bias+{hints['map_finalize']['placement'][1]}))"
    registration = f"(Int64.ofNat (bias+{registration_address}))"
    slot = f"(Int64.ofNat (bias+{globals_found['map_class']['placement'][0]}))"
    selector = f"(initializerScalar {init})"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    byte_arguments = " ".join(map(str, encoded))
    all_bytes = " ".join(map(str, encoded + init_bytes))
    open_record = "⟨" + ",".join(map(str, open_hint["placement"])) + "⟩"
    init_record = "⟨" + ",".join(map(str, init_hint["placement"])) + "⟩"
    open_indexes = f"{open_hint['symtab']} {open_hint['symbol']} {open_hint['load']}"
    init_indexes = f"{init_hint['symtab']} {init_hint['symbol']} {init_hint['load']}"
    lines = [
        f"theorem once_span : {call_offset}+5 ≤ {size} := by decide",
        f"theorem once_code : image.slice ({file_offset}+{call_offset}) 5=[0xe8,{','.join(map(str, encoded))}] := by decide",
        "theorem once_native_target (bias : Nat) :",
        f"    {entry}={call}+5+rel32Offset {byte_arguments} := by",
        f"  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{call_offset})+5+rel32Offset {byte_arguments} := by decide",
        "  simpa only [Int64.ofNat_add, Int64.add_assoc] using",
        "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
    ]
    reports = ["once_span", "once_code", "once_native_target"]
    parameters = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)",
        "    (owned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)",
        "    (runtime onceRuntime : MachineState → Effects) (d : MachineData) (bias : Nat) (callbackReturn : Int64)",
        "    (live : MachineData → UInt64 → Prop)",
        f"    (resources : OnceRuntimeResources {cpu}",
        f"      external world owned preserved preResources available runtime d {call} {entry}",
        f"      {init} {foreach} {finalizer} {registration} {slot} callbackReturn live (ShimAddress image bias))",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hCallbackText : ∀ e, resources.ready e →",
        f"      TextLoaded image {init_hint['placement'][4]} {init_hint['placement'][5]} {init_hint['placement'][6]} bias e.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        f"    (hRegisterExternal : isExternal {registration}=false)",
        f"    (hRegisterNative : native {registration}=some runtime)",
        f"    (hOnceNative : native {entry}=some onceRuntime)",
    ]
    post = (
        f"(fun final => final.cpu.pc={call}+5 ∧\n"
        f"        OnceNativeReturn owned d {slot} {foreach} {finalizer} live final.cpu ∧ final.world=world)"
    )
    application = (
        "fsBase isExternal native external world owned preserved preResources available runtime onceRuntime d bias "
        "callbackReturn live resources hText hCallbackText hExternalCode hNativeCode hRegisterExternal hRegisterNative hOnceNative"
    )
    lines.extend([
        "theorem once_fetched_complete_loaded {World : Type}",
        *parameters,
        f"    : Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{call}⟩,world⟩ := by",
        "  apply OnceRuntimeResources.from_elf image bias",
        f"    {open_indexes} {open_record} {init_indexes} {init_record} {call_offset}",
        f"    fsBase {selector} isExternal native external world owned preserved preResources available runtime d {call} {entry}",
        f"    {init} {foreach} {finalizer} {registration} {slot} callbackReturn live resources {all_bytes}",
        "    mochi_mmap_open_placement map_init_placement rfl rfl hText hCallbackText once_span init_count once_code init_code",
        "    (once_native_target bias) (init_foreach_target bias) (init_finalizer_target bias)",
        "    (init_registration_target bias) (init_class_target bias)",
        "    (initializer_scalar_selected bias) (constructor_scalar_excluded bias 51 (by decide))",
        "    hExternalCode hNativeCode hRegisterExternal hRegisterNative onceRuntime hOnceNative",
        "theorem once_fetched_safe_loaded {World : Type}",
        *parameters,
        f"    : ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{call}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (once_fetched_complete_loaded {application})",
        "theorem once_fetched_witness_loaded {World : Type}",
        *parameters,
        "    (hExternal : ∀ s post, external s post → ∃ t, post t) :",
        "    ∃ final : MachineState,",
        f"      final.pc={call}+5 ∧ OnceNativeReturn owned d {slot} {foreach} {finalizer} live final := by",
        f"  have hComplete := once_fetched_complete_loaded {application}",
        f"  obtain ⟨final,hPC,hReturn,_⟩ := eventually_world_witness {cpu} external hExternal _ _ hComplete",
        "  exact ⟨final.cpu,hPC,hReturn⟩",
    ])
    reports.extend(["once_fetched_complete_loaded", "once_fetched_safe_loaded", "once_fetched_witness_loaded"])
    return lines, reports


def entry_certificate_lines(data, hints, globals_found):
    """Compose checked entry instructions with either fetched once outcome."""
    open_hint = hints["mochi_mmap_open"]
    init_hint = hints["map_init"]
    file_offset, address, _, _, text_offset, text_address, text_size, *_ = open_hint["placement"]
    init_offset, init_address, *_ = init_hint["placement"]
    body = data[file_offset:file_offset + open_hint["placement"][2]]
    large = "true" if body[20] == 0xb8 else "false"
    prologue_bytes = list(body[9:13] + body[47:51])
    call_bytes = list(body[52:56])
    once_address = address + 56 + struct.unpack("<i", bytes(call_bytes))[0]
    init_code = data[init_offset:init_offset + 39]
    init_bytes = list(init_code[11:15] + init_code[18:22] + init_code[23:27] + init_code[30:34])
    registration_address = init_address + 27 + struct.unpack_from("<i", init_code, 23)[0]
    base = f"(Int64.ofNat (bias+{address}))"
    initializer = f"(Int64.ofNat (bias+{init_address}))"
    once = f"(Int64.ofNat (bias+{once_address}))"
    control = f"(Int64.ofNat (bias+{globals_found['map_once']['placement'][0]}))"
    foreach = f"(Int64.ofNat (bias+{hints['map_foreach']['placement'][1]}))"
    finalizer = f"(Int64.ofNat (bias+{hints['map_finalize']['placement'][1]}))"
    registration = f"(Int64.ofNat (bias+{registration_address}))"
    slot = f"(Int64.ofNat (bias+{globals_found['map_class']['placement'][0]}))"
    open_record = "⟨" + ",".join(map(str, open_hint["placement"])) + "⟩"
    init_record = "⟨" + ",".join(map(str, init_hint["placement"])) + "⟩"
    open_indexes = f"{open_hint['symtab']} {open_hint['symbol']} {open_hint['load']}"
    init_indexes = f"{init_hint['symtab']} {init_hint['symbol']} {init_hint['load']}"
    encoded = " ".join(map(str, prologue_bytes + call_bytes + init_bytes))
    cpu = f"(shimCpu fsBase (initializerScalar {initializer}) isExternal native)"
    ready = f"OpenEntryReady owned {large} fsBase caller {initializer} {control} stop canary"
    parameters = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)",
        "    (owned saveOwned prepareOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)",
        "    (runtime onceRuntime : MachineState → Effects) (caller : MachineData) (bias : Nat)",
        "    (callbackReturn stop : Int64) (canary : UInt64) (live : MachineData → UInt64 → Prop)",
        f"    (prologue : PrologueRuntimeResources owned saveOwned prepareOwned {large} fsBase caller {base} stop canary)",
        f"    (once : ∀ e, {ready} e → OnceRuntimeResources {cpu}",
        f"      external world owned preserved preResources available runtime e ({base}+51) {once}",
        f"      {initializer} {foreach} {finalizer} {registration} {slot} callbackReturn live (ShimAddress image bias))",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias caller.dmem)",
        f"    (hTextOwned : ∀ index, index < {text_size} → owned (BitVec.ofNat 64 (bias+{text_address}+index)))",
        f"    (hCallbackText : ∀ e (hReady : {ready} e),",
        "      ∀ callback, (once e hReady).ready callback →",
        f"      TextLoaded image {init_hint['placement'][4]} {init_hint['placement'][5]} {init_hint['placement'][6]} bias callback.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        f"    (hRegisterExternal : isExternal {registration}=false)",
        f"    (hRegisterNative : native {registration}=some runtime)",
        f"    (hOnceNative : native {once}=some onceRuntime)",
    ]
    post = (
        f"(fun final => ∃ saved : MachineData, {ready} saved ∧\n"
        f"        final.cpu.pc=({base}+51)+5 ∧\n"
        f"        OnceNativeReturn owned saved {slot} {foreach} {finalizer} live final.cpu ∧ final.world=world)"
    )
    application = (
        "fsBase isExternal native external world owned saveOwned prepareOwned preserved preResources available "
        "runtime onceRuntime caller bias callbackReturn stop canary live prologue once hText hTextOwned hCallbackText "
        "hExternalCode hNativeCode hRegisterExternal hRegisterNative hOnceNative"
    )
    lines = [
        "theorem entry_fetched_complete_loaded {World : Type}",
        *parameters,
        f"    : Eventually (worldWithCpu {cpu} external) {post} ⟨⟨caller,{base}⟩,world⟩ := by",
        f"  apply constructor_entry_from_elf image bias {open_indexes} {open_record} {init_indexes} {init_record}",
        "    fsBase isExternal native external world owned saveOwned prepareOwned preserved preResources",
        f"    available runtime onceRuntime caller {large} {base} {initializer} {control} {once}",
        f"    {foreach} {finalizer} {registration} {slot} callbackReturn stop canary live prologue once {encoded}",
        "    mochi_mmap_open_placement map_init_placement rfl rfl hText hTextOwned hCallbackText once_span init_count",
        "    prologue_code once_code init_code (prologue_init_target bias) (prologue_once_target bias) _",
        "    (init_foreach_target bias) (init_finalizer_target bias) (init_registration_target bias) (init_class_target bias)",
        "    decoder_ranges_order decoder_ranges_bound hExternalCode hNativeCode hRegisterExternal hRegisterNative hOnceNative",
        "  simpa only [Int64.ofNat_add, show (Int64.ofNat 51 : Int64)=51 by rfl] using once_native_target bias",
        "theorem entry_fetched_safe_loaded {World : Type}",
        *parameters,
        f"    : ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨caller,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (entry_fetched_complete_loaded {application})",
        "theorem entry_fetched_witness_loaded {World : Type}",
        *parameters,
        "    (hInhabited : ∀ state post, external state post → ∃ next, post next) :",
        f"    ∃ final : WorldState World, {post} final := by",
        f"  exact eventually_world_witness {cpu} external hInhabited _ _",
        f"    (entry_fetched_complete_loaded {application})",
    ]
    reports = ["entry_fetched_complete_loaded", "entry_fetched_safe_loaded", "entry_fetched_witness_loaded"]
    return lines, reports


def open_retry_certificate_lines(data, hints):
    """Check the contiguous open/EINTR loop and its concrete fetched execution."""
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset + size]
    is_large = body[20] == 0xb8
    large = "true" if is_large else "false"
    arguments = bytes([0xbe, 0, 0, 8, 0] + ([0x48, 0x8d, 0x7d, 0x20] if is_large else [0x4c, 0x89, 0xe7]) + [0x31, 0xc0])
    if body.count(arguments) != 1:
        raise ValueError("expected one open argument window")
    loop_offset = body.index(arguments)
    call_offset = loop_offset + len(arguments)
    query_offset = call_offset + 11
    decision_offset = query_offset + 5
    encoded = list(body[call_offset + 1:call_offset + 5])
    query_bytes = list(body[query_offset + 1:query_offset + 5])
    error_bytes = list(body[decision_offset + 7:decision_offset + 11])
    values = encoded + query_bytes + error_bytes
    byte_arguments = " ".join(map(str, values))
    length = 44 if is_large else 43
    entry_address = address + call_offset + 5 + struct.unpack("<i", bytes(encoded))[0]
    query_address = address + query_offset + 5 + struct.unpack("<i", bytes(query_bytes))[0]
    init_address = hints["map_init"]["placement"][1]
    base = f"(Int64.ofNat (bias+{address}+{loop_offset}))"
    call = f"(Int64.ofNat (bias+{address}+{call_offset}))"
    entry = f"(Int64.ofNat (bias+{entry_address}))"
    query = f"(Int64.ofNat (bias+{query_address}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu resources.fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem open_loop_count : {loop_offset}+{length} ≤ {size} := by decide",
        f"theorem open_loop_code : image.slice ({file_offset}+{loop_offset}) {length}=openLoopBytes {large} {byte_arguments} := by decide",
    ]
    reports = ["open_loop_count", "open_loop_code"]
    for name, target, following, raw in [
        ("entry", entry_address, "5", encoded),
        ("query", query_address, "11+5", query_bytes),
    ]:
        raw_arguments = " ".join(map(str, raw))
        lines.extend([
            f"theorem open_loop_{name}_target (bias : Nat) :",
            f"    Int64.ofNat (bias+{target})={call}+{following}+rel32Offset {raw_arguments} := by",
            f"  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{call_offset})+{following}+rel32Offset {raw_arguments} := by decide",
            "  simpa only [Int64.ofNat_add, Int64.add_assoc] using",
            "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        ])
        reports.append("open_loop_" + name + "_target")
    field_binding = (
        f"resources.large={large} ∧ resources.pc={base} ∧ resources.callPC={call} ∧ "
        f"resources.entry={entry} ∧ resources.queryEntry={query}"
    )
    parameters = [
        "    (bias : Nat) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (resources : OpenRetryRuntimeResources)",
        f"    (hFields : {field_binding})",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias resources.initial.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (hOpenExternal : isExternal resources.entry=true)",
        "    (hQueryExternal : isExternal resources.queryEntry=false)",
        "    (hQueryNative : native resources.queryEntry=some resources.queryRuntime)",
    ]
    application = (
        "bias isExternal native resources hFields hText hExternalCode hNativeCode "
        "hOpenExternal hQueryExternal hQueryNative"
    )
    lines.extend([
        "noncomputable def open_loop_context",
        *parameters,
        "    : OpenRetryContext := by",
        "  rcases hFields with ⟨hLarge,hPC,hCall,hEntry,hQuery⟩",
        f"  apply OpenRetryRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {loop_offset}",
        f"    {selector} isExternal native resources {byte_arguments}",
        "    (by decide) mochi_mmap_open_placement hPC hText",
        "    _ _ _ _ _ _ hExternalCode hNativeCode hOpenExternal hQueryExternal hQueryNative",
        "  · simpa [hLarge] using open_loop_count",
        "  · simpa [hLarge] using open_loop_code",
        f"  · have h : Int64.ofNat ({address}+{call_offset})=Int64.ofNat ({address}+{loop_offset})+.ofNat {len(arguments)} := by decide",
        "    simpa [hCall,hPC,hLarge,Int64.ofNat_add,Int64.add_assoc] using",
        "      congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        "  · simpa only [hEntry,hCall] using open_loop_entry_target bias",
        "  · simpa only [hQuery,hCall] using open_loop_query_target bias",
        "  · intro offset hOffset",
        f"    have hSmall : offset < {length} := by simpa [hLarge] using hOffset",
        f"    have h := constructor_scalar_excluded bias ({loop_offset}+offset) (by omega)",
        "    simpa only [hPC,Int64.ofNat_add,Int64.add_assoc] using h",
    ])
    reports.append("open_loop_context")
    context = f"open_loop_context {application}"
    lines.extend([
        "theorem open_retry_complete_loaded",
        *parameters,
        "    (n : Nat) (hLive : resources.live resources.initial) (hPrefix : resources.stream.InterruptedPrefix n) :",
        f"    let ctx := {context}",
        f"    Eventually (worldWithCpu {cpu} (libcOpenExternal resources.runtime))",
        "      (fun final => ctx.Result n final ∧ (resources.stream.skip n).current ≠ .interrupted)",
        "      ⟨⟨resources.initial,resources.pc⟩,resources.stream⟩ := by",
        f"  let ctx := {context}",
        "  exact ctx.complete n hLive hPrefix",
        "theorem open_retry_safe_loaded",
        *parameters,
        "    (hLive : resources.live resources.initial) :",
        f"    let ctx := {context}",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} (libcOpenExternal resources.runtime)) ctx.Finished count",
        "      ⟨⟨resources.initial,resources.pc⟩,resources.stream⟩ := by",
        f"  let ctx := {context}",
        "  exact ctx.initial_safe hLive",
        "theorem open_retry_witness_loaded",
        *parameters,
        "    (n : Nat) (hLive : resources.live resources.initial) (hPrefix : resources.stream.InterruptedPrefix n) :",
        f"    let ctx := {context}",
        "    ∃ final : WorldState LinuxOpenStream, ctx.Result n final ∧ (resources.stream.skip n).current ≠ .interrupted := by",
        f"  let ctx := {context}",
        "  exact eventually_world_witness ctx.cpuStep ctx.external",
        "    (libcOpenExternal_witness resources.runtime) _ _ (ctx.complete n hLive hPrefix)",
    ])
    reports.extend(["open_retry_complete_loaded", "open_retry_safe_loaded", "open_retry_witness_loaded"])
    return lines, reports


def open_initial_certificate_lines(data, hints):
    """Check post-once argument preparation and the live Lean string-tag branch."""
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    is_large = data[file_offset + 20] == 0xb8
    large = "true" if is_large else "false"
    initial_offset = 56
    tag_offset = 46 if is_large else 45
    count = 52 if is_large else 51
    initial_count = 2 if is_large else 6
    init_address = hints["map_init"]["placement"][1]
    base = f"(Int64.ofNat (bias+{address}+{initial_offset}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem open_initial_count : {initial_offset}+{count} ≤ {size} := by decide",
        f"theorem open_initial_code : image.slice ({file_offset}+{initial_offset}) {initial_count}=openInitialBytes {large} := by decide",
        f"theorem open_initial_tag_code : image.slice ({file_offset}+({initial_offset}+{tag_offset})) 6=openTagBytes {large} := by decide",
    ]
    reports = ["open_initial_count", "open_initial_code", "open_initial_tag_code"]
    parameters = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (d : MachineData) (bias : Nat)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (hStringTag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1=some 249)",
    ]
    post = (
        f"(fun final => final.cpu.pc={base}+8 ∧\n"
        f"        final.cpu.data={{openInitialData {large} d with status := ⟨false,true,false,true,false,false⟩}} ∧\n"
        "        final.world=world)"
    )
    application = "fsBase isExternal native d bias hText hExternalCode hNativeCode hStringTag"
    lines.extend([
        "theorem open_initial_complete_loaded {World : Type}",
        *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by",
        f"  have hMode (offset : Nat) (hOffset : offset < {count}) : {selector} ({base}+.ofNat offset)=false := by",
        f"    have h := constructor_scalar_excluded bias ({initial_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
        f"  let inputs := OpenInitialInputs.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {initial_offset}",
        f"    {large} fsBase {selector} isExternal native d {base}",
        "    (by decide) mochi_mmap_open_placement rfl hText open_initial_count open_initial_code open_initial_tag_code",
        "    hMode hExternalCode hNativeCode hStringTag",
        f"  exact inputs.start {cpu} {large} fsBase d {base} external world",
        "theorem open_initial_safe_loaded {World : Type}",
        *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (open_initial_complete_loaded {application} external world)",
        "theorem open_initial_witness_loaded",
        *parameters,
        "    : ∃ final : MachineState,",
        f"      final.pc={base}+8 ∧ final.data={{openInitialData {large} d with status := ⟨false,true,false,true,false,false⟩}} := by",
        f"  have hComplete := open_initial_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        f"  obtain ⟨final,hPC,hData,_⟩ := eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
        "  exact ⟨final.cpu,hPC,hData⟩",
    ])
    reports.extend(["open_initial_complete_loaded", "open_initial_safe_loaded", "open_initial_witness_loaded"])
    return lines, reports


def stat_certificate_lines(data, hints):
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset + size]
    is_large = body[20] == 0xb8
    large = "true" if is_large else "false"
    preparation = bytes.fromhex("488d74241089c7" if is_large else "4889e689c7")
    assert body.count(preparation) == 1
    prepare_offset = body.index(preparation)
    call_offset = prepare_offset + len(preparation)
    assert body[call_offset] == 0xe8
    encoded = list(body[call_offset + 1:call_offset + 5])
    byte_arguments = " ".join(map(str, encoded))
    entry_address = address + call_offset + 5 + struct.unpack("<i", bytes(encoded))[0]
    init_address = hints["map_init"]["placement"][1]
    prepare = f"(Int64.ofNat (bias+{address}+{prepare_offset}))"
    call = f"(Int64.ofNat (bias+{address}+{call_offset}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem stat_prepare_count : {prepare_offset}+{len(preparation)} ≤ {size} := by decide",
        f"theorem stat_prepare_code : image.slice ({file_offset}+{prepare_offset}) {len(preparation)}=statPrepareBytes {large} := by decide",
        f"theorem stat_call_count : {call_offset}+13 ≤ {size} := by decide",
        f"theorem stat_call_code : image.slice ({file_offset}+{call_offset}) 5=[232,{','.join(map(str,encoded))}] := by decide",
        f"theorem stat_result_code : image.slice ({file_offset}+({call_offset}+5)) 8=statResultBytes {large} := by decide",
        "theorem stat_native_target (bias : Nat) :",
        f"    Int64.ofNat (bias+{entry_address})={call}+5+rel32Offset {byte_arguments} := by",
        f"  have h : Int64.ofNat {entry_address}=Int64.ofNat ({address}+{call_offset})+5+rel32Offset {byte_arguments} := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
        "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
    ]
    reports = ["stat_prepare_count", "stat_prepare_code", "stat_call_count", "stat_call_code", "stat_result_code", "stat_native_target"]
    common = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (d : MachineData) (bias : Nat)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
    ]
    common_args = "fsBase isExternal native d bias hText hExternalCode hNativeCode"
    preparation_post = (
        f"(fun final => final.cpu.pc={prepare}+.ofNat {len(preparation)} ∧\n"
        f"        final.cpu.data=statPreparedData {large} d ∧ final.world=world)"
    )
    lines.extend([
        "theorem stat_prepare_complete_loaded {World : Type}", *common,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {preparation_post} ⟨⟨d,{prepare}⟩,world⟩ := by",
        f"  have hMode (offset : Nat) (hOffset : offset < {len(preparation)}) : {selector} ({prepare}+.ofNat offset)=false := by",
        f"    have h := constructor_scalar_excluded bias ({prepare_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
        f"  let inputs := StatPrepareInputs.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {prepare_offset}",
        f"    {large} fsBase {selector} isExternal native d {prepare}",
        "    (by decide) mochi_mmap_open_placement rfl hText stat_prepare_count stat_prepare_code",
        "    hMode hExternalCode hNativeCode",
        f"  exact inputs.prepare {cpu} {large} fsBase d {prepare} external world",
        "theorem stat_prepare_safe_loaded {World : Type}", *common,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {preparation_post} count ⟨⟨d,{prepare}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (stat_prepare_complete_loaded {common_args} external world)",
        "theorem stat_prepare_witness_loaded", *common,
        f"    : ∃ final : MachineState, final.pc={prepare}+.ofNat {len(preparation)} ∧ final.data=statPreparedData {large} d := by",
        f"  have hComplete := stat_prepare_complete_loaded (World := Unit) {common_args} (fun _ _ => False) ()",
        f"  obtain ⟨final,hPC,hData,_⟩ := eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
        "  exact ⟨final.cpu,hPC,hData⟩",
    ])
    reports.extend(["stat_prepare_complete_loaded", "stat_prepare_safe_loaded", "stat_prepare_witness_loaded"])
    parameters = common + [
        "    (owned : BitVec 64 → Prop) (size : UInt64) (fd : UInt32)",
        f"    (resources : FstatRuntimeResources owned d {call} size fd)",
        f"    (hEntry : resources.entry=Int64.ofNat (bias+{entry_address}))",
        "    (hEntryExternal : isExternal resources.entry=false)",
        "    (hEntryNative : native resources.entry=some resources.runtime)",
    ]
    application = common_args+" owned size fd resources hEntry hEntryExternal hEntryNative"
    lines.extend([
        "noncomputable def stat_call_inputs", *parameters,
        f"    : FstatWorldInputs {cpu} owned {large} fsBase d {call} size fd := by",
        f"  apply FstatRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {call_offset}",
        f"    fsBase {selector} isExternal native owned {large} d {call} size fd resources {byte_arguments}",
        "    (by decide) mochi_mmap_open_placement rfl hText stat_call_count stat_call_code stat_result_code",
        "    _ _ hExternalCode hNativeCode hEntryExternal hEntryNative",
        "  · simpa only [hEntry] using stat_native_target bias",
        "  · intro offset hOffset",
        f"    have h := constructor_scalar_excluded bias ({call_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
    ])
    reports.append("stat_call_inputs")
    core = (
        "∃ e af, final.cpu.data=statDecisionData e af ∧\n"
        f"        final.cpu.pc=(if e.regs.rax.toBitVec.take 32 == 0#32 then ({call}+5)+8 else statResultTarget {large} ({call}+5)) ∧\n"
        f"        FstatReturn owned resources.live resources.errnoAddress size (nearCallData d ({call}+5)) ⟨e,{call}+5⟩ ∧\n"
        "        (∀ p, owned p → e.dmem.get? p=d.dmem.get? p) ∧ final.world=world"
    )
    post = "(fun final => "+core+")"
    lines.extend([
        "theorem stat_call_complete_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{call}⟩,world⟩ := by",
        f"  let inputs := stat_call_inputs {application}",
        f"  exact inputs.classify {cpu} owned {large} fsBase d {call} size fd external world",
        "theorem stat_call_safe_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{call}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (stat_call_complete_loaded {application} external world)",
    ])
    lines.extend([
        "theorem stat_call_witness_loaded", *parameters,
        f"    : ∃ final : WorldState Unit, {core.replace('final.world=world', 'final.world=()')} := by",
        f"  have hComplete := stat_call_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        f"  exact eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
    ])
    reports.extend(["stat_call_complete_loaded", "stat_call_safe_loaded", "stat_call_witness_loaded"])
    return lines, reports


def malloc_certificate_lines(data, hints):
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset + size]
    is_large = body[20] == 0xb8
    large = "true" if is_large else "false"
    arguments = bytes.fromhex("bf20000000")
    assert body.count(arguments) == 1
    args_offset = body.index(arguments)
    call_offset = args_offset + 5
    assert body[call_offset] == 0xe8
    encoded = list(body[call_offset + 1:call_offset + 5])
    byte_arguments = " ".join(map(str, encoded))
    entry_address = address + call_offset + 5 + struct.unpack("<i", bytes(encoded))[0]
    init_address = hints["map_init"]["placement"][1]
    base = f"(Int64.ofNat (bias+{address}+{args_offset}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem malloc_block_count : {args_offset}+22 ≤ {size} := by decide",
        f"theorem malloc_args_code : image.slice ({file_offset}+{args_offset}) 5=mallocArgsBytes := by decide",
        f"theorem malloc_call_code : image.slice ({file_offset}+({args_offset}+5)) 5=[232,{','.join(map(str,encoded))}] := by decide",
        f"theorem malloc_result_code : image.slice ({file_offset}+({args_offset}+10)) 12=mallocResultBytes {large} := by decide",
        "theorem malloc_native_target (bias : Nat) :",
        f"    Int64.ofNat (bias+{entry_address})=({base}+5)+5+rel32Offset {byte_arguments} := by",
        f"  have h : Int64.ofNat {entry_address}=(Int64.ofNat ({address}+{args_offset})+5)+5+rel32Offset {byte_arguments} := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
        "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
    ]
    reports = ["malloc_block_count", "malloc_args_code", "malloc_call_code", "malloc_result_code", "malloc_native_target"]
    parameters = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (d : MachineData) (bias : Nat)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (owned : BitVec 64 → Prop)",
        f"    (resources : MallocRuntimeResources owned d {base})",
        f"    (hEntry : resources.entry=Int64.ofNat (bias+{entry_address}))",
        "    (hEntryExternal : isExternal resources.entry=false)",
        "    (hEntryNative : native resources.entry=some resources.runtime)",
    ]
    application = "fsBase isExternal native d bias hText hExternalCode hNativeCode owned resources hEntry hEntryExternal hEntryNative"
    lines.extend([
        "noncomputable def malloc_block_inputs", *parameters,
        f"    : MallocWorldInputs {cpu} owned {large} fsBase d {base} := by",
        f"  apply MallocRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {args_offset}",
        f"    fsBase {selector} isExternal native owned {large} d {base} resources {byte_arguments}",
        "    (by decide) mochi_mmap_open_placement rfl hText malloc_block_count malloc_args_code malloc_call_code malloc_result_code",
        "    _ _ hExternalCode hNativeCode hEntryExternal hEntryNative",
        "  · simpa only [hEntry] using malloc_native_target bias",
        "  · intro offset hOffset",
        f"    have h := constructor_scalar_excluded bias ({args_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
    ])
    reports.append("malloc_block_inputs")
    core = (
        "∃ e af, final.cpu.data=mallocDecisionData e af ∧\n"
        f"        final.cpu.pc=(if e.regs.rax.toBitVec == 0#64 then mallocResultTarget {large} (({base}+5)+5) else (({base}+5)+5)+12) ∧\n"
        f"        MallocReturn owned resources.live (nearCallData {{d with regs := {{d.regs with rdi := 32}}}} (({base}+5)+5)) ⟨e,({base}+5)+5⟩ ∧\n"
        "        (∀ p, owned p → e.dmem.get? p=d.dmem.get? p) ∧ final.world=world"
    )
    post = "(fun final => "+core+")"
    lines.extend([
        "theorem malloc_block_complete_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by",
        f"  let inputs := malloc_block_inputs {application}",
        f"  exact inputs.classify {cpu} owned {large} fsBase d {base} external world",
        "theorem malloc_block_safe_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (malloc_block_complete_loaded {application} external world)",
        "theorem malloc_block_witness_loaded", *parameters,
        f"    : ∃ final : WorldState Unit, {core.replace('final.world=world', 'final.world=()')} := by",
        f"  have hComplete := malloc_block_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        f"  exact eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
    ])
    reports.extend(["malloc_block_complete_loaded", "malloc_block_safe_loaded", "malloc_block_witness_loaded"])
    return lines, reports


def map_init_certificate_lines(data, hints):
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset + size]
    is_large = body[20] == 0xb8
    large = "true" if is_large else "false"
    prefix = bytes.fromhex("4c8b64244048c70000000000" if is_large else "4c8b64243048c70000000000")
    assert body.count(prefix) == 1
    offset = body.index(prefix)
    init_address = hints["map_init"]["placement"][1]
    base = f"(Int64.ofNat (bias+{address}+{offset}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem map_init_block_count : {offset}+21 ≤ {size} := by decide",
        f"theorem map_init_block_code : image.slice ({file_offset}+{offset}) 21=mapAllocInitBytes {large} := by decide",
    ]
    reports = ["map_init_block_count", "map_init_block_code"]
    parameters = [
        "    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (d : MachineData) (bias : Nat)",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (owned : BitVec 64 → Prop) (size : UInt64)",
        f"    (resources : MapInitRuntimeResources owned {large} d {base} size)",
    ]
    application = "fsBase isExternal native d bias hText hExternalCode hNativeCode owned size resources"
    lines.extend([
        "noncomputable def map_init_block_inputs", *parameters,
        f"    : MapInitInputs {cpu} owned {large} fsBase d {base} size := by",
        f"  apply MapInitRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {offset}",
        f"    fsBase {selector} isExternal native owned {large} d {base} size resources",
        "    (by decide) mochi_mmap_open_placement rfl hText map_init_block_count map_init_block_code",
        "    _ hExternalCode hNativeCode",
        "  intro index hIndex",
        f"  have h := constructor_scalar_excluded bias ({offset}+index) (by omega)",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
    ])
    reports.append("map_init_block_inputs")
    core = (
        f"final.cpu.pc=(if size.toBitVec == 0#64 then mapAllocInitTarget {large} {base} else {base}+21) ∧\n"
        "        (∃ af, final.cpu.data=mapAllocatedData d size af ∧\n"
        "          ∀ p, owned p → final.cpu.data.dmem.get? p=d.dmem.get? p) ∧ final.world=world"
    )
    post = "(fun final => "+core+")"
    lines.extend([
        "theorem map_init_block_complete_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by",
        f"  let inputs := map_init_block_inputs {application}",
        f"  exact inputs.initialize {cpu} owned {large} fsBase d {base} size external world",
        "theorem map_init_block_safe_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (map_init_block_complete_loaded {application} external world)",
        "theorem map_init_block_witness_loaded", *parameters,
        f"    : ∃ final : WorldState Unit, {core.replace('final.world=world', 'final.world=()')} := by",
        f"  have hComplete := map_init_block_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        f"  exact eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
    ])
    reports.extend(["map_init_block_complete_loaded", "map_init_block_safe_loaded", "map_init_block_witness_loaded"])
    return lines, reports


def io_certificate_lines(data, hints):
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset + size]
    is_large = body[20] == 0xb8
    large = "true" if is_large else "false"
    words = bytes.fromhex("48b9010000001000010048895808488908")
    assert body.count(words) == 1
    args_offset = body.index(words)-19
    heartbeat_offset = args_offset-5
    epilogue_relative = 19+(94 if is_large else 96)
    assert body[args_offset:args_offset+5] == bytes.fromhex("bf10000000")
    assert body[args_offset+5] == body[heartbeat_offset] == 0xe8
    allocation_bytes = list(body[args_offset+6:args_offset+10])
    heartbeat_bytes = list(body[heartbeat_offset+1:heartbeat_offset+5])
    allocation_arguments = " ".join(map(str,allocation_bytes))
    heartbeat_arguments = " ".join(map(str,heartbeat_bytes))
    allocation_address = address+args_offset+10+struct.unpack("<i",bytes(allocation_bytes))[0]
    heartbeat_address = address+heartbeat_offset+5+struct.unpack("<i",bytes(heartbeat_bytes))[0]
    init_address = hints["map_init"]["placement"][1]
    base = f"(Int64.ofNat (bias+{address}+{args_offset}))"
    heartbeat = f"(Int64.ofNat (bias+{address}+{heartbeat_offset}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem io_success_before : 5 ≤ {args_offset} := by decide",
        f"theorem io_success_count : {args_offset}+{epilogue_relative}+37 ≤ {size} := by decide",
    ]
    reports = ["io_success_before", "io_success_count"]
    for label, relative, count, code in [
        ("args",0,5,"objectAllocArgsBytes false"),
        ("call",5,5,"[232,"+','.join(map(str,allocation_bytes))+"]"),
        ("guard",10,9,"ioAllocGuardBytes "+large),
        ("words",19,17,"ioResultWordsBytes false"),
        ("jump",36,2,"ioSuccessJumpBytes "+large),
        ("epilogue",epilogue_relative,37,"openEpilogueBytes "+large),
        ("heartbeat",-5,5,"[232,"+','.join(map(str,heartbeat_bytes))+"]"),
    ]:
        lines.append(f"theorem io_success_{label}_code : image.slice ({file_offset}+{args_offset+relative}) {count}={code} := by decide")
        reports.append("io_success_"+label+"_code")
    for label, target, point, relative, following, raw in [
        ("alloc",allocation_address,base,args_offset,"5+5",allocation_arguments),
        ("heartbeat",heartbeat_address,heartbeat,heartbeat_offset,"5",heartbeat_arguments),
    ]:
        lines.extend([
            f"theorem io_success_{label}_target (bias : Nat) :",
            f"    Int64.ofNat (bias+{target})={point}+{following}+rel32Offset {raw} := by",
            f"  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{relative})+{following}+rel32Offset {raw} := by decide",
            "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
            "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        ])
        reports.append("io_success_"+label+"_target")
    parameters = [
        "    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (owned : BitVec 64 → Prop) (before d caller : MachineData) (classPointer map mapped size : UInt64)",
        "    (byte : BitVec 64 → UInt8) (stop : Int64)",
        f"    (resources : IOFinishRuntimeResources owned {large} fsBase before d caller classPointer map mapped size byte stop {heartbeat} {base})",
        f"    (hFields : resources.entry=Int64.ofNat (bias+{allocation_address}) ∧ resources.heartbeatEntry=Int64.ofNat (bias+{heartbeat_address}))",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (hStop : ¬ShimAddress image bias stop)",
        "    (hEntryExternal : isExternal resources.entry=false)",
        "    (hEntryNative : native resources.entry=some resources.runtime)",
        "    (hHeartbeatExternal : isExternal resources.heartbeatEntry=false)",
        "    (hHeartbeatNative : native resources.heartbeatEntry=some resources.heartbeatRuntime)",
    ]
    application = ("bias fsBase isExternal native owned before d caller classPointer map mapped size byte stop resources "
                   "hFields hText hExternalCode hNativeCode hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative")
    lines.extend([
        "noncomputable def io_success_inputs", *parameters,
        f"    : IOFinishInputs (optionalCpuEngine {cpu}) owned {large} fsBase before d caller classPointer map mapped size byte stop {heartbeat} := by",
        "  rcases hFields with ⟨hEntry,hHeartbeat⟩",
        f"  apply IOFinishRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {args_offset}",
        f"    {selector} isExternal native owned {large} fsBase before d caller classPointer map mapped size byte stop {heartbeat} {base}",
        f"    resources {allocation_arguments} {heartbeat_arguments} (by decide) mochi_mmap_open_placement rfl rfl",
        "    io_success_before hText io_success_count io_success_args_code io_success_call_code io_success_guard_code",
        "    io_success_words_code io_success_jump_code io_success_epilogue_code io_success_heartbeat_code",
        "    _ _ _ _ hExternalCode hNativeCode hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative",
        "  · simpa only [hEntry] using io_success_alloc_target bias",
        "  · simpa only [hHeartbeat] using io_success_heartbeat_target bias",
        "  · intro offset hOffset",
        f"    have hSmall : offset < {epilogue_relative+37} := by simpa using hOffset",
        f"    have h := constructor_scalar_excluded bias ({args_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
        f"  · simpa only [Int64.ofNat_add,Int64.add_assoc] using constructor_scalar_excluded bias {heartbeat_offset} (by decide)",
    ])
    reports.append("io_success_inputs")
    post = (
        "(fun final => final.cpu.pc=stop ∧\n"
        "        MappedIOObjectReturn owned before.dmem caller d.regs.rbx classPointer map mapped size byte final.cpu ∧ final.world=world)"
    )
    lines.extend([
        "theorem io_success_complete_loaded {World : Type}", *parameters,
        "    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)",
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{heartbeat}⟩,world⟩ := by",
        f"  let inputs := io_success_inputs {application}",
        f"  exact runsWith_optional_world {cpu} external stop _ 20 ⟨d,{heartbeat}⟩ world",
        f"    (inputs.complete (optionalCpuEngine {cpu}) owned {large} fsBase before d caller classPointer map mapped size byte stop {heartbeat} hExternal)",
        "theorem io_success_safe_loaded {World : Type}", *parameters,
        "    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)",
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{heartbeat}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (io_success_complete_loaded {application} hExternal external world)",
        "theorem io_success_witness_loaded", *parameters,
        "    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)",
        "    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧",
        "        MappedIOObjectReturn owned before.dmem caller d.regs.rbx classPointer map mapped size byte final.cpu ∧ final.world=() := by",
        f"  have hComplete := io_success_complete_loaded (World := Unit) {application} hExternal (fun _ _ => False) ()",
        f"  exact eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
    ])
    reports.extend(["io_success_complete_loaded", "io_success_safe_loaded", "io_success_witness_loaded"])
    return lines, reports


def external_certificate_lines(data, hints):
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset + size]
    if body[20] == 0xb8:
        return [], []
    arguments = bytes.fromhex("bf18000000")
    assert body.count(arguments) == 1
    args_offset = body.index(arguments)
    words = bytes.fromhex("48b9010000001000010048895808488908")
    assert body.count(words) == 1 and body.index(words)-19 == args_offset+56
    allocation_bytes = list(body[args_offset+6:args_offset+10])
    io_bytes = list(body[args_offset+62:args_offset+66])
    heartbeat_bytes = list(body[args_offset+52:args_offset+56])
    allocation_arguments = " ".join(map(str,allocation_bytes))
    io_arguments = " ".join(map(str,io_bytes))
    heartbeat_arguments = " ".join(map(str,heartbeat_bytes))
    allocation_address = address+args_offset+10+struct.unpack("<i",bytes(allocation_bytes))[0]
    io_address = address+args_offset+66+struct.unpack("<i",bytes(io_bytes))[0]
    heartbeat_address = address+args_offset+56+struct.unpack("<i",bytes(heartbeat_bytes))[0]
    init_address = hints["map_init"]["placement"][1]
    base = f"(Int64.ofNat (bias+{address}+{args_offset}))"
    io_base = f"(Int64.ofNat (bias+{address}+{args_offset+56}))"
    heartbeat = f"(Int64.ofNat (bias+{address}+{args_offset+51}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem external_block_count : {args_offset}+208 ≤ {size} := by decide",
        f"theorem external_args_code : image.slice ({file_offset}+{args_offset}) 5=objectAllocArgsBytes true := by decide",
        f"theorem external_call_code : image.slice ({file_offset}+({args_offset}+5)) 5=[232,{','.join(map(str,allocation_bytes))}] := by decide",
        f"theorem external_guard_code : image.slice ({file_offset}+({args_offset}+10)) 12=externalAllocGuardBytes false := by decide",
        f"theorem external_wrap_code : image.slice ({file_offset}+({args_offset}+22)) 29=externalVexWrapBytes := by decide",
        "theorem external_native_target (bias : Nat) :",
        f"    Int64.ofNat (bias+{allocation_address})={base}+5+5+rel32Offset {allocation_arguments} := by",
        f"  have h : Int64.ofNat {allocation_address}=Int64.ofNat ({address}+{args_offset})+5+5+rel32Offset {allocation_arguments} := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
        "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
    ]
    reports = ["external_block_count","external_args_code","external_call_code","external_guard_code","external_wrap_code","external_native_target"]
    for label, point, relative in [("io",io_base,56),("heartbeat",heartbeat,51)]:
        lines.extend([
            f"theorem external_{label}_base (bias : Nat) : {point}={base}+{relative} := by",
            f"  have h : Int64.ofNat ({address}+{args_offset+relative})=Int64.ofNat ({address}+{args_offset})+{relative} := by decide",
            "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
            "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        ])
        reports.append("external_"+label+"_base")
    parameters = [
        "    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (owned : BitVec 64 → Prop) (d caller : MachineData) (classPointer mapped size : UInt64)",
        "    (byte : BitVec 64 → UInt8) (stop : Int64)",
        f"    (resources : ExternalVexRuntimeResources owned fsBase d caller classPointer mapped size byte {base} stop)",
        f"    (hEntry : resources.entry=Int64.ofNat (bias+{allocation_address}))",
        f"    (hIOFields : ∀ e hReady, (resources.contexts e hReady).entry=Int64.ofNat (bias+{io_address}) ∧ (resources.contexts e hReady).heartbeatEntry=Int64.ofNat (bias+{heartbeat_address}))",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        f"    (hTextOwned : ∀ index, index < {text_size} → owned (BitVec.ofNat 64 (bias+{text_address}+index)))",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (hStop : ¬ShimAddress image bias stop)",
        "    (hEntryExternal : isExternal resources.entry=false)",
        "    (hEntryNative : native resources.entry=some resources.runtime)",
        "    (hIOExternal : ∀ e hReady, isExternal (resources.contexts e hReady).entry=false)",
        "    (hIONative : ∀ e hReady, native (resources.contexts e hReady).entry=some (resources.contexts e hReady).runtime)",
        "    (hIOHeartbeatExternal : ∀ e hReady, isExternal (resources.contexts e hReady).heartbeatEntry=false)",
        "    (hIOHeartbeatNative : ∀ e hReady, native (resources.contexts e hReady).heartbeatEntry=some (resources.contexts e hReady).heartbeatRuntime)",
    ]
    application = ("bias fsBase isExternal native owned d caller classPointer mapped size byte stop resources hEntry hIOFields "
                   "hText hTextOwned hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative")
    lines.extend([
        "noncomputable def external_block_inputs", *parameters,
        f"    : ExternalVexInputs (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop := by",
        f"  apply ExternalVexRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {args_offset}",
        f"    {selector} isExternal native owned fsBase d caller classPointer mapped size byte {base} stop resources",
        f"    {allocation_arguments} {io_arguments} {heartbeat_arguments} (by decide) mochi_mmap_open_placement rfl hText hTextOwned external_block_count",
        "    external_args_code external_call_code external_guard_code external_wrap_code",
        "    io_success_args_code io_success_call_code io_success_guard_code io_success_words_code",
        "    io_success_jump_code io_success_epilogue_code io_success_heartbeat_code",
        "    _ _ _ _ hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative",
        "  · simpa only [hEntry] using external_native_target bias",
        "  · intro e hReady",
        "    have h := io_success_alloc_target bias",
        "    rw [external_io_base bias] at h",
        "    exact (hIOFields e hReady).1.trans h",
        "  · intro e hReady",
        "    have h := io_success_heartbeat_target bias",
        "    rw [external_heartbeat_base bias] at h",
        "    exact (hIOFields e hReady).2.trans h",
        "  · intro offset hOffset",
        f"    have h := constructor_scalar_excluded bias ({args_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
    ])
    reports.append("external_block_inputs")
    post = (
        "(fun final => final.cpu.pc=stop ∧\n"
        "        (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=world)"
    )
    lines.extend([
        "theorem external_block_complete_loaded {World : Type}", *parameters,
        "    (hClass : d.regs.rbp=classPointer)",
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by",
        f"  let inputs := external_block_inputs {application}",
        f"  exact runsWith_optional_world {cpu} external stop _ 31 ⟨d,{base}⟩ world",
        f"    (inputs.complete (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop hClass)",
        "theorem external_block_safe_loaded {World : Type}", *parameters,
        "    (hClass : d.regs.rbp=classPointer)",
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (external_block_complete_loaded {application} hClass external world)",
        "theorem external_block_witness_loaded", *parameters,
        "    (hClass : d.regs.rbp=classPointer)",
        "    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧",
        "        (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=() := by",
        f"  have hComplete := external_block_complete_loaded (World := Unit) {application} hClass (fun _ _ => False) ()",
        f"  exact eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
    ])
    reports.extend(["external_block_complete_loaded","external_block_safe_loaded","external_block_witness_loaded"])
    return lines, reports


def class_vex_certificate_lines(data, hints):
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    external_offset = body.index(bytes.fromhex("bf18000000"))
    class_offset = external_offset-12
    assert body[class_offset:class_offset+3] == bytes.fromhex("488b2d")
    assert body[class_offset+7] == 0xe8
    class_bytes = list(body[class_offset+3:class_offset+7])
    heartbeat_bytes = list(body[class_offset+8:class_offset+12])
    external_bytes = list(body[external_offset+6:external_offset+10])
    io_bytes = list(body[external_offset+62:external_offset+66])
    io_heartbeat_bytes = list(body[external_offset+52:external_offset+56])
    all_arguments = " ".join(map(str,heartbeat_bytes+external_bytes+io_bytes+io_heartbeat_bytes))
    class_arguments = " ".join(map(str,class_bytes))
    heartbeat_arguments = " ".join(map(str,heartbeat_bytes))
    slot_address = address+class_offset+7+struct.unpack("<i",bytes(class_bytes))[0]
    heartbeat_address = address+class_offset+12+struct.unpack("<i",bytes(heartbeat_bytes))[0]
    external_address = address+external_offset+10+struct.unpack("<i",bytes(external_bytes))[0]
    io_address = address+external_offset+66+struct.unpack("<i",bytes(io_bytes))[0]
    io_heartbeat_address = address+external_offset+56+struct.unpack("<i",bytes(io_heartbeat_bytes))[0]
    init_offset, init_address, *_ = hints["map_init"]["placement"]
    init_slot_arguments = " ".join(map(str,data[init_offset+30:init_offset+34]))
    base = f"(Int64.ofNat (bias+{address}+{class_offset}))"
    external_base = f"(Int64.ofNat (bias+{address}+{external_offset}))"
    slot = f"(Int64.ofNat (bias+{slot_address}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str,hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem class_block_count : {class_offset}+7+213 ≤ {size} := by decide",
        f"theorem class_scalar_code : image.slice ({file_offset}+{class_offset}) 7=classScalarLoadBytes {class_arguments} := by decide",
        f"theorem class_heartbeat_code : image.slice ({file_offset}+({class_offset}+7)) 5=[232,{','.join(map(str,heartbeat_bytes))}] := by decide",
        "theorem class_slot_is_registered (bias : Nat) :",
        f"    {slot}=Int64.ofNat (bias+{init_address})+34+rel32Offset {init_slot_arguments} := by",
        "  exact init_class_target bias",
    ]
    reports = ["class_block_count","class_scalar_code","class_heartbeat_code","class_slot_is_registered"]
    for label,target,following,raw in [
        ("slot",slot_address,"7",class_arguments),
        ("heartbeat",heartbeat_address,"7+5",heartbeat_arguments),
    ]:
        lines.extend([
            f"theorem class_{label}_target (bias : Nat) :",
            f"    Int64.ofNat (bias+{target})={base}+{following}+rel32Offset {raw} := by",
            f"  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{class_offset})+{following}+rel32Offset {raw} := by decide",
            "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
            "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        ])
        reports.append("class_"+label+"_target")
    lines.extend([
        f"theorem class_external_base (bias : Nat) : {external_base}=({base}+7)+5 := by",
        f"  have h : Int64.ofNat ({address}+{external_offset})=(Int64.ofNat ({address}+{class_offset})+7)+5 := by decide",
        "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
        "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
    ])
    reports.append("class_external_base")
    prepared="({d with regs := {d.regs with rbp := classPointer}})"
    parameters = [
        "    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (owned : BitVec 64 → Prop) (d caller : MachineData) (classPointer mapped size : UInt64)",
        "    (byte : BitVec 64 → UInt8) (stop : Int64)",
        f"    (resources : HeartbeatVexRuntimeResources owned fsBase {prepared} caller classPointer mapped size byte ({base}+7) stop)",
        f"    (hEntry : resources.entry=Int64.ofNat (bias+{heartbeat_address}))",
        f"    (hExternalFields : ∀ e frame live, (resources.contexts e frame live).entry=Int64.ofNat (bias+{external_address}))",
        f"    (hIOFields : ∀ e frame live after ready, ((resources.contexts e frame live).contexts after ready).entry=Int64.ofNat (bias+{io_address}) ∧ ((resources.contexts e frame live).contexts after ready).heartbeatEntry=Int64.ofNat (bias+{io_heartbeat_address}))",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        f"    (hTextOwned : ∀ index, index < {text_size} → owned (BitVec.ofNat 64 (bias+{text_address}+index)))",
        f"    (hClassWord : Mem.loadInt d.dmem {slot}.toBitVec 8=some (classPointer.toNat : Int))",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (hStop : ¬ShimAddress image bias stop)",
        "    (hEntryExternal : isExternal resources.entry=false)",
        "    (hEntryNative : native resources.entry=some resources.runtime)",
        "    (hExternalExternal : ∀ e frame live, isExternal (resources.contexts e frame live).entry=false)",
        "    (hExternalNative : ∀ e frame live, native (resources.contexts e frame live).entry=some (resources.contexts e frame live).runtime)",
        "    (hIOExternal : ∀ e frame live after ready, isExternal ((resources.contexts e frame live).contexts after ready).entry=false)",
        "    (hIONative : ∀ e frame live after ready, native ((resources.contexts e frame live).contexts after ready).entry=some ((resources.contexts e frame live).contexts after ready).runtime)",
        "    (hIOHeartbeatExternal : ∀ e frame live after ready, isExternal ((resources.contexts e frame live).contexts after ready).heartbeatEntry=false)",
        "    (hIOHeartbeatNative : ∀ e frame live after ready, native ((resources.contexts e frame live).contexts after ready).heartbeatEntry=some ((resources.contexts e frame live).contexts after ready).heartbeatRuntime)",
    ]
    application=("bias fsBase isExternal native owned d caller classPointer mapped size byte stop resources hEntry hExternalFields "
                 "hIOFields hText hTextOwned hClassWord hExternalCode hNativeCode hStop hEntryExternal hEntryNative hExternalExternal "
                 "hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative")
    lines.extend([
        "noncomputable def class_block_inputs", *parameters,
        f"    : ClassVexInputs (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop := by",
        f"  apply ClassVexInputs.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {class_offset}",
        f"    {selector} isExternal native owned fsBase d caller classPointer mapped size byte {base} stop {slot}",
        f"    {class_arguments} rfl class_scalar_code (class_slot_target bias) hClassWord resources {all_arguments}",
        "    (by decide) mochi_mmap_open_placement hText hTextOwned class_block_count class_heartbeat_code",
        "    external_args_code external_call_code external_guard_code external_wrap_code",
        "    io_success_args_code io_success_call_code io_success_guard_code io_success_words_code io_success_jump_code io_success_epilogue_code io_success_heartbeat_code",
        "    _ _ _ _ _ hExternalCode hNativeCode hStop hEntryExternal hEntryNative hExternalExternal hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative",
        "  · simpa only [hEntry] using class_heartbeat_target bias",
        "  · intro e frame live",
        "    have h := external_native_target bias",
        "    rw [class_external_base bias] at h",
        "    exact (hExternalFields e frame live).trans h",
        "  · intro e frame live after ready",
        "    have h := io_success_alloc_target bias",
        "    rw [external_io_base bias,class_external_base bias] at h",
        "    exact (hIOFields e frame live after ready).1.trans h",
        "  · intro e frame live after ready",
        "    have h := io_success_heartbeat_target bias",
        "    rw [external_heartbeat_base bias,class_external_base bias] at h",
        "    exact (hIOFields e frame live after ready).2.trans h",
        "  · intro offset hOffset",
        f"    have h := constructor_scalar_excluded bias ({class_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
    ])
    reports.append("class_block_inputs")
    post="(fun final => final.cpu.pc=stop ∧ (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=world)"
    lines.extend([
        "theorem class_block_complete_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by",
        f"  let inputs := class_block_inputs {application}",
        f"  exact runsWith_optional_world {cpu} external stop _ 34 ⟨d,{base}⟩ world",
        f"    (inputs.complete (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop)",
        "theorem class_block_safe_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (class_block_complete_loaded {application} external world)",
        "theorem class_block_witness_loaded", *parameters,
        "    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧",
        "        (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=() := by",
        f"  have hComplete := class_block_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        f"  exact eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
    ])
    reports.extend(["class_block_complete_loaded","class_block_safe_loaded","class_block_witness_loaded"])
    return lines,reports


def close_vex_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,_,text_offset,text_address,text_size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    external_offset=body.index(bytes.fromhex('bf18000000'))
    class_offset=external_offset-12
    close_offset=class_offset-7
    assert body[close_offset:close_offset+3]==bytes.fromhex('89dfe8')
    close_bytes=list(body[close_offset+3:close_offset+7])
    class_bytes=list(body[class_offset+3:class_offset+7])
    heartbeat_bytes=list(body[class_offset+8:class_offset+12])
    external_bytes=list(body[external_offset+6:external_offset+10])
    io_bytes=list(body[external_offset+62:external_offset+66])
    io_heartbeat_bytes=list(body[external_offset+52:external_offset+56])
    close_arguments=' '.join(map(str,close_bytes))
    class_arguments=' '.join(map(str,class_bytes))
    other_arguments=' '.join(map(str,heartbeat_bytes+external_bytes+io_bytes+io_heartbeat_bytes))
    close_address=address+close_offset+7+struct.unpack('<i',bytes(close_bytes))[0]
    slot_address=address+class_offset+7+struct.unpack('<i',bytes(class_bytes))[0]
    init_address=hints['map_init']['placement'][1]
    base=f'(Int64.ofNat (bias+{address}+{close_offset}))'
    class_base=f'(Int64.ofNat (bias+{address}+{class_offset}))'
    slot=f'(Int64.ofNat (bias+{slot_address}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{init_address})))'
    cpu=f'(shimCpu fsBase {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines=[
        f'theorem close_block_count : (({close_offset}+7)+7)+213 ≤ {size} := by decide',
        f'theorem close_args_code : image.slice ({file_offset}+{close_offset}) 2=closeArgsBytes := by decide',
        f"theorem close_call_code : image.slice ({file_offset}+({close_offset}+2)) 5=[232,{','.join(map(str,close_bytes))}] := by decide",
        'theorem close_native_target (bias : Nat) :',
        f'    Int64.ofNat (bias+{close_address})=({base}+2)+5+rel32Offset {close_arguments} := by',
        f'  have h : Int64.ofNat {close_address}=(Int64.ofNat ({address}+{close_offset})+2)+5+rel32Offset {close_arguments} := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using',
        '    congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        f'theorem close_class_base (bias : Nat) : {class_base}={base}+7 := by',
        f'  have h : Int64.ofNat ({address}+{class_offset})=Int64.ofNat ({address}+{close_offset})+7 := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using',
        '    congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
    ]
    reports=['close_block_count','close_args_code','close_call_code','close_native_target','close_class_base']
    class_lines,_=class_vex_certificate_lines(data,hints)
    first=class_lines.index('noncomputable def class_block_inputs')+1
    last=next(index for index in range(first,len(class_lines)) if class_lines[index].startswith('    : ClassVexInputs'))
    original=class_lines[first:last]
    parameters=[]
    for parameter in original:
        if parameter.startswith('    (resources :'):
            parameter=f'    (resources : CloseVexRuntimeResources owned fsBase d caller classPointer mapped size byte {base} {slot} stop)'
        elif parameter.startswith('    (hClassWord :'):
            continue
        elif 'resources' in parameter:
            name,statement=parameter[5:-1].split(' : ',1)
            statement=statement.replace('resources','(resources.contexts afterClose closeFrame closeLive)')
            parameter='    ('+name+' : ∀ afterClose closeFrame closeLive, '+statement+')'
        parameters.append(parameter)
    extra=[
        f'    (hCloseEntry : resources.entry=Int64.ofNat (bias+{close_address}))',
        '    (hCloseEntryExternal : isExternal resources.entry=false)',
        '    (hCloseEntryNative : native resources.entry=some resources.runtime)',
    ]
    parameters+=extra
    application=('bias fsBase isExternal native owned d caller classPointer mapped size byte stop resources hEntry hExternalFields '
                 'hIOFields hText hTextOwned hExternalCode hNativeCode hStop hEntryExternal hEntryNative hExternalExternal '
                 'hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative hCloseEntry hCloseEntryExternal hCloseEntryNative')
    lines.extend([
        'noncomputable def close_block_inputs',*parameters,
        f'    : CloseVexInputs (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop := by',
        f"  apply CloseVexRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {close_offset}",
        f'    {selector} isExternal native owned fsBase d caller classPointer mapped size byte {base} stop {slot}',
        f'    resources {close_arguments} rfl close_args_code close_call_code _ hCloseEntryExternal hCloseEntryNative',
        f'    {class_arguments} class_scalar_code _ {other_arguments} (by decide) mochi_mmap_open_placement hText hTextOwned close_block_count',
        '    class_heartbeat_code external_args_code external_call_code external_guard_code external_wrap_code',
        '    io_success_args_code io_success_call_code io_success_guard_code io_success_words_code io_success_jump_code io_success_epilogue_code io_success_heartbeat_code',
        '    _ _ _ _ _ hExternalCode hNativeCode hStop hEntryExternal hEntryNative hExternalExternal hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative',
        '  · simpa only [hCloseEntry] using close_native_target bias',
        '  · have h := class_slot_target bias',
        '    rw [close_class_base bias] at h',
        '    exact h',
        '  · intro afterClose closeFrame closeLive',
        '    have h := class_heartbeat_target bias',
        '    rw [close_class_base bias] at h',
        '    exact (hEntry afterClose closeFrame closeLive).trans h',
        '  · intro afterClose closeFrame closeLive e frame live',
        '    have h := external_native_target bias',
        '    rw [class_external_base bias,close_class_base bias] at h',
        '    exact (hExternalFields afterClose closeFrame closeLive e frame live).trans h',
        '  · intro afterClose closeFrame closeLive e frame live after ready',
        '    have h := io_success_alloc_target bias',
        '    rw [external_io_base bias,class_external_base bias,close_class_base bias] at h',
        '    exact (hIOFields afterClose closeFrame closeLive e frame live after ready).1.trans h',
        '  · intro afterClose closeFrame closeLive e frame live after ready',
        '    have h := io_success_heartbeat_target bias',
        '    rw [external_heartbeat_base bias,class_external_base bias,close_class_base bias] at h',
        '    exact (hIOFields afterClose closeFrame closeLive e frame live after ready).2.trans h',
        '  · intro offset hOffset',
        f'    have h := constructor_scalar_excluded bias ({close_offset}+offset) (by omega)',
        '    simpa only [Int64.ofNat_add,Int64.add_assoc] using h',
    ])
    reports.append('close_block_inputs')
    post='(fun final => final.cpu.pc=stop ∧ (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=world)'
    lines.extend([
        'theorem close_block_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  let inputs := close_block_inputs {application}',
        f'  exact runsWith_optional_world {cpu} external stop _ 37 ⟨d,{base}⟩ world',
        f'    (inputs.complete (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop)',
        'theorem close_block_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (close_block_complete_loaded {application} external world)',
        'theorem close_block_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=() := by',
        f'  have hComplete := close_block_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['close_block_complete_loaded','close_block_safe_loaded','close_block_witness_loaded'])
    return lines,reports


def error_io_certificate_lines(data, hints):
    hint = hints["mochi_mmap_open"]
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint["placement"]
    body = data[file_offset:file_offset + size]
    if body[20] == 0xb8:
        return [], []
    is_large = body[20] == 0xb8
    large = "true" if is_large else "false"
    words = bytes.fromhex("48b9010000001000010148895808488908")
    assert body.count(words) == 1
    args_offset = body.index(words)-19
    heartbeat_offset = args_offset-5
    epilogue_relative = 36
    assert body[args_offset:args_offset+5] == bytes.fromhex("bf10000000")
    assert body[args_offset+5] == body[heartbeat_offset] == 0xe8
    allocation_bytes = list(body[args_offset+6:args_offset+10])
    heartbeat_bytes = list(body[heartbeat_offset+1:heartbeat_offset+5])
    allocation_arguments = " ".join(map(str,allocation_bytes))
    heartbeat_arguments = " ".join(map(str,heartbeat_bytes))
    allocation_address = address+args_offset+10+struct.unpack("<i",bytes(allocation_bytes))[0]
    heartbeat_address = address+heartbeat_offset+5+struct.unpack("<i",bytes(heartbeat_bytes))[0]
    init_address = hints["map_init"]["placement"][1]
    base = f"(Int64.ofNat (bias+{address}+{args_offset}))"
    heartbeat = f"(Int64.ofNat (bias+{address}+{heartbeat_offset}))"
    selector = f"(initializerScalar (Int64.ofNat (bias+{init_address})))"
    cpu = f"(shimCpu fsBase {selector} isExternal native)"
    record = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f"theorem error_io_before : 5 ≤ {args_offset} := by decide",
        f"theorem error_io_count : {args_offset}+{epilogue_relative}+37 ≤ {size} := by decide",
    ]
    reports = ["error_io_before", "error_io_count"]
    for label, relative, count, code in [
        ("args",0,5,"objectAllocArgsBytes false"),
        ("call",5,5,"[232,"+','.join(map(str,allocation_bytes))+"]"),
        ("guard",10,9,"errorAllocGuardBytes"),
        ("words",19,17,"ioResultWordsBytes true"),
        ("epilogue",epilogue_relative,37,"openEpilogueBytes "+large),
        ("heartbeat",-5,5,"[232,"+','.join(map(str,heartbeat_bytes))+"]"),
    ]:
        lines.append(f"theorem error_io_{label}_code : image.slice ({file_offset}+{args_offset+relative}) {count}={code} := by decide")
        reports.append("error_io_"+label+"_code")
    for label, target, point, relative, following, raw in [
        ("alloc",allocation_address,base,args_offset,"5+5",allocation_arguments),
        ("heartbeat",heartbeat_address,heartbeat,heartbeat_offset,"5",heartbeat_arguments),
    ]:
        lines.extend([
            f"theorem error_io_{label}_target (bias : Nat) :",
            f"    Int64.ofNat (bias+{target})={point}+{following}+rel32Offset {raw} := by",
            f"  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{relative})+{following}+rel32Offset {raw} := by decide",
            "  simpa only [Int64.ofNat_add,Int64.add_assoc] using",
            "    congrArg (fun x : Int64 => Int64.ofNat bias+x) h",
        ])
        reports.append("error_io_"+label+"_target")
    parameters = [
        "    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))",
        "    (owned : BitVec 64 → Prop) (d caller : MachineData)",
        "    (stop : Int64)",
        f"    (resources : ErrorHeartbeatRuntimeResources owned {large} fsBase d caller stop {heartbeat} {base})",
        f"    (hFields : resources.entry=Int64.ofNat (bias+{allocation_address}) ∧ resources.heartbeatEntry=Int64.ofNat (bias+{heartbeat_address}))",
        f"    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)",
        "    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)",
        "    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)",
        "    (hStop : ¬ShimAddress image bias stop)",
        "    (hEntryExternal : isExternal resources.entry=false)",
        "    (hEntryNative : native resources.entry=some resources.runtime)",
        "    (hHeartbeatExternal : isExternal resources.heartbeatEntry=false)",
        "    (hHeartbeatNative : native resources.heartbeatEntry=some resources.heartbeatRuntime)",
    ]
    application = ("bias fsBase isExternal native owned d caller stop resources "
                   "hFields hText hExternalCode hNativeCode hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative")
    lines.extend([
        "noncomputable def error_io_inputs", *parameters,
        f"    : ErrorHeartbeatInputs (optionalCpuEngine {cpu}) owned {large} fsBase d caller stop {heartbeat} := by",
        "  rcases hFields with ⟨hEntry,hHeartbeat⟩",
        f"  apply ErrorHeartbeatRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {args_offset}",
        f"    {selector} isExternal native owned {large} fsBase d caller stop {heartbeat} {base}",
        f"    resources {allocation_arguments} {heartbeat_arguments} (by decide) mochi_mmap_open_placement rfl rfl",
        "    error_io_before hText error_io_count error_io_args_code error_io_call_code error_io_guard_code",
        "    error_io_words_code error_io_epilogue_code error_io_heartbeat_code",
        "    _ _ _ _ hExternalCode hNativeCode hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative",
        "  · simpa only [hEntry] using error_io_alloc_target bias",
        "  · simpa only [hHeartbeat] using error_io_heartbeat_target bias",
        "  · intro offset hOffset",
        f"    have hSmall : offset < {epilogue_relative+37} := by simpa using hOffset",
        f"    have h := constructor_scalar_excluded bias ({args_offset}+offset) (by omega)",
        "    simpa only [Int64.ofNat_add,Int64.add_assoc] using h",
        f"  · simpa only [Int64.ofNat_add,Int64.add_assoc] using constructor_scalar_excluded bias {heartbeat_offset} (by decide)",
    ])
    reports.append("error_io_inputs")
    post = (
        "(fun final => final.cpu.pc=stop ∧\n"
        "        IOObjectReturn owned d.dmem caller true d.regs.rbx final.cpu ∧ final.world=world)"
    )
    lines.extend([
        "theorem error_io_complete_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{heartbeat}⟩,world⟩ := by",
        f"  let inputs := error_io_inputs {application}",
        f"  exact runsWith_optional_world {cpu} external stop _ 19 ⟨d,{heartbeat}⟩ world",
        f"    (inputs.complete (optionalCpuEngine {cpu}) owned {large} fsBase d caller stop {heartbeat})",
        "theorem error_io_safe_loaded {World : Type}", *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        f"    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{heartbeat}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (error_io_complete_loaded {application} external world)",
        "theorem error_io_witness_loaded", *parameters,
        "    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧",
        "        IOObjectReturn owned d.dmem caller true d.regs.rbx final.cpu ∧ final.world=() := by",
        f"  have hComplete := error_io_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        f"  exact eventually_world_witness {cpu}",
        "    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete",
    ])
    reports.extend(["error_io_complete_loaded", "error_io_safe_loaded", "error_io_witness_loaded"])
    return lines, reports


def decode_error_certificate_lines(data, hints):
    hint = hints['mochi_mmap_open']
    file_offset, address, size, _, text_offset, text_address, text_size, *_ = hint['placement']
    body = data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    large = 'true' if body[20] == 0xb8 else 'false'
    words = bytes.fromhex('48b9010000001000010148895808488908')
    assert body.count(words) == 1
    call_offset = body.index(words)-32
    assert body[call_offset+5:call_offset+8] == bytes.fromhex('4889c3')
    assert body[call_offset] == 0xe8
    decoder_bytes = list(body[call_offset+1:call_offset+5])
    decoder_args = ' '.join(map(str, decoder_bytes))
    decoder_address = address+call_offset+5+struct.unpack('<i', bytes(decoder_bytes))[0]
    io_offset = call_offset+13
    io_bytes = list(body[io_offset+6:io_offset+10])
    io_args = ' '.join(map(str, io_bytes))
    io_address = address+io_offset+10+struct.unpack('<i', bytes(io_bytes))[0]
    heartbeat_bytes = list(body[call_offset+9:call_offset+13])
    heartbeat_args = ' '.join(map(str, heartbeat_bytes))
    heartbeat_address = address+call_offset+13+struct.unpack('<i', bytes(heartbeat_bytes))[0]
    init_address = hints['map_init']['placement'][1]
    base = f'(Int64.ofNat (bias+{address}+{call_offset}))'
    selector = f'(initializerScalar (Int64.ofNat (bias+{init_address})))'
    cpu = f'(shimCpu fsBase {selector} isExternal native)'
    record = '⟨'+','.join(map(str, hint['placement']))+'⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines = [
        f'theorem decoder_block_count : {call_offset}+86 ≤ {size} := by decide',
        f"theorem decoder_call_code : image.slice ({file_offset}+{call_offset}) 5=[232,{','.join(map(str,decoder_bytes))}] := by decide",
        f'theorem decoder_move_code : image.slice ({file_offset}+({call_offset}+5)) 3=errorObjectMoveBytes := by decide',
    ]
    reports = ['decoder_block_count','decoder_call_code','decoder_move_code']
    for label, target, following, raw in [
        ('native', decoder_address, '5', decoder_args),
        ('io', io_address, '13+5+5', io_args),
        ('heartbeat', heartbeat_address, '8+5', heartbeat_args),
    ]:
        lines.extend([
            f'theorem decoder_{label}_target (bias : Nat) :',
            f'    Int64.ofNat (bias+{target})={base}+{following}+rel32Offset {raw} := by',
            f'  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{call_offset})+{following}+rel32Offset {raw} := by decide',
            '  simpa only [Int64.ofNat_add,Int64.add_assoc] using',
            '    congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        ])
        reports.append('decoder_'+label+'_target')
    parameters = [
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d caller : MachineData) (stop : Int64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)',
        f'    (resources : DecodeErrorRuntimeResources owned {large} fsBase d caller {base} stop rep number path)',
        f'    (hEntry : resources.entry=Int64.ofNat (bias+{decoder_address}))',
        f'    (hIOFields : ∀ e frame represented live, (resources.contexts e frame represented live).tail.entry=Int64.ofNat (bias+{io_address}) ∧ (resources.contexts e frame represented live).tail.heartbeatEntry=Int64.ofNat (bias+{heartbeat_address}))',
        f'    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)',
        f'    (hTextOwned : ∀ i, i < {text_size} → owned (BitVec.ofNat 64 (bias+{text_address}+i)))',
        '    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)',
        '    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)',
        '    (hStop : ¬ShimAddress image bias stop)',
        '    (hEntryExternal : isExternal resources.entry=false)',
        '    (hEntryNative : native resources.entry=some resources.runtime)',
        '    (hIOExternal : ∀ e frame represented live, isExternal (resources.contexts e frame represented live).tail.entry=false)',
        '    (hIONative : ∀ e frame represented live, native (resources.contexts e frame represented live).tail.entry=some (resources.contexts e frame represented live).tail.runtime)',
        '    (hHeartbeatExternal : ∀ e frame represented live, isExternal (resources.contexts e frame represented live).tail.heartbeatEntry=false)',
        '    (hHeartbeatNative : ∀ e frame represented live, native (resources.contexts e frame represented live).tail.heartbeatEntry=some (resources.contexts e frame represented live).tail.heartbeatRuntime)',
    ]
    application = ('bias fsBase isExternal native owned d caller stop rep number path resources hEntry hIOFields '
                   'hText hTextOwned hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal '
                   'hIONative hHeartbeatExternal hHeartbeatNative')
    machine_post = '(fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧ rep final.data.dmem value number path)'
    lines.extend([
        'theorem decoder_block_runs', *parameters,
        f'    : runsWith (optionalCpuEngine {cpu}) stop {machine_post} 22 ⟨d,{base}⟩ := by',
        f"  apply DecodeErrorRuntimeResources.complete_from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {call_offset}",
        f'    {selector} isExternal native owned {large} fsBase d caller {base} stop rep number path',
        f'    resources {decoder_args} {io_args} {heartbeat_args} (by decide) mochi_mmap_open_placement rfl hText hTextOwned decoder_block_count',
        '    decoder_call_code decoder_move_code error_io_heartbeat_code error_io_args_code error_io_call_code',
        '    error_io_guard_code error_io_words_code error_io_epilogue_code',
        '    _ _ _ _ hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal hIONative hHeartbeatExternal hHeartbeatNative',
        '  · exact hEntry.trans (decoder_native_target bias)',
        '  · intro e frame represented live',
        '    exact (hIOFields e frame represented live).1.trans (decoder_io_target bias)',
        '  · intro e frame represented live',
        '    exact (hIOFields e frame represented live).2.trans (decoder_heartbeat_target bias)',
        '  · intro offset hOffset',
        f'    have h := constructor_scalar_excluded bias ({call_offset}+offset) (by omega)',
        '    simpa only [Int64.ofNat_add,Int64.add_assoc] using h',
    ])
    reports.append('decoder_block_runs')
    post = ('(fun final => final.cpu.pc=stop ∧ '
            '(∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ '
            'final.world=world)')
    lines.extend([
        'theorem decoder_block_complete_loaded {World : Type}', *parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact runsWith_optional_world {cpu} external stop _ 22 ⟨d,{base}⟩ world',
        f'    (decoder_block_runs {application})',
        'theorem decoder_block_safe_loaded {World : Type}', *parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (decoder_block_complete_loaded {application} external world)',
        'theorem decoder_block_witness_loaded', *parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ final.world=() := by',
        f'  have hComplete := decoder_block_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['decoder_block_complete_loaded','decoder_block_safe_loaded','decoder_block_witness_loaded'])
    return lines, reports


def error_route_certificate_lines(data, hints):
    hint = hints['mochi_mmap_open']
    file_offset, address, size, _, *_ = hint['placement']
    body = data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    decoder_offset = body.index(bytes.fromhex('48b9010000001000010148895808488908'))-32
    decoder_base = f'(Int64.ofNat (bias+{address}+{decoder_offset}))'
    init_address = hints['map_init']['placement'][1]
    selector = f'(initializerScalar (Int64.ofNat (bias+{init_address})))'
    cpu = f'(shimCpu fsBase {selector} isExternal native)'
    record = '⟨'+','.join(map(str, hint['placement']))+'⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    decoder_lines, _ = decode_error_certificate_lines(data,hints)
    first = decoder_lines.index('theorem decoder_block_runs')+1
    last = next(index for index in range(first,len(decoder_lines)) if decoder_lines[index].startswith('    : runsWith'))
    original = decoder_lines[first:last]
    lines, reports = [], []
    for name, prepared, args_code, jump_code, args_raw, jump_raw, distance, steps in [
        ('open_error','decodeErrorPathData','errorPathBytes','openErrorJumpBytes','4889ee','eba0',94,24),
        ('mmap_error','decodeErrorArgsData','decodeErrorArgsBytes','mmapErrorJumpBytes','4889ee4489e7','e91dffffff',222,25),
        ('no_memory_error','noMemoryArgsData','noMemoryArgsBytes','noMemoryErrorJumpBytes','4889eebf0c000000','e9e7feffff',276,25),
    ]:
        args, jump = bytes.fromhex(args_raw), bytes.fromhex(jump_raw)
        assert body.count(args+jump) == 1, name
        offset = body.index(args+jump)
        args_size, jump_size, count = len(args), len(jump), len(args+jump)
        base = f'(Int64.ofNat (bias+{address}+{offset}))'
        lines.extend([
            f'theorem {name}_count : {offset}+{count} ≤ {size} := by decide',
            f'theorem {name}_args_code : image.slice ({file_offset}+{offset}) {args_size}={args_code} := by decide',
            f'theorem {name}_jump_code : image.slice ({file_offset}+({offset}+{args_size})) {jump_size}={jump_code} := by decide',
            f'theorem {name}_decoder_target (bias : Nat) : {decoder_base}=({base}+{args_size})-{distance} := by',
            f'  have h : Int64.ofNat ({address}+{decoder_offset})=(Int64.ofNat ({address}+{offset})+{args_size})-{distance} := by decide',
            '  simpa only [Int64.ofNat_add,Int64.sub_eq_add_neg,Int64.add_assoc] using',
            '    congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        ])
        reports.extend(name+suffix for suffix in ['_count','_args_code','_jump_code','_decoder_target'])
        parameters = [parameter.replace('fsBase d caller',f'fsBase ({prepared} d) caller')
                      if parameter.startswith('    (resources :') else parameter for parameter in original]
        application = ('bias fsBase isExternal native owned d caller stop rep number path resources hEntry hIOFields '
                       'hText hTextOwned hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal '
                       'hIONative hHeartbeatExternal hHeartbeatNative')
        decoder_application = application.replace('owned d caller',f'owned ({prepared} d) caller',1)
        machine_post = '(fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧ rep final.data.dmem value number path)'
        lines.extend([
            f'theorem {name}_runs',*parameters,
            f'    : runsWith (optionalCpuEngine {cpu}) stop {machine_post} {steps} ⟨d,{base}⟩ := by',
            f"  refine {name}_route_from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {offset} fsBase",
            f'    {selector} isExternal native d {base} stop 22 _ (by decide) mochi_mmap_open_placement rfl hText',
            f'    {name}_count {name}_args_code {name}_jump_code ?_ hExternalCode hNativeCode hStop ?_',
            '  · intro offset hOffset',
            f'    have h := constructor_scalar_excluded bias ({offset}+offset) (by omega)',
            '    simpa only [Int64.ofNat_add,Int64.add_assoc] using h',
            f'  · rw [← {name}_decoder_target bias]',
            f'    exact decoder_block_runs {decoder_application}',
        ])
        reports.append(name+'_runs')
        post = ('(fun final => final.cpu.pc=stop ∧ '
                '(∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ '
                'final.world=world)')
        lines.extend([
            f'theorem {name}_complete_loaded {{World : Type}}',*parameters,
            '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
            f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
            f'  exact runsWith_optional_world {cpu} external stop _ {steps} ⟨d,{base}⟩ world',
            f'    ({name}_runs {application})',
            f'theorem {name}_safe_loaded {{World : Type}}',*parameters,
            '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
            f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
            f'  exact eventually_safe_prefixes ({name}_complete_loaded {application} external world)',
            f'theorem {name}_witness_loaded',*parameters,
            '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
            '        (∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ final.world=() := by',
            f'  have hComplete := {name}_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
            f'  exact eventually_world_witness {cpu}',
            '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
        ])
        reports.extend(name+suffix for suffix in ['_complete_loaded','_safe_loaded','_witness_loaded'])
    return lines, reports


def no_memory_cleanup_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,_,text_offset,text_address,text_size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    large='true' if body[20]==0xb8 else 'false'
    route_offset=body.index(bytes.fromhex('4889eebf0c000000e9e7feffff'))
    offset=route_offset-7
    assert body[offset:offset+3]==bytes.fromhex('89dfe8')
    raw=list(body[offset+3:offset+7])
    close_args=' '.join(map(str,raw))
    entry=address+offset+7+struct.unpack('<i',bytes(raw))[0]
    decoder_offset=body.index(bytes.fromhex('48b9010000001000010148895808488908'))-32
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    decoder_base=f'(Int64.ofNat (bias+{address}+{decoder_offset}))'
    route_base=f'(Int64.ofNat (bias+{address}+{route_offset}))'
    init_address=hints['map_init']['placement'][1]
    selector=f'(initializerScalar (Int64.ofNat (bias+{init_address})))'
    cpu=f'(shimCpu fsBase {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines=[
        f'theorem no_memory_close_count : {offset}+7 ≤ {size} := by decide',
        f'theorem no_memory_close_args_code : image.slice ({file_offset}+{offset}) 2=closeArgsBytes := by decide',
        f"theorem no_memory_close_call_code : image.slice ({file_offset}+({offset}+2)) 5=[232,{','.join(map(str,raw))}] := by decide",
        'theorem no_memory_close_native_target (bias : Nat) :',
        f'    Int64.ofNat (bias+{entry})=({base}+2)+5+rel32Offset {close_args} := by',
        f'  have h : Int64.ofNat {entry}=(Int64.ofNat ({address}+{offset})+2)+5+rel32Offset {close_args} := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        f'theorem no_memory_close_route_base (bias : Nat) : {base}+7={route_base} := by',
        f'  have h : Int64.ofNat ({address}+{offset})+7=Int64.ofNat ({address}+{route_offset}) := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
    ]
    reports=['no_memory_close_count','no_memory_close_args_code','no_memory_close_call_code','no_memory_close_native_target','no_memory_close_route_base']
    original,_=decode_error_certificate_lines(data,hints)
    first=original.index('theorem decoder_block_runs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : runsWith'))
    parameters=[]
    for p in original[first:last]:
        if '(rep :' in p:
            p='    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)'
        elif p.startswith('    (resources :'):
            p=f'    (resources : NoMemoryCleanupRuntimeResources owned {large} fsBase d caller {base} {decoder_base} stop rep path)'
        elif p.startswith('    (hEntry :'):
            p=p.replace('resources.entry','resources.call.entry')
            p=f'    (hEntry : resources.call.entry=Int64.ofNat (bias+{entry}))'
        elif 'resources.contexts' in p:
            p=p.replace('∀ e frame represented live,','∀ after frame live, ∀ e errorFrame represented errorLive,')
            p=p.replace('(resources.contexts e frame represented live)','((resources.contexts after frame live).contexts e errorFrame represented errorLive)')
        elif p.startswith('    (hEntryExternal :') or p.startswith('    (hEntryNative :'):
            p=p.replace('resources.entry','resources.call.entry').replace('resources.runtime','resources.call.runtime')
        parameters.append(p)
    parameters.extend([
        f'    (hDecoderEntry : ∀ e frame live, (resources.contexts e frame live).entry=Int64.ofNat (bias+{address+decoder_offset+5+struct.unpack("<i",body[decoder_offset+1:decoder_offset+5])[0]}))',
        '    (hDecoderExternal : ∀ e frame live, isExternal (resources.contexts e frame live).entry=false)',
        '    (hDecoderNative : ∀ e frame live, native (resources.contexts e frame live).entry=some (resources.contexts e frame live).runtime)',
    ])
    application=('bias fsBase isExternal native owned d caller stop rep path resources hEntry hIOFields hText hTextOwned '
                 'hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal hIONative hHeartbeatExternal '
                 'hHeartbeatNative hDecoderEntry hDecoderExternal hDecoderNative')
    post='(fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧ rep final.data.dmem value 12 path)'
    lines.extend([
        'theorem no_memory_cleanup_runs',*parameters,
        f'    : runsWith (optionalCpuEngine {cpu}) stop {post} 28 ⟨d,{base}⟩ := by',
        f"  refine resources.call.continue_from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {offset} fsBase",
        f'    {selector} isExternal native owned d {base} stop {close_args}',
        '    (by decide) mochi_mmap_open_placement rfl hText no_memory_close_count no_memory_close_args_code no_memory_close_call_code',
        '    (hEntry.trans (no_memory_close_native_target bias)) ?_ hExternalCode hNativeCode hStop hEntryExternal hEntryNative 25 _ ?_',
        '  · intro offset hOffset',
        f'    have h := constructor_scalar_excluded bias ({offset}+offset) (by omega)',
        '    simpa only [Int64.ofNat_add,Int64.add_assoc] using h',
        '  · intro t hpc returned',
        f'    obtain ⟨frame,_,live⟩ := returned.prepared_frame owned resources.call.live d (({base}+2)+5) t resources.call.separate',
        f'    have hRoutePC : t.pc={route_base} := by',
        '      simpa only [Int64.add_assoc,show (2+5 : Int64)=7 by decide,no_memory_close_route_base bias] using hpc',
        f'    have text := TextLoaded.frame image {text_offset} {text_address} {text_size} bias owned d.dmem t.data.dmem hText hTextOwned frame.memory',
        '    have tail := no_memory_error_runs bias fsBase isExternal native owned t.data caller stop rep 12 path',
        '      (resources.contexts t.data frame live) (hDecoderEntry t.data frame live) (hIOFields t.data frame live)',
        '      text hTextOwned hExternalCode hNativeCode hStop (hDecoderExternal t.data frame live) (hDecoderNative t.data frame live)',
        '      (hIOExternal t.data frame live) (hIONative t.data frame live) (hHeartbeatExternal t.data frame live) (hHeartbeatNative t.data frame live)',
        '    rw [← hRoutePC] at tail',
        '    apply runsWith_post_mono ?_ tail',
        '    intro final result',
        '    obtain ⟨value,hIO,hRep⟩ := result',
        '    exact ⟨value,hIO.memory_frame frame.memory,hRep⟩',
    ])
    reports.append('no_memory_cleanup_runs')
    world_post = ('(fun final => final.cpu.pc=stop ∧ '
                  '(∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value 12 path) ∧ '
                  'final.world=world)')
    lines.extend([
        'theorem no_memory_cleanup_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {world_post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact runsWith_optional_world {cpu} external stop _ 28 ⟨d,{base}⟩ world',
        f'    (no_memory_cleanup_runs {application})',
        'theorem no_memory_cleanup_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {world_post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (no_memory_cleanup_complete_loaded {application} external world)',
        'theorem no_memory_cleanup_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value 12 path) ∧ final.world=() := by',
        f'  have hComplete := no_memory_cleanup_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['no_memory_cleanup_complete_loaded','no_memory_cleanup_safe_loaded','no_memory_cleanup_witness_loaded'])
    return lines,reports


def stat_cleanup_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,_,text_offset,text_address,text_size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    large='true' if body[20]==0xb8 else 'false'
    offset=body.index(bytes.fromhex('89df448b20'))-5
    decoder_offset=offset+21
    assert body[offset]==body[offset+10]==body[decoder_offset]==0xe8
    assert body[offset+15:offset+21]==bytes.fromhex('4889ee4489e7')
    query_bytes=list(body[offset+1:offset+5])
    close_bytes=list(body[offset+11:offset+15])
    query_args=' '.join(map(str,query_bytes))
    close_args=' '.join(map(str,close_bytes))
    query_address=address+offset+5+struct.unpack('<i',bytes(query_bytes))[0]
    close_address=address+offset+15+struct.unpack('<i',bytes(close_bytes))[0]
    decoder_address=address+decoder_offset+5+struct.unpack('<i',body[decoder_offset+1:decoder_offset+5])[0]
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    decoder_base=f'(Int64.ofNat (bias+{address}+{decoder_offset}))'
    init_address=hints['map_init']['placement'][1]
    selector=f'(initializerScalar (Int64.ofNat (bias+{init_address})))'
    cpu=f'(shimCpu fsBase {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines=[f'theorem stat_cleanup_count : {offset}+21 ≤ {size} := by decide']
    reports=['stat_cleanup_count']
    for label,relative,count,code in [
        ('query',0,5,'[232,'+','.join(map(str,query_bytes))+']'),
        ('args',5,2,'closeArgsBytes'),
        ('save',7,3,'savedErrnoBytes'),
        ('close',10,5,'[232,'+','.join(map(str,close_bytes))+']'),
        ('prepared',15,6,'decodeErrorArgsBytes'),
    ]:
        lines.append(f'theorem stat_cleanup_{label}_code : image.slice ({file_offset}+({offset}+{relative})) {count}={code} := by decide')
        reports.append('stat_cleanup_'+label+'_code')
    for label,target,relative,raw in [('query',query_address,'5',query_args),('close',close_address,'5+2+3+5',close_args)]:
        lines.extend([
            f'theorem stat_cleanup_{label}_target (bias : Nat) : Int64.ofNat (bias+{target})={base}+{relative}+rel32Offset {raw} := by',
            f'  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{offset})+{relative}+rel32Offset {raw} := by decide',
            '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        ])
        reports.append('stat_cleanup_'+label+'_target')
    lines.extend([
        f'theorem stat_cleanup_decoder_base (bias : Nat) : {decoder_base}=({base}+15)+6 := by',
        f'  have h : Int64.ofNat ({address}+{decoder_offset})=(Int64.ofNat ({address}+{offset})+15)+6 := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
    ])
    reports.append('stat_cleanup_decoder_base')
    original,_=decode_error_certificate_lines(data,hints)
    first=original.index('theorem decoder_block_runs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : runsWith'))
    parameters=[]
    for p in original[first:last]:
        if '(number : UInt32)' in p:
            p=p.replace('(number : UInt32)','(fd number : UInt32)')
        elif p.startswith('    (resources :'):
            p=f'    (resources : StatCleanupRuntimeResources owned {large} fsBase d caller {base} {decoder_base} stop rep fd number path)'
        elif p.startswith('    (hEntry :'):
            p=f'    (hQueryEntry : resources.cleanup.queryEntry=Int64.ofNat (bias+{query_address}))'
        elif 'resources.contexts' in p:
            p=p.replace('∀ e frame represented live,','∀ after frame hbx hn live, ∀ e errorFrame represented errorLive,')
            p=p.replace('(resources.contexts e frame represented live)','((resources.contexts after frame hbx hn live).contexts e errorFrame represented errorLive)')
        elif p.startswith('    (hEntryExternal :'):
            p='    (hQueryExternal : isExternal resources.cleanup.queryEntry=false)'
        elif p.startswith('    (hEntryNative :'):
            p='    (hQueryNative : native resources.cleanup.queryEntry=some resources.cleanup.queryRuntime)'
        parameters.append(p)
    parameters.extend([
        f'    (hCloseEntry : resources.cleanup.closeEntry=Int64.ofNat (bias+{close_address}))',
        '    (hCloseExternal : isExternal resources.cleanup.closeEntry=false)',
        '    (hCloseNative : native resources.cleanup.closeEntry=some resources.cleanup.closeRuntime)',
        f'    (hDecoderEntry : ∀ e frame hbx hn live, (resources.contexts e frame hbx hn live).entry=Int64.ofNat (bias+{decoder_address}))',
        '    (hDecoderExternal : ∀ e frame hbx hn live, isExternal (resources.contexts e frame hbx hn live).entry=false)',
        '    (hDecoderNative : ∀ e frame hbx hn live, native (resources.contexts e frame hbx hn live).entry=some (resources.contexts e frame hbx hn live).runtime)',
    ])
    application=('bias fsBase isExternal native owned d caller stop rep fd number path resources hQueryEntry hIOFields hText hTextOwned '
                 'hExternalCode hNativeCode hStop hQueryExternal hQueryNative hIOExternal hIONative hHeartbeatExternal '
                 'hHeartbeatNative hCloseEntry hCloseExternal hCloseNative hDecoderEntry hDecoderExternal hDecoderNative')
    post='(fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧ rep final.data.dmem value number path)'
    lines.extend([
        'theorem stat_cleanup_runs',*parameters,
        f'    : runsWith (optionalCpuEngine {cpu}) stop {post} 30 ⟨d,{base}⟩ := by',
        f"  let inputs := resources.cleanup.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {offset} fsBase",
        f'    {selector} isExternal native owned d {base} stop fd number {query_args} {close_args}',
        '    (by decide) mochi_mmap_open_placement rfl hText (by decide)',
        '    stat_cleanup_query_code stat_cleanup_args_code stat_cleanup_save_code stat_cleanup_close_code',
        '    (hQueryEntry.trans (stat_cleanup_query_target bias))',
        '    (by simpa only [Int64.add_assoc] using hCloseEntry.trans (stat_cleanup_close_target bias))',
        '    (by',
        '      intro offset hOffset',
        f'      have h := constructor_scalar_excluded bias ({offset}+offset) (by omega)',
        '      simpa only [Int64.ofNat_add,Int64.add_assoc] using h)',
        '    hExternalCode hNativeCode hStop hQueryExternal hQueryNative hCloseExternal hCloseNative',
        f'  apply inputs.continue (optionalCpuEngine {cpu}) owned fsBase d {base} stop fd number 24 _',
        '  intro e frame hbx hn live',
        f'  have text := TextLoaded.frame image {text_offset} {text_address} {text_size} bias owned d.dmem e.dmem hText hTextOwned frame.memory',
        f'  have hArgsBase : {base}+15=Int64.ofNat (bias+{address}+({offset}+15)) := by',
        '    simp only [Int64.ofNat_add,Int64.add_assoc]',
        '    rfl',
        f'  have tail : runsWith (optionalCpuEngine {cpu}) stop (fun final => ∃ value, IOObjectReturn owned e.dmem caller true value final ∧ rep final.data.dmem value number path) 24 ⟨e,{base}+15⟩ := by',
        f"    refine prepared_error_args_from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias ({offset}+15) fsBase",
        f'      {selector} isExternal native e ({base}+15) stop 22 _ (by decide) mochi_mmap_open_placement hArgsBase text',
        '      (by decide) stat_cleanup_prepared_code ?_ hExternalCode hNativeCode hStop ?_',
        '    · intro offset hOffset',
        f'      have h := constructor_scalar_excluded bias (({offset}+15)+offset) (by omega)',
        '      simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 15 : Int64)=15 by rfl] using h',
        '    · rw [← stat_cleanup_decoder_base bias]',
        '      exact decoder_block_runs bias fsBase isExternal native owned (decodeErrorArgsData e) caller stop rep number path',
        '        (resources.contexts e frame hbx hn live) (hDecoderEntry e frame hbx hn live) (hIOFields e frame hbx hn live)',
        '        text hTextOwned hExternalCode hNativeCode hStop (hDecoderExternal e frame hbx hn live) (hDecoderNative e frame hbx hn live)',
        '        (hIOExternal e frame hbx hn live) (hIONative e frame hbx hn live) (hHeartbeatExternal e frame hbx hn live) (hHeartbeatNative e frame hbx hn live)',
        '  apply runsWith_post_mono ?_ tail',
        '  intro final result',
        '  obtain ⟨value,hIO,hRep⟩ := result',
        '  exact ⟨value,hIO.memory_frame frame.memory,hRep⟩',
    ])
    reports.append('stat_cleanup_runs')
    world_post = ('(fun final => final.cpu.pc=stop ∧ '
                  '(∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ '
                  'final.world=world)')
    lines.extend([
        'theorem stat_cleanup_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {world_post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact runsWith_optional_world {cpu} external stop _ 30 ⟨d,{base}⟩ world',
        f'    (stat_cleanup_runs {application})',
        'theorem stat_cleanup_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {world_post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (stat_cleanup_complete_loaded {application} external world)',
        'theorem stat_cleanup_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ final.world=() := by',
        f'  have hComplete := stat_cleanup_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['stat_cleanup_complete_loaded','stat_cleanup_safe_loaded','stat_cleanup_witness_loaded'])
    return lines,reports


def free_error_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,_,text_offset,text_address,text_size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    large='true' if body[20]==0xb8 else 'false'
    route_offset=body.index(bytes.fromhex('4889ee4489e7e91dffffff'))
    offset=route_offset-8
    assert body[offset:offset+4]==bytes.fromhex('4c89efe8')
    raw=list(body[offset+4:offset+8])
    close_args=' '.join(map(str,raw))
    entry=address+offset+8+struct.unpack('<i',bytes(raw))[0]
    decoder_offset=body.index(bytes.fromhex('48b9010000001000010148895808488908'))-32
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    decoder_base=f'(Int64.ofNat (bias+{address}+{decoder_offset}))'
    route_base=f'(Int64.ofNat (bias+{address}+{route_offset}))'
    init_address=hints['map_init']['placement'][1]
    selector=f'(initializerScalar (Int64.ofNat (bias+{init_address})))'
    cpu=f'(shimCpu fsBase {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines=[
        f'theorem free_error_call_count : {offset}+8 ≤ {size} := by decide',
        f'theorem free_error_call_args_code : image.slice ({file_offset}+{offset}) 3=errorFreeArgsBytes := by decide',
        f"theorem free_error_call_call_code : image.slice ({file_offset}+({offset}+3)) 5=[232,{','.join(map(str,raw))}] := by decide",
        'theorem free_error_call_native_target (bias : Nat) :',
        f'    Int64.ofNat (bias+{entry})=({base}+3)+5+rel32Offset {close_args} := by',
        f'  have h : Int64.ofNat {entry}=(Int64.ofNat ({address}+{offset})+3)+5+rel32Offset {close_args} := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        f'theorem free_error_call_route_base (bias : Nat) : {base}+8={route_base} := by',
        f'  have h : Int64.ofNat ({address}+{offset})+8=Int64.ofNat ({address}+{route_offset}) := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
    ]
    reports=['free_error_call_count','free_error_call_args_code','free_error_call_call_code','free_error_call_native_target','free_error_call_route_base']
    original,_=decode_error_certificate_lines(data,hints)
    first=original.index('theorem decoder_block_runs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : runsWith'))
    parameters=[]
    for p in original[first:last]:
        if '(rep :' in p:
            p='    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)'
        elif p.startswith('    (resources :'):
            p=f'    (resources : FreeErrorRuntimeResources owned {large} fsBase d caller {base} {decoder_base} stop rep number path)'
        elif p.startswith('    (hEntry :'):
            p=p.replace('resources.entry','resources.call.entry')
            p=f'    (hEntry : resources.call.entry=Int64.ofNat (bias+{entry}))'
        elif 'resources.contexts' in p:
            p=p.replace('∀ e frame represented live,','∀ after frame freed, ∀ e errorFrame represented errorLive,')
            p=p.replace('(resources.contexts e frame represented live)','((resources.contexts after frame freed).contexts e errorFrame represented errorLive)')
        elif p.startswith('    (hEntryExternal :') or p.startswith('    (hEntryNative :'):
            p=p.replace('resources.entry','resources.call.entry').replace('resources.runtime','resources.call.runtime')
        parameters.append(p)
    parameters.extend([
        f'    (hDecoderEntry : ∀ e frame freed, (resources.contexts e frame freed).entry=Int64.ofNat (bias+{address+decoder_offset+5+struct.unpack("<i",body[decoder_offset+1:decoder_offset+5])[0]}))',
        '    (hDecoderExternal : ∀ e frame freed, isExternal (resources.contexts e frame freed).entry=false)',
        '    (hDecoderNative : ∀ e frame freed, native (resources.contexts e frame freed).entry=some (resources.contexts e frame freed).runtime)',
    ])
    application=('bias fsBase isExternal native owned d caller stop rep number path resources hEntry hIOFields hText hTextOwned '
                 'hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal hIONative hHeartbeatExternal '
                 'hHeartbeatNative hDecoderEntry hDecoderExternal hDecoderNative')
    post='(fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧ rep final.data.dmem value number path)'
    lines.extend([
        'theorem free_error_runs',*parameters,
        f'    : runsWith (optionalCpuEngine {cpu}) stop {post} 28 ⟨d,{base}⟩ := by',
        f"  refine resources.call.continue_from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {offset} fsBase",
        f'    {selector} isExternal native owned d {base} stop {close_args}',
        '    (by decide) mochi_mmap_open_placement rfl hText free_error_call_count free_error_call_args_code free_error_call_call_code',
        '    (hEntry.trans (free_error_call_native_target bias)) ?_ hExternalCode hNativeCode hStop hEntryExternal hEntryNative 25 _ ?_',
        '  · intro offset hOffset',
        f'    have h := constructor_scalar_excluded bias ({offset}+offset) (by omega)',
        '    simpa only [Int64.ofNat_add,Int64.add_assoc] using h',
        '  · intro t hpc returned freed',
        f'    obtain ⟨frame,_⟩ := error_free_return_frame owned d (({base}+3)+5) t returned resources.call.separate',
        f'    have hRoutePC : t.pc={route_base} := by',
        '      simpa only [Int64.add_assoc,show (3+5 : Int64)=8 by decide,free_error_call_route_base bias] using hpc',
        f'    have text := TextLoaded.frame image {text_offset} {text_address} {text_size} bias owned d.dmem t.data.dmem hText hTextOwned frame.memory',
        '    have tail := mmap_error_runs bias fsBase isExternal native owned t.data caller stop rep number path',
        '      (resources.contexts t frame freed) (hDecoderEntry t frame freed) (hIOFields t frame freed)',
        '      text hTextOwned hExternalCode hNativeCode hStop (hDecoderExternal t frame freed) (hDecoderNative t frame freed)',
        '      (hIOExternal t frame freed) (hIONative t frame freed) (hHeartbeatExternal t frame freed) (hHeartbeatNative t frame freed)',
        '    rw [← hRoutePC] at tail',
        '    apply runsWith_post_mono ?_ tail',
        '    intro final result',
        '    obtain ⟨value,hIO,hRep⟩ := result',
        '    exact ⟨value,hIO.memory_frame frame.memory,hRep⟩',
    ])
    reports.append('free_error_runs')
    world_post = ('(fun final => final.cpu.pc=stop ∧ '
                  '(∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ '
                  'final.world=world)')
    lines.extend([
        'theorem free_error_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {world_post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact runsWith_optional_world {cpu} external stop _ 28 ⟨d,{base}⟩ world',
        f'    (free_error_runs {application})',
        'theorem free_error_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {world_post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (free_error_complete_loaded {application} external world)',
        'theorem free_error_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ final.world=() := by',
        f'  have hComplete := free_error_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['free_error_complete_loaded','free_error_safe_loaded','free_error_witness_loaded'])
    return lines,reports


def mmap_cleanup_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,_,text_offset,text_address,text_size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    large='true' if body[20]==0xb8 else 'false'
    marker=bytes.fromhex('89df448b20')
    offset=body.index(marker,body.index(marker)+1)-5
    free_offset=offset+15
    assert body[offset]==body[offset+10]==body[free_offset+3]==0xe8
    assert body[free_offset:free_offset+3]==bytes.fromhex('4c89ef')
    decoder_offset=body.index(bytes.fromhex('48b9010000001000010148895808488908'))-32
    query_bytes=list(body[offset+1:offset+5])
    close_bytes=list(body[offset+11:offset+15])
    query_args=' '.join(map(str,query_bytes))
    close_args=' '.join(map(str,close_bytes))
    query_address=address+offset+5+struct.unpack('<i',bytes(query_bytes))[0]
    close_address=address+offset+15+struct.unpack('<i',bytes(close_bytes))[0]
    free_address=address+free_offset+8+struct.unpack('<i',body[free_offset+4:free_offset+8])[0]
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    decoder_base=f'(Int64.ofNat (bias+{address}+{decoder_offset}))'
    free_base=f'(Int64.ofNat (bias+{address}+{free_offset}))'
    init_address=hints['map_init']['placement'][1]
    selector=f'(initializerScalar (Int64.ofNat (bias+{init_address})))'
    cpu=f'(shimCpu fsBase {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines=[f'theorem mmap_cleanup_count : {offset}+15 ≤ {size} := by decide']
    reports=['mmap_cleanup_count']
    for label,relative,count,code in [
        ('query',0,5,'[232,'+','.join(map(str,query_bytes))+']'),
        ('args',5,2,'closeArgsBytes'),
        ('save',7,3,'savedErrnoBytes'),
        ('close',10,5,'[232,'+','.join(map(str,close_bytes))+']'),
    ]:
        lines.append(f'theorem mmap_cleanup_{label}_code : image.slice ({file_offset}+({offset}+{relative})) {count}={code} := by decide')
        reports.append('mmap_cleanup_'+label+'_code')
    for label,target,relative,raw in [('query',query_address,'5',query_args),('close',close_address,'5+2+3+5',close_args)]:
        lines.extend([
            f'theorem mmap_cleanup_{label}_target (bias : Nat) : Int64.ofNat (bias+{target})={base}+{relative}+rel32Offset {raw} := by',
            f'  have h : Int64.ofNat {target}=Int64.ofNat ({address}+{offset})+{relative}+rel32Offset {raw} := by decide',
            '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        ])
        reports.append('mmap_cleanup_'+label+'_target')
    lines.extend([
        f'theorem mmap_cleanup_free_base (bias : Nat) : {base}+15={free_base} := by',
        f'  have h : Int64.ofNat ({address}+{offset})+15=Int64.ofNat ({address}+{free_offset}) := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
    ])
    reports.append('mmap_cleanup_free_base')
    original,_=free_error_certificate_lines(data,hints)
    first=original.index('theorem free_error_runs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : runsWith'))
    parameters=[]
    for p in original[first:last]:
        if '(number : UInt32)' in p:
            p=p.replace('(number : UInt32)','(fd number : UInt32)')
        elif p.startswith('    (resources :'):
            p=f'    (resources : MmapCleanupRuntimeResources owned {large} fsBase d caller {base} {decoder_base} stop rep fd number path)'
        elif p.startswith('    (hEntry :'):
            p=f'    (hQueryEntry : resources.cleanup.queryEntry=Int64.ofNat (bias+{query_address}))'
        elif p.startswith('    (hEntryExternal :'):
            p='    (hQueryExternal : isExternal resources.cleanup.queryEntry=false)'
        elif p.startswith('    (hEntryNative :'):
            p='    (hQueryNative : native resources.cleanup.queryEntry=some resources.cleanup.queryRuntime)'
        elif 'resources' in p:
            name,statement=p[5:-1].split(' : ',1)
            statement=statement.replace('resources','(resources.contexts afterCleanup cleanupFrame hbx hn cleanupLive)')
            p='    ('+name+' : ∀ afterCleanup cleanupFrame hbx hn cleanupLive, '+statement+')'
        parameters.append(p)
    parameters.extend([
        f'    (hCloseEntry : resources.cleanup.closeEntry=Int64.ofNat (bias+{close_address}))',
        '    (hCloseExternal : isExternal resources.cleanup.closeEntry=false)',
        '    (hCloseNative : native resources.cleanup.closeEntry=some resources.cleanup.closeRuntime)',
        f'    (hFreeEntry : ∀ e frame hbx hn live, (resources.contexts e frame hbx hn live).call.entry=Int64.ofNat (bias+{free_address}))',
        '    (hFreeExternal : ∀ e frame hbx hn live, isExternal (resources.contexts e frame hbx hn live).call.entry=false)',
        '    (hFreeNative : ∀ e frame hbx hn live, native (resources.contexts e frame hbx hn live).call.entry=some (resources.contexts e frame hbx hn live).call.runtime)',
    ])
    application=('bias fsBase isExternal native owned d caller stop rep fd number path resources hQueryEntry hIOFields hText hTextOwned '
                 'hExternalCode hNativeCode hStop hQueryExternal hQueryNative hIOExternal hIONative hHeartbeatExternal '
                 'hHeartbeatNative hDecoderEntry hDecoderExternal hDecoderNative hCloseEntry hCloseExternal hCloseNative '
                 'hFreeEntry hFreeExternal hFreeNative')
    post='(fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧ rep final.data.dmem value number path)'
    lines.extend([
        'theorem mmap_cleanup_runs',*parameters,
        f'    : runsWith (optionalCpuEngine {cpu}) stop {post} 34 ⟨d,{base}⟩ := by',
        f"  let inputs := resources.cleanup.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {offset} fsBase",
        f'    {selector} isExternal native owned d {base} stop fd number {query_args} {close_args}',
        '    (by decide) mochi_mmap_open_placement rfl hText mmap_cleanup_count',
        '    mmap_cleanup_query_code mmap_cleanup_args_code mmap_cleanup_save_code mmap_cleanup_close_code',
        '    (hQueryEntry.trans (mmap_cleanup_query_target bias))',
        '    (by simpa only [Int64.add_assoc] using hCloseEntry.trans (mmap_cleanup_close_target bias))',
        '    (by',
        '      intro offset hOffset',
        f'      have h := constructor_scalar_excluded bias ({offset}+offset) (by omega)',
        '      simpa only [Int64.ofNat_add,Int64.add_assoc] using h)',
        '    hExternalCode hNativeCode hStop hQueryExternal hQueryNative hCloseExternal hCloseNative',
        f'  apply inputs.continue (optionalCpuEngine {cpu}) owned fsBase d {base} stop fd number 28 _',
        '  intro e frame hbx hn live',
        f'  have text := TextLoaded.frame image {text_offset} {text_address} {text_size} bias owned d.dmem e.dmem hText hTextOwned frame.memory',
        '  have run := free_error_runs bias fsBase isExternal native owned e caller stop rep number path',
        '  rw [← mmap_cleanup_free_base bias] at run',
        '  have tail := run',
        '    (resources.contexts e frame hbx hn live) (hFreeEntry e frame hbx hn live) (hIOFields e frame hbx hn live)',
        '    text hTextOwned hExternalCode hNativeCode hStop (hFreeExternal e frame hbx hn live) (hFreeNative e frame hbx hn live)',
        '    (hIOExternal e frame hbx hn live) (hIONative e frame hbx hn live) (hHeartbeatExternal e frame hbx hn live) (hHeartbeatNative e frame hbx hn live)',
        '    (hDecoderEntry e frame hbx hn live) (hDecoderExternal e frame hbx hn live) (hDecoderNative e frame hbx hn live)',
        '  apply runsWith_post_mono ?_ tail',
        '  intro final result',
        '  obtain ⟨value,hIO,hRep⟩ := result',
        '  exact ⟨value,hIO.memory_frame frame.memory,hRep⟩',
    ])
    reports.append('mmap_cleanup_runs')
    world_post = ('(fun final => final.cpu.pc=stop ∧ '
                  '(∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ '
                  'final.world=world)')
    lines.extend([
        'theorem mmap_cleanup_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {world_post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact runsWith_optional_world {cpu} external stop _ 34 ⟨d,{base}⟩ world',
        f'    (mmap_cleanup_runs {application})',
        'theorem mmap_cleanup_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {world_post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (mmap_cleanup_complete_loaded {application} external world)',
        'theorem mmap_cleanup_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ value, IOObjectReturn owned d.dmem caller true value final.cpu ∧ rep final.cpu.data.dmem value number path) ∧ final.world=() := by',
        f'  have hComplete := mmap_cleanup_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['mmap_cleanup_complete_loaded','mmap_cleanup_safe_loaded','mmap_cleanup_witness_loaded'])
    return lines,reports


def header_copy_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,_,text_offset,text_address,text_size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    large='true' if body[20]==0xb8 else 'false'
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    qwords=dispatch+(285 if large=='true' else 279)
    dwords=dispatch+(413 if large=='true' else 407)
    tiny=dispatch+(342 if large=='true' else 336)
    close=dispatch+(37 if large=='true' else 39)
    base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    close_base=f'(headerCopyClose {large} {base})'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary {large} {base}) (headerTiny {large} {base}) {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    lines=[
        f'theorem header_copy_counts : {dispatch}+29 ≤ {size} ∧ {qwords}+57 ≤ {size} ∧ {dwords}+24 ≤ {size} ∧ {tiny}+37 ≤ {size} := by decide',
    ]
    reports=['header_copy_counts']
    for label,offset,count,code in [
        ('dispatch',dispatch,29,'headerDispatchBytes '+large),
        ('qwords',qwords,57,'mapHeaderBulkBytes '+large),
        ('dwords',dwords,24,'mapHeaderSmallBytes '+large),
        ('tiny',tiny,37,'mapHeaderTinyBytes '+large),
    ]:
        lines.append(f'theorem header_copy_{label}_code : image.slice ({file_offset}+{offset}) {count}={code} := by decide')
        reports.append('header_copy_'+label+'_code')
    for label,point,offset in [
        ('qwords',f'mapHeaderDispatchTarget {large} {base}',qwords),
        ('dwords',f'mapHeaderFourTarget {large} ({base}+10)',dwords),
        ('tiny',f'mapHeaderNonzeroTarget {large} ({base}+20)',tiny),
    ]:
        lines.extend([
            f'theorem header_copy_{label}_base (bias : Nat) : {point}=Int64.ofNat (bias+{address}+{offset}) := by',
            f'  have h : {point.replace("bias+","")}=Int64.ofNat ({address}+{offset}) := by decide',
            f'  simpa only [mapHeaderDispatchTarget,mapHeaderFourTarget,mapHeaderNonzeroTarget,Bool.false_eq_true,ite_false,ite_true,Int64.ofNat_add,Int64.add_assoc] using',
            '    congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        ])
        reports.append('header_copy_'+label+'_base')
    for label,length,relative,point in [
        ('dispatch',29,0,'pc'),
        ('qwords',57,285 if large=='true' else 279,f'mapHeaderDispatchTarget {large} pc'),
        ('dwords',24,413 if large=='true' else 407,f'mapHeaderFourTarget {large} (pc+10)'),
        ('tiny',37,342 if large=='true' else 336,f'mapHeaderNonzeroTarget {large} (pc+20)'),
    ]:
        end=37 if large=='true' else 39
        lines.extend([
            f'theorem header_copy_{label}_stop (pc : Int64) (offset : Nat) (hOffset : offset < {length}) :',
            f'    {point}+.ofNat offset ≠ headerCopyClose {large} pc := by',
        ])
        if relative==0:
            lines.append(f'  simpa only [headerCopyClose,Bool.false_eq_true,ite_false,ite_true] using code_offset_ne pc offset {end} (by omega) (by decide)')
        else:
            lines.extend([
                f'  have h := (code_offset_ne pc {end} ({relative}+offset) (by omega) (by omega)).symm',
                f'  simpa only [headerCopyClose,mapHeaderDispatchTarget,mapHeaderFourTarget,mapHeaderNonzeroTarget,Bool.false_eq_true,ite_false,ite_true,Int64.ofNat_add,Int64.add_assoc,',
                '    show (Int64.ofNat 10 : Int64)=10 by rfl,show (Int64.ofNat 20 : Int64)=20 by rfl,',
                f'    show (10+Int64.ofNat {relative-10} : Int64)=Int64.ofNat {relative} by decide,',
                f'    show (20+Int64.ofNat {relative-20} : Int64)=Int64.ofNat {relative} by decide] using h',
            ])
        reports.append('header_copy_'+label+'_stop')
    parameters=[
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d : MachineData) (byte : Nat → UInt8)',
        f'    (resources : HeaderCopyRuntimeResources owned {large} d {base} byte)',
        f'    (hText : TextLoaded image {text_offset} {text_address} {text_size} bias d.dmem)',
    ]
    application='bias fsBase isExternal native owned d byte resources hText'
    lines.extend([
        'theorem header_copy_inputs',*parameters,
        f'    : HeaderCopyInputs (optionalCpuEngine {cpu}) owned {large} fsBase d {base} {close_base} byte := by',
        f"  exact HeaderCopyRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch} {qwords} {dwords} {tiny} fsBase",
        f'    {selector} isExternal native owned {large} d {base} {close_base} byte resources',
        '    mochi_mmap_open_placement rfl (header_copy_qwords_base bias) (header_copy_dwords_base bias) (header_copy_tiny_base bias)',
        '    hText header_copy_counts.1 header_copy_counts.2.1 header_copy_counts.2.2.1 header_copy_counts.2.2.2',
        '    header_copy_dispatch_code header_copy_qwords_code header_copy_dwords_code header_copy_tiny_code',
        f'    (header_copy_dispatch_stop {base}) (header_copy_qwords_stop {base}) (header_copy_dwords_stop {base}) (header_copy_tiny_stop {base})',
    ])
    reports.append('header_copy_inputs')
    post=f'(fun final => final.cpu.pc={close_base} ∧ HeaderCopyResult owned d byte final.cpu.data ∧ final.world=world)'
    lines.extend([
        'theorem header_copy_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  let inputs := header_copy_inputs {application}',
        f'  apply runsWith_optional_world {cpu} external {close_base} (fun final => HeaderCopyResult owned d byte final.data) 21 ⟨d,{base}⟩ world',
        f'  apply inputs.continue (optionalCpuEngine {cpu}) owned {large} fsBase d {base} {close_base} byte 0 (fun final => HeaderCopyResult owned d byte final.data)',
        '  intro e result',
        '  simp only [runsWith,ite_true]',
        '  exact result',
        'theorem header_copy_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (header_copy_complete_loaded {application} external world)',
        'theorem header_copy_witness_loaded',*parameters,
        f'    : ∃ final : WorldState Unit, final.cpu.pc={close_base} ∧ HeaderCopyResult owned d byte final.cpu.data ∧ final.world=() := by',
        f'  have hComplete := header_copy_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['header_copy_complete_loaded','header_copy_safe_loaded','header_copy_witness_loaded'])
    return lines,reports


def io_header_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    args=body.index(bytes.fromhex('48b9010000001000010048895808488908'))-19
    heartbeat=args-5
    allocation_address=address+args+10+struct.unpack('<i',body[args+6:args+10])[0]
    heartbeat_address=address+heartbeat+5+struct.unpack('<i',body[heartbeat+1:heartbeat+5])[0]
    base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    args_base=f'(Int64.ofNat (bias+{address}+{args}))'
    heartbeat_base=f'(Int64.ofNat (bias+{address}+{heartbeat}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {base}) (headerTiny false {base}) {selector} isExternal native)'
    lines=[]
    reports=[]
    for label,offset,relative in [('args',args,75),('heartbeat',heartbeat,70)]:
        point=f'(Int64.ofNat (bias+{address}+{offset}))'
        lines.extend([
            f'theorem io_header_{label}_base (bias : Nat) : {point}=headerCopyClose false {base}+{relative} := by',
            f'  have h : Int64.ofNat ({address}+{offset})=headerCopyClose false (Int64.ofNat ({address}+{dispatch}))+{relative} := by decide',
            '  simpa only [headerCopyClose,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc] using',
            '    congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        ])
        reports.append('io_header_'+label+'_base')
    for label,entry in [('allocation',allocation_address),('heartbeat',heartbeat_address)]:
        lines.extend([
            f'theorem io_header_{label}_outside (bias : Nat) :',
            f'    headerOrdinary false {base} (Int64.ofNat (bias+{entry}))=false ∧ headerTiny false {base} (Int64.ofNat (bias+{entry}))=false := by',
            '  simp only [headerOrdinary,headerTiny,Bool.false_eq_true,ite_false,Bool.or_eq_false_iff]',
            '  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩',
        ])
        for relative,length in [(0,29),(279,57),(407,24),(336,37)]:
            window_address=address+dispatch+relative
            assert entry+1 <= window_address or window_address+length <= entry
            direction='before' if entry+1 <= window_address else 'after'
            lines.extend([
                f'  · have h := instructionWindow_relocated_{direction} bias {entry} ({address}+{dispatch}+{relative}) {length} (by decide) (by decide)',
                '    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using h',
            ])
        reports.append('io_header_'+label+'_outside')
    original,_=io_certificate_lines(data,hints)
    first=original.index('noncomputable def io_success_inputs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : IOFinishInputs'))
    parameters=original[first:last]
    application=('bias fsBase isExternal native owned before d caller classPointer map mapped size byte stop resources '
                 'hFields hText hExternalCode hNativeCode hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative')
    lines.extend([
        'noncomputable def io_header_inputs',*parameters,
        f'    : IOFinishInputs (optionalCpuEngine {cpu}) owned false fsBase before d caller classPointer map mapped size byte stop {heartbeat_base} := by',
        f'  let inputs := io_success_inputs {application}',
        f'  apply inputs.with_header_cpu fsBase {selector} isExternal native {base}',
        f'    owned before d caller classPointer map mapped size byte stop {heartbeat_base}',
        '  · exact io_header_args_base bias',
        '  · exact io_header_heartbeat_base bias',
        '  · change headerOrdinary false '+base+' resources.entry=false',
        '    simpa only [hFields.1] using (io_header_allocation_outside bias).1',
        '  · change headerTiny false '+base+' resources.entry=false',
        '    simpa only [hFields.1] using (io_header_allocation_outside bias).2',
        '  · change headerOrdinary false '+base+' resources.heartbeatEntry=false',
        '    simpa only [hFields.2] using (io_header_heartbeat_outside bias).1',
        '  · change headerTiny false '+base+' resources.heartbeatEntry=false',
        '    simpa only [hFields.2] using (io_header_heartbeat_outside bias).2',
    ])
    reports.append('io_header_inputs')
    post='(fun final => final.cpu.pc=stop ∧ MappedIOObjectReturn owned before.dmem caller d.regs.rbx classPointer map mapped size byte final.cpu ∧ final.world=world)'
    lines.extend([
        'theorem io_header_complete_loaded {World : Type}',*parameters,
        '    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)',
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{heartbeat_base}⟩,world⟩ := by',
        f'  let inputs := io_header_inputs {application}',
        f'  exact runsWith_optional_world {cpu} external stop _ 20 ⟨d,{heartbeat_base}⟩ world',
        f'    (inputs.complete (optionalCpuEngine {cpu}) owned false fsBase before d caller classPointer map mapped size byte stop {heartbeat_base} hExternal)',
        'theorem io_header_safe_loaded {World : Type}',*parameters,
        '    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)',
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{heartbeat_base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (io_header_complete_loaded {application} hExternal external world)',
        'theorem io_header_witness_loaded',*parameters,
        '    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)',
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        MappedIOObjectReturn owned before.dmem caller d.regs.rbx classPointer map mapped size byte final.cpu ∧ final.world=() := by',
        f'  have hComplete := io_header_complete_loaded (World := Unit) {application} hExternal (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['io_header_complete_loaded','io_header_safe_loaded','io_header_witness_loaded'])
    return lines,reports


def close_header_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    close_offset=body.index(bytes.fromhex('bf18000000'))-19
    base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    close_base=f'(Int64.ofNat (bias+{address}+{close_offset}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {base}) (headerTiny false {base}) {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    original,_=close_vex_certificate_lines(data,hints)
    first=original.index('noncomputable def close_block_inputs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : CloseVexInputs'))
    parameters=original[first:last]
    application=('bias fsBase isExternal native owned d caller classPointer mapped size byte stop resources hEntry hExternalFields '
                 'hIOFields hText hTextOwned hExternalCode hNativeCode hStop hEntryExternal hEntryNative hExternalExternal '
                 'hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative hCloseEntry hCloseEntryExternal hCloseEntryNative')
    lines=[
        f'theorem close_header_copy_base (bias : Nat) : {close_base}=headerCopyClose false {base} := by',
        f'  have h : Int64.ofNat ({address}+{close_offset})=headerCopyClose false (Int64.ofNat ({address}+{dispatch})) := by decide',
        '  simpa only [headerCopyClose,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc] using',
        '    congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        'noncomputable def close_header_inputs',*parameters,
        f'    : CloseVexInputs (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {close_base} stop := by',
        f'  let inputs := close_block_inputs {application}',
        f'  refine inputs.with_header_dispatch fsBase {selector} isExternal native {base}',
        f'    owned d caller classPointer mapped size byte {close_base} stop (close_header_copy_base bias) ?_ ?_ ?_ ?_ ?_ ?_',
        '  · change native resources.entry ≠ none',
        '    rw [hCloseEntryNative]',
        '    simp',
        '  · intro afterClose closeFrame closeLive',
        '    change native (resources.contexts afterClose closeFrame closeLive).entry ≠ none',
        '    rw [hEntryNative afterClose closeFrame closeLive]',
        '    simp',
        '  · intro afterClose closeFrame closeLive e frame live',
        '    change native ((resources.contexts afterClose closeFrame closeLive).contexts e frame live).entry ≠ none',
        '    rw [hExternalNative afterClose closeFrame closeLive e frame live]',
        '    simp',
        '  · intro afterClose closeFrame closeLive e frame live after represented',
        '    change native (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after represented).entry ≠ none',
        '    rw [hIONative afterClose closeFrame closeLive e frame live after represented]',
        '    simp',
        '  · intro afterClose closeFrame closeLive e frame live after represented',
        '    change native (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after represented).heartbeatEntry ≠ none',
        '    rw [hIOHeartbeatNative afterClose closeFrame closeLive e frame live after represented]',
        '    simp',
        '  · intro state present',
        f"    exact headerCpu_native_preserved image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch} {base} fsBase",
        f'      {selector} isExternal native (by decide) mochi_mmap_open_placement rfl (by decide) hNativeCode state present',
    ]
    reports=['close_header_copy_base','close_header_inputs']
    post='(fun final => final.cpu.pc=stop ∧ (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=world)'
    lines.extend([
        'theorem close_header_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{close_base}⟩,world⟩ := by',
        f'  let inputs := close_header_inputs {application}',
        f'  exact runsWith_optional_world {cpu} external stop _ 37 ⟨d,{close_base}⟩ world',
        f'    (inputs.complete (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {close_base} stop)',
        'theorem close_header_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{close_base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (close_header_complete_loaded {application} external world)',
        'theorem close_header_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final.cpu) ∧ final.world=() := by',
        f'  have hComplete := close_header_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['close_header_complete_loaded','close_header_safe_loaded','close_header_witness_loaded'])
    return lines,reports


def header_vex_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,_,text_offset,text_address,text_size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    close_offset=dispatch+39
    class_offset=close_offset+7
    slot_address=address+class_offset+7+struct.unpack('<i',body[class_offset+3:class_offset+7])[0]
    base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    slot=f'(Int64.ofNat (bias+{slot_address}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {base}) (headerTiny false {base}) {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    original,_=close_header_certificate_lines(data,hints)
    first=original.index('noncomputable def close_header_inputs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : CloseVexInputs'))
    parameters=[]
    for p in original[first:last]:
        p=p.replace('(byte : BitVec 64 → UInt8)','(byte : Nat → UInt8)')
        if p.startswith('    (resources :'):
            p=f'    (resources : HeaderVexRuntimeResources owned fsBase d caller classPointer mapped size byte {base} {slot} stop)'
        elif 'resources' in p:
            name,statement=p[5:-1].split(' : ',1)
            statement=statement.replace('resources','(resources.contexts copied copiedResult)')
            p='    ('+name+' : ∀ copied copiedResult, '+statement+')'
        parameters.append(p)
    application=('bias fsBase isExternal native owned d caller classPointer mapped size byte stop resources hEntry hExternalFields '
                 'hIOFields hText hTextOwned hExternalCode hNativeCode hStop hEntryExternal hEntryNative hExternalExternal '
                 'hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative hCloseEntry hCloseEntryExternal hCloseEntryNative')
    extended='(fun p => owned p ∨ ∃ i, i < 16 ∧ p=d.regs.r13.toBitVec+16#64+BitVec.ofNat 64 i)'
    lines=[
        'noncomputable def header_vex_inputs',*parameters,
        f'    : HeaderVexInputs (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop := by',
        f'  have ordinaryOutside (point : Int64) (selected : headerOrdinary false {base} point=true) : point ≠ stop := by',
        '    intro equal',
        f"    exact hStop (equal ▸ headerOrdinary_shim image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch} {base} point",
        '      (by decide) mochi_mmap_open_placement rfl (by decide) selected)',
        f'  have tinyOutside (point : Int64) (selected : headerTiny false {base} point=true) : point ≠ stop := by',
        '    intro equal',
        f"    exact hStop (equal ▸ headerTiny_shim image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch} {base} point",
        '      (by decide) mochi_mmap_open_placement rfl (by decide) selected)',
        f"  let copy := resources.copy.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch} {dispatch+279} {dispatch+407} {dispatch+336} fsBase",
        f'    {selector} isExternal native owned false d {base} stop byte',
        '    mochi_mmap_open_placement rfl (header_copy_qwords_base bias) (header_copy_dwords_base bias) (header_copy_tiny_base bias)',
        '    hText header_copy_counts.1 header_copy_counts.2.1 header_copy_counts.2.2.1 header_copy_counts.2.2.2',
        '    header_copy_dispatch_code header_copy_qwords_code header_copy_dwords_code header_copy_tiny_code',
        f'    (fun offset h => ordinaryOutside _ (headerOrdinary_dispatch false {base} offset h))',
        f'    (fun offset h => ordinaryOutside _ (headerOrdinary_qwords false {base} offset h))',
        f'    (fun offset h => ordinaryOutside _ (headerOrdinary_dwords false {base} offset h))',
        f'    (fun offset h => tinyOutside _ (headerTiny_inside false {base} offset h))',
        '  refine {copy := copy,contexts := ?_}',
        '  intro copied copiedResult',
        f'  have currentText := TextLoaded.frame image {text_offset} {text_address} {text_size} bias owned d.dmem copied.dmem hText hTextOwned copiedResult.memory',
        f'  have finish := close_header_inputs bias fsBase isExternal native {extended} copied caller classPointer mapped size (fun i => byte i.toNat) stop',
        '  rw [close_header_copy_base bias] at finish',
        '  exact finish (resources.contexts copied copiedResult) (hEntry copied copiedResult) (hExternalFields copied copiedResult)',
        '    (hIOFields copied copiedResult) currentText (fun i hi => Or.inl (hTextOwned i hi)) hExternalCode hNativeCode hStop',
        '    (hEntryExternal copied copiedResult) (hEntryNative copied copiedResult)',
        '    (hExternalExternal copied copiedResult) (hExternalNative copied copiedResult)',
        '    (hIOExternal copied copiedResult) (hIONative copied copiedResult)',
        '    (hIOHeartbeatExternal copied copiedResult) (hIOHeartbeatNative copied copiedResult)',
        '    (hCloseEntry copied copiedResult) (hCloseEntryExternal copied copiedResult) (hCloseEntryNative copied copiedResult)',
    ]
    reports=['header_vex_inputs']
    post='(fun final => final.cpu.pc=stop ∧ (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size (fun i => byte i.toNat) final.cpu) ∧ final.world=world)'
    lines.extend([
        'theorem header_vex_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  let inputs := header_vex_inputs {application}',
        f'  exact runsWith_optional_world {cpu} external stop _ 58 ⟨d,{base}⟩ world',
        f'    (inputs.complete (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop)',
        'theorem header_vex_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (header_vex_complete_loaded {application} external world)',
        'theorem header_vex_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size (fun i => byte i.toNat) final.cpu) ∧ final.world=() := by',
        f'  have hComplete := header_vex_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['header_vex_complete_loaded','header_vex_safe_loaded','header_vex_witness_loaded'])
    return lines,reports


def header_prepare_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    offset=dispatch-16
    close_offset=dispatch+39
    class_offset=close_offset+7
    slot_address=address+class_offset+7+struct.unpack('<i',body[class_offset+3:class_offset+7])[0]
    copy_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    slot=f'(Int64.ofNat (bias+{slot_address}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {copy_base}) (headerTiny false {copy_base}) {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    original,_=header_vex_certificate_lines(data,hints)
    first=original.index('noncomputable def header_vex_inputs')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    : HeaderVexInputs'))
    parameters=[]
    for p in original[first:last]:
        if p.startswith('    (resources :'):
            p=f'    (resources : HeaderPrepareRuntimeResources owned fsBase d caller classPointer mapped size byte {base} {slot} stop)'
        elif 'resources' in p:
            name,statement=p[5:-1].split(' : ',1)
            statement=statement.replace('resources','(resources.contexts prepared prepRegs prepMemory prepVectors prepFrame prepPointer)')
            p='    ('+name+' : ∀ prepared prepRegs prepMemory prepVectors prepFrame prepPointer, '+statement+')'
        parameters.append(p)
    application=('bias fsBase isExternal native owned d caller classPointer mapped size byte stop resources hEntry hExternalFields '
                 'hIOFields hText hTextOwned hExternalCode hNativeCode hStop hEntryExternal hEntryNative hExternalExternal '
                 'hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative hCloseEntry hCloseEntryExternal hCloseEntryNative')
    extended='(fun p => owned p ∨ ∃ i, i < 8 ∧ p=d.regs.r13.toBitVec+BitVec.ofNat 64 i)'
    lines=[
        f'theorem header_prepare_count : {offset}+16 ≤ {size} := by decide',
        f'theorem header_prepare_code : image.slice ({file_offset}+{offset}) 16=mapHeaderPrepareBytes := by decide',
        f'theorem header_prepare_copy_base (bias : Nat) : {base}+16={copy_base} := by',
        f'  have h : Int64.ofNat ({address}+{offset})+16=Int64.ofNat ({address}+{dispatch}) := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) h',
        'noncomputable def header_prepare_inputs',*parameters,
        f'    : HeaderPrepareVexInputs (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop := by',
        f'  have scope (index : Nat) (bound : index < 16) : ShimAddress image bias ({base}+.ofNat index) := by',
        f"    have h := shim_symbol_span image bias {list(b'mochi_mmap_open')} {indexes} {record} (by decide) mochi_mmap_open_placement ({offset}+index) (by",
        f'      change {offset}+index < {size}',
        '      omega)',
        '    simpa only [Int64.ofNat_add,Int64.add_assoc] using h',
        f'  have loaded : BytesAt d.dmem {base}.toBitVec mapHeaderPrepareBytes := by',
        f"    have h := symbol_fragment_loaded image {list(b'mochi_mmap_open')} {indexes} {record} bias {offset} 16 d.dmem mochi_mmap_open_placement hText header_prepare_count",
        "    simpa only [Int64.toBitVec_ofNat',header_prepare_code] using h",
        '  refine {',
        '    oldWord := resources.oldWord',
        '    code := ?_',
        '    bytes := loaded',
        '    codeOwned := resources.codeOwned',
        '    separate := resources.separate',
        '    distinct := ?_',
        '    slot := resources.slot',
        '    contexts := ?_',
        '  }',
        '  · intro e index member hBytes',
        '    have bound : index < 16 := by simp at member; omega',
        f'    have same := headerCpu_before fsBase {selector} isExternal native {base} e index bound',
        '    rw [header_prepare_copy_base bias] at same',
        '    rw [same]',
        f'    have mode : {selector} ({base}+.ofNat index)=false := by',
        f'      have h := constructor_scalar_excluded bias ({offset}+index) (by omega using header_prepare_count)',
        '      simpa only [Int64.ofNat_add,Int64.add_assoc] using h',
        f'    rw [shimCpu_mixed fsBase {selector} isExternal native _ mode (hExternalCode _ (scope index bound)) (hNativeCode _ (scope index bound))]',
        '    simp only [List.mem_cons,List.not_mem_nil,or_false] at member',
        '    rcases member with rfl | rfl | rfl | rfl <;>',
        f'      exact constructor_scalar_at (fetchG fsBase) e {base} mapHeaderPrepareBytes _ hBytes',
        '        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)',
        '  · intro index member equal',
        '    have bound : index < 16 := by simp at member; omega',
        '    exact hStop (equal ▸ scope index bound)',
        '  · intro prepared prepRegs prepMemory prepVectors prepFrame prepPointer',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem prepared.dmem hText hTextOwned prepFrame',
        f'    have finish := header_vex_inputs bias fsBase isExternal native {extended} prepared caller classPointer mapped size byte stop',
        '    rw [← header_prepare_copy_base bias] at finish',
        '    rw [← header_prepare_copy_base bias]',
        '    exact finish (resources.contexts prepared prepRegs prepMemory prepVectors prepFrame prepPointer)',
        '      (hEntry prepared prepRegs prepMemory prepVectors prepFrame prepPointer) (hExternalFields prepared prepRegs prepMemory prepVectors prepFrame prepPointer)',
        '      (hIOFields prepared prepRegs prepMemory prepVectors prepFrame prepPointer) currentText (fun i hi => Or.inl (hTextOwned i hi)) hExternalCode hNativeCode hStop',
        '      (hEntryExternal prepared prepRegs prepMemory prepVectors prepFrame prepPointer) (hEntryNative prepared prepRegs prepMemory prepVectors prepFrame prepPointer)',
        '      (hExternalExternal prepared prepRegs prepMemory prepVectors prepFrame prepPointer) (hExternalNative prepared prepRegs prepMemory prepVectors prepFrame prepPointer)',
        '      (hIOExternal prepared prepRegs prepMemory prepVectors prepFrame prepPointer) (hIONative prepared prepRegs prepMemory prepVectors prepFrame prepPointer)',
        '      (hIOHeartbeatExternal prepared prepRegs prepMemory prepVectors prepFrame prepPointer) (hIOHeartbeatNative prepared prepRegs prepMemory prepVectors prepFrame prepPointer)',
        '      (hCloseEntry prepared prepRegs prepMemory prepVectors prepFrame prepPointer) (hCloseEntryExternal prepared prepRegs prepMemory prepVectors prepFrame prepPointer) (hCloseEntryNative prepared prepRegs prepMemory prepVectors prepFrame prepPointer)',
    ]
    lines=[line.replace('(by omega using header_prepare_count)','(by omega)') for line in lines]
    reports=['header_prepare_count','header_prepare_code','header_prepare_copy_base','header_prepare_inputs']
    post='(fun final => final.cpu.pc=stop ∧ (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size (fun i => byte i.toNat) final.cpu) ∧ final.world=world)'
    lines.extend([
        'theorem header_prepare_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  let inputs := header_prepare_inputs {application}',
        f'  exact runsWith_optional_world {cpu} external stop _ 62 ⟨d,{base}⟩ world',
        f'    (inputs.complete (optionalCpuEngine {cpu}) owned fsBase d caller classPointer mapped size byte {base} stop)',
        'theorem header_prepare_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (header_prepare_complete_loaded {application} external world)',
        'theorem header_prepare_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size (fun i => byte i.toNat) final.cpu) ∧ final.world=() := by',
        f'  have hComplete := header_prepare_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ hComplete',
    ])
    reports.extend(['header_prepare_complete_loaded','header_prepare_safe_loaded','header_prepare_witness_loaded'])
    return lines,reports


def mmap_header_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    args=body.index(bytes.fromhex('4531c931ff4189d8b901000000ba010000004c89e6'))
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    raw=list(body[args+22:args+26])
    raw_args=' '.join('( '+str(byte)+' : UInt8)' for byte in raw)
    root=f'(Int64.ofNat (bias+{address}))'
    absolute_base=f'(Int64.ofNat (bias+{address}+{args}))'
    base=absolute_base
    header=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header}) (headerTiny false {header}) {selector} isExternal native)'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    original,_=mmap_certificate_lines(data,hints)
    first=original.index('theorem mmap_shim_complete_loaded {World : Type}')+1
    last=next(index for index in range(first,len(original)) if original[index].startswith('    (external :'))
    parameters=original[first:last]
    application='fsBase isExternal native owned d bias bytes fd resources hEntry hText hExternalCode hNativeCode hExternalEntry hNativeEntry'
    lines=[
        'attribute [local irreducible] headerCpu headerOrdinary headerTiny image',
        'noncomputable def mmap_header_inputs',*parameters,
        f'    : MmapWorldInputs {cpu} owned false fsBase d {base} bytes fd := by',
        f"  let inputs : MmapWorldInputs (shimCpu fsBase {selector} isExternal native) owned false fsBase d {base} bytes fd := MmapRuntimeResources.shim_inputs_from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {args} fsBase",
        f'    {selector} isExternal native owned false d {base} bytes fd resources {raw_args}',
        '    (by decide) mochi_mmap_open_placement hText rfl mmap_span mmap_args_code mmap_call_code mmap_result_code',
        '    (by simpa only [Int64.ofNat_add,Int64.add_assoc] using hEntry.trans (mmap_native_target bias)) hExternalCode hNativeCode',
        '    (by',
        '      intro offset hOffset',
        f'      have h := constructor_scalar_excluded bias ({args}+offset) (by omega)',
        '      simpa only [Int64.ofNat_add,Int64.add_assoc] using h)',
        '    hExternalEntry hNativeEntry',
        f'  have joined := inputs.with_header_dispatch fsBase {selector} isExternal native {root} {header} {dispatch} {args}',
        f'    owned false d {base} bytes fd (by simp only [Int64.ofNat_add,Int64.add_assoc]) (by simp only [Int64.ofNat_add,Int64.add_assoc]) (by decide) (by decide)',
        '    (by change native resources.entry ≠ none; rw [hNativeEntry]; simp)',
        '    (by',
        '      intro state present',
        f"      apply headerCpu_native_preserved image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch}",
        f'        {header} fsBase {selector} isExternal native (by decide) mochi_mmap_open_placement',
        '        _ (by decide) hNativeCode state present',
        '      simp only [Int64.ofNat_add])',
        '  exact joined',
    ]
    reports=['mmap_header_inputs']
    pc=f'(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64 then mmapResultTarget false ({base}+26) else {base}+36)'
    post=f'(fun t => ∃ af : Bool, t.cpu.pc={pc} ∧ LibcMmapReturn owned resources.live resources.errnoAddress bytes (nearCallData (mmapArgsData d af) ({base}+26)) t.cpu ∧ t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧ t.world=world)'
    lines.extend([
        'theorem mmap_header_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  have hLive : (mmap_header_inputs {application}).live=resources.live := rfl',
        f'  have hErrno : (mmap_header_inputs {application}).errnoAddress=resources.errnoAddress := rfl',
        f'  have completed := (mmap_header_inputs {application}).classify {cpu} owned false fsBase d {base} bytes fd external world',
        '  rw [hLive,hErrno] at completed',
        '  exact completed',
        'theorem mmap_header_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (mmap_header_complete_loaded {application} external world)',
        'theorem mmap_header_witness_loaded',*parameters,
        '    : ∃ final : MachineState, ∃ af : Bool,',
        f'      final.pc={pc.replace("t.cpu","final")} ∧',
        f'      LibcMmapReturn owned resources.live resources.errnoAddress bytes (nearCallData (mmapArgsData d af) ({base}+26)) final ∧',
        '      final.data.status.zf=(final.data.regs.rax.toBitVec == 0xffffffffffffffff#64) := by',
        f'  have completed := mmap_header_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        '  obtain ⟨final,af,hPC,hReturn,hZF,_⟩ := eventually_world_witness',
        f'    {cpu} (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ completed',
        '  exact ⟨final.cpu,af,hPC,hReturn,hZF⟩',
    ])
    reports.extend(['mmap_header_complete_loaded','mmap_header_safe_loaded','mmap_header_witness_loaded'])
    return ['section']+lines+['end'],reports


def error_header_certificate_lines(data, hints):
    hint = hints['mochi_mmap_open']
    file_offset, address, size, *_ = hint['placement']
    body = data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch = body.index(bytes.fromhex('4183fc080f83'))
    words = body.index(bytes.fromhex('48b9010000001000010148895808488908'))
    args = words-19
    heartbeat_offset = args-5
    base = f'(Int64.ofNat (bias+{address}+{dispatch}))'
    heartbeat = f'(Int64.ofNat (bias+{address}+{heartbeat_offset}))'
    selector = f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu = f'(headerCpu fsBase (headerOrdinary false {base}) (headerTiny false {base}) {selector} isExternal native)'
    record = '⟨'+','.join(map(str, hint['placement']))+'⟩'
    indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    original, _ = error_io_certificate_lines(data, hints)
    start = original.index('noncomputable def error_io_inputs')+1
    end = next(index for index in range(start, len(original)) if original[index].startswith('    : ErrorHeartbeatInputs'))
    parameters = original[start:end]
    application = ('bias fsBase isExternal native owned d caller stop resources '
                   'hFields hText hExternalCode hNativeCode hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative')
    lines = [
        'attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        'noncomputable def error_header_inputs', *parameters,
        f'    : ErrorHeartbeatInputs (optionalCpuEngine {cpu}) owned false fsBase d caller stop {heartbeat} := by',
        f'  let inputs := error_io_inputs {application}',
        f'  refine inputs.with_header_dispatch fsBase {selector} isExternal native {base}',
        f'    owned false d caller stop {heartbeat} ?_ ?_ ?_ ?_ ?_',
        f'  · change Int64.ofNat (bias+{address}+{args})=headerCopyClose false {base}+154',
        '    simp only [headerCopyClose,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc]',
        '    rfl',
        f'  · change {heartbeat}=headerCopyClose false {base}+149',
        '    simp only [headerCopyClose,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc]',
        '    rfl',
        '  · change native resources.entry ≠ none',
        '    rw [hEntryNative]; simp',
        '  · change native resources.heartbeatEntry ≠ none',
        '    rw [hHeartbeatNative]; simp',
        '  · intro state present',
        f"    exact headerCpu_native_preserved image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch}",
        f'      {base} fsBase {selector} isExternal native (by decide) mochi_mmap_open_placement rfl (by decide)',
        '      hNativeCode state present',
    ]
    post = '(fun final => final.cpu.pc=stop ∧ IOObjectReturn owned d.dmem caller true d.regs.rbx final.cpu ∧ final.world=world)'
    lines.extend([
        'theorem error_header_complete_loaded {World : Type}', *parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{heartbeat}⟩,world⟩ := by',
        f'  let inputs := error_header_inputs {application}',
        f'  exact runsWith_optional_world {cpu} external stop _ 19 ⟨d,{heartbeat}⟩ world',
        f'    (inputs.complete (optionalCpuEngine {cpu}) owned false fsBase d caller stop {heartbeat})',
        'theorem error_header_safe_loaded {World : Type}', *parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{heartbeat}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (error_header_complete_loaded {application} external world)',
        'theorem error_header_witness_loaded', *parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        IOObjectReturn owned d.dmem caller true d.regs.rbx final.cpu ∧ final.world=() := by',
        f'  have completed := error_header_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post h; exact False.elim h) _ _ completed',
    ])
    return ['section']+lines+['end'], ['error_header_inputs', 'error_header_complete_loaded', 'error_header_safe_loaded', 'error_header_witness_loaded']


def decode_header_certificate_lines(data, hints):
    hint = hints['mochi_mmap_open']
    file_offset, address, size, *_ = hint['placement']
    body = data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch = body.index(bytes.fromhex('4183fc080f83'))
    header_base = f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector = f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    old_cpu = f'(shimCpu fsBase {selector} isExternal native)'
    new_cpu = f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    lines, _ = decode_error_certificate_lines(data, hints)
    start = lines.index('theorem decoder_block_runs')
    text = '\n'.join(lines[start:])
    reports = []
    for suffix in ['runs', 'complete_loaded', 'safe_loaded', 'witness_loaded']:
        old = 'decoder_block_'+suffix
        new = 'decoder_header_'+suffix
        text = text.replace(old, new)
        reports.append(new)
    text = text.replace(old_cpu, new_cpu)
    text = text.replace('DecodeErrorRuntimeResources.complete_from_elf', 'DecodeErrorRuntimeResources.complete_header_from_elf', 1)
    text = text.replace(f'{selector} isExternal native owned false fsBase d caller', f'{selector} isExternal native owned fsBase d caller', 1)
    marker = '    _ _ _ _ hExternalCode hNativeCode hStop hEntryExternal hEntryNative hIOExternal hIONative hHeartbeatExternal hHeartbeatNative'
    assert text.count(marker) == 1
    text = text.replace(marker, marker+f'\n    {header_base} {dispatch} rfl (by decide)\n    (by simp only [headerCopyClose,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc]; rfl)', 1)
    return ['section', 'attribute [local irreducible] headerCpu headerOrdinary headerTiny']+text.splitlines()+['end'], reports


def header_window_lines(data, hints, offset, count, name):
    hint = hints['mochi_mmap_open']
    file_offset, address, _, *_ = hint['placement']
    body = data[file_offset:file_offset+hint['placement'][2]]
    dispatch = body.index(bytes.fromhex('4183fc080f83'))
    root = f'(Int64.ofNat (bias+{address}))'
    header_base = f'(Int64.ofNat (bias+{address}+{dispatch}))'
    base = f'(Int64.ofNat (bias+{address}+{offset}))'
    selector = f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu = f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    old_cpu = f'(shimCpu fsBase {selector} isExternal native)'
    lines = [
        f'theorem {name} (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool)',
        '    (native : Int64 → Option (MachineState → Effects)) (d : MachineData) (offset : Nat)',
        f'    (hOffset : offset < {count}) :',
        f'    optionalCpuEngine {cpu} ⟨d,{base}+.ofNat offset⟩=',
        f'      optionalCpuEngine {old_cpu} ⟨d,{base}+.ofNat offset⟩ := by',
    ]
    if offset+count <= dispatch:
        lines.extend([
            f'  have preserved := headerCpu_prefix fsBase {selector} isExternal native {root} d {dispatch} ({offset}+offset)',
            '    (by omega) (by decide)',
        ])
    else:
        relative = offset-dispatch
        lines.extend([
            f'  have preserved := headerCpu_offset_unchanged fsBase {selector} isExternal native {header_base} d ({relative}+offset)',
            '    (by omega) (by omega) (by omega) (by omega) (by omega)',
        ])
    if offset+count <= dispatch:
        start_point=f'{root}+.ofNat ({offset}+offset)'
    else:
        start_point=f'{header_base}+.ofNat ({offset-dispatch}+offset)'
    lines.extend([
        f'  have point : {start_point}={base}+.ofNat offset := by',
        '    rw [←Int64.ofNat_add,←Int64.ofNat_add]',
        '    congr 1',
        '    omega',
        '  rw [point] at preserved',
    ])
    if offset+count <= dispatch:
        lines.extend([
            f'  have hHeader : {header_base}={root}+.ofNat {dispatch} := by simp only [Int64.ofNat_add]',
            '  simpa only [←hHeader] using preserved',
        ])
    else:
        lines.append('  exact preserved')
    return lines, header_base, cpu, old_cpu


def error_route_header_certificate_lines(data, hints):
    hint = hints['mochi_mmap_open']
    file_offset, _, size, *_ = hint['placement']
    body = data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    original, _ = error_route_certificate_lines(data, hints)
    lines = ['section', 'attribute [local irreducible] headerCpu headerOrdinary headerTiny']
    reports = []
    routes = [
        ('open_error', bytes.fromhex('4889eeeba0')),
        ('mmap_error', bytes.fromhex('4889ee4489e7e91dffffff')),
        ('no_memory_error', bytes.fromhex('4889eebf0c000000e9e7feffff')),
    ]
    for index, (name, code) in enumerate(routes):
        offset = body.index(code)
        window_name = name+'_header_window'
        window, header_base, cpu, old_cpu = header_window_lines(data, hints, offset, len(code), window_name)
        lines.extend(window)
        reports.append(window_name)
        start = original.index('theorem '+name+'_runs')
        end = next((position for position in range(start+1,len(original)) if original[position].startswith('theorem '+routes[index+1][0]+'_count : ')),len(original)) if index+1 < len(routes) else len(original)
        text = '\n'.join(original[start:end])
        for suffix in ['runs','complete_loaded','safe_loaded','witness_loaded']:
            text=text.replace(name+'_'+suffix, name+'_header_'+suffix)
            reports.append(name+'_header_'+suffix)
        text=text.replace(old_cpu,cpu)
        text=text.replace('decoder_block_runs','decoder_header_runs')
        text=text.replace(name+'_route_from_elf',name+'_route_header_from_elf',1)
        marker=f'{name}_jump_code ?_ hExternalCode hNativeCode hStop ?_'
        assert text.count(marker)==1,name
        text=text.replace(marker,f'{name}_jump_code ?_ hExternalCode hNativeCode hStop {header_base}\n    ({window_name} bias fsBase isExternal native) ?_',1)
        lines.extend(text.splitlines())
    return lines+['end'],reports


def cleanup_header_certificate_lines(data, hints):
    hint = hints['mochi_mmap_open']
    file_offset, address, size, *_ = hint['placement']
    body = data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch = body.index(bytes.fromhex('4183fc080f83'))
    header_base = f'(Int64.ofNat (bias+{address}+{dispatch}))'
    markers = bytes.fromhex('89df448b20')
    stat_offset = body.index(markers)-5
    mmap_offset = body.index(markers,stat_offset+6)-5
    free_offset = body.index(bytes.fromhex('4889ee4489e7e91dffffff'))-8
    no_memory_offset = body.index(bytes.fromhex('4889eebf0c000000e9e7feffff'))-7
    lines = ['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']
    reports = []
    for stem, function, offset, count in [
        ('no_memory_cleanup',no_memory_cleanup_certificate_lines,no_memory_offset,7),
        ('free_error',free_error_certificate_lines,free_offset,8),
        ('stat_cleanup',stat_cleanup_certificate_lines,stat_offset,15),
        ('mmap_cleanup',mmap_cleanup_certificate_lines,mmap_offset,15),
    ]:
        original,_ = function(data,hints)
        start = original.index('theorem '+stem+'_runs')
        text = '\n'.join(original[start:])
        window_name = stem+'_header_window'
        window,_,cpu,old_cpu=header_window_lines(data,hints,offset,count,window_name)
        lines.extend(window)
        reports.append(window_name)
        for suffix in ['runs','complete_loaded','safe_loaded','witness_loaded']:
            text=text.replace(stem+'_'+suffix,stem+'_header_'+suffix)
            reports.append(stem+'_header_'+suffix)
        text=text.replace(old_cpu,cpu)
        for dependency in ['decoder_block','open_error','mmap_error','no_memory_error','free_error']:
            if dependency!=stem:
                text=text.replace(dependency+'_runs',('decoder_header' if dependency=='decoder_block' else dependency+'_header')+'_runs')
        scope=f'{header_base} {dispatch} rfl (by decide) ({window_name} bias fsBase isExternal native)'
        if count<15:
            text=text.replace('resources.call.continue_from_elf','resources.call.continue_header_from_elf',1)
            marker='hStop hEntryExternal hEntryNative 25 _ ?_'
            assert text.count(marker)==1,stem
            text=text.replace(marker,'hStop hEntryExternal hEntryNative\n    '+scope+' 25 _ ?_',1)
        else:
            text=text.replace('resources.cleanup.from_elf','resources.cleanup.header_from_elf',1)
            marker='    hExternalCode hNativeCode hStop hQueryExternal hQueryNative hCloseExternal hCloseNative'
            assert text.count(marker)==1,stem
            text=text.replace(marker,marker+'\n    '+scope,1)
        if stem=='stat_cleanup':
            prepared_window_name='stat_prepared_header_window'
            window,_,_,_=header_window_lines(data,hints,offset+15,6,prepared_window_name)
            lines.extend(window)
            reports.append(prepared_window_name)
            text=text.replace('prepared_error_args_from_elf','prepared_error_args_header_from_elf',1)
            marker='stat_cleanup_prepared_code ?_ hExternalCode hNativeCode hStop ?_'
            assert text.count(marker)==1
            text=text.replace(marker,'stat_cleanup_prepared_code ?_ hExternalCode hNativeCode hStop\n      '+header_base+f' (by intro current index bound; rw [hArgsBase]; exact {prepared_window_name} bias fsBase isExternal native current index bound) ?_',1)
        lines.extend(text.splitlines())
    return lines+['end'],reports


def mmap_phase_header_certificate_lines(data,hints):
    import re
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    args=body.index(bytes.fromhex('4531c931ff4189d8b901000000ba010000004c89e6'))
    cleanup=body.index(bytes.fromhex('89df448b20'),body.index(bytes.fromhex('89df448b20'))+1)-5
    base=f'(Int64.ofNat (bias+{address}+{args}))'
    success_base=f'(Int64.ofNat (bias+{address}+{dispatch-16}))'
    failure_base=f'(Int64.ofNat (bias+{address}+{cleanup}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    header,_=header_prepare_certificate_lines(data,hints)
    first=header.index('noncomputable def header_prepare_inputs')+1
    last=next(i for i in range(first,len(header)) if header[i].startswith('    : HeaderPrepareVexInputs'))
    success_parameters=header[first:last]
    cleanup_lines,_=mmap_cleanup_certificate_lines(data,hints)
    first=cleanup_lines.index('theorem mmap_cleanup_runs')+1
    last=next(i for i in range(first,len(cleanup_lines)) if cleanup_lines[i].startswith('    : runsWith'))
    failure_parameters=cleanup_lines[first:last]
    definitions=[]
    resource_types={}
    for name,parameters in [('MmapHeaderSuccessBindings',success_parameters),('MmapHeaderFailureBindings',failure_parameters)]:
        data_parameters=[]
        selected=[]
        for parameter in parameters:
            if parameter.startswith('    (h'):
                label,statement=parameter[5:-1].split(' : ',1)
                if 'resources' in statement:
                    selected.append((label,statement))
            else:
                data_parameters.append(parameter)
                if parameter.startswith('    (resources :'):
                    resource_types[name]=parameter[17:-1]
        definitions.extend(['structure '+name,*data_parameters,'    : Prop where'])
        definitions.extend('  '+label+' : '+statement for label,statement in selected)
    mmap_lines,_=mmap_header_certificate_lines(data,hints)
    first=mmap_lines.index('noncomputable def mmap_header_inputs')+1
    last=next(i for i in range(first,len(mmap_lines)) if mmap_lines[i].startswith('    : MmapWorldInputs'))
    mmap_parameters=mmap_lines[first:last]
    application='fsBase isExternal native owned d bias bytes fd resources hEntry hText hExternalCode hNativeCode hExternalEntry hNativeEntry'
    success_values={'d':'(t.data)','mapped':'t.data.regs.rax','size':'d.regs.r12','byte':'(fun i => bytes[i]?.getD 0)'}
    failure_values={'d':'(t.data)'}
    def substitute(text,values):
        return re.sub(r'\b('+'|'.join(values)+r')\b',lambda match:values[match.group(0)],text)
    success_type=substitute(resource_types['MmapHeaderSuccessBindings'],success_values)
    failure_type=substitute(resource_types['MmapHeaderFailureBindings'],failure_values)
    hreturn=f'LibcMmapReturn owned resources.live resources.errnoAddress bytes (nearCallData (mmapArgsData d af) ({base}+26)) t'
    extra=[
        '    (caller : MachineData) (stop : Int64) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        f'    (hTextOwned : ∀ index, index < {hint["placement"][6]} → owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)))',
        '    (hStop : ¬ShimAddress image bias stop)',
        f'    (success : ∀ af t, t.pc={base}+36 → {hreturn} → t.data.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 →',
        f'      {{ selected : {success_type} // MmapHeaderSuccessBindings bias fsBase isExternal native owned t.data caller',
        '          classPointer t.data.regs.rax d.regs.r12 (fun i => bytes[i]?.getD 0) stop selected })',
        f'    (failure : ∀ af t (number : UInt32), t.pc=mmapResultTarget false ({base}+26) → {hreturn} →',
        '      t.data.regs.rax.toBitVec=0xffffffffffffffff#64 → 0 < number.toNat → number.toNat < 2^31 →',
        '      Mem.loadInt t.data.dmem resources.errnoAddress.toBitVec 4=some (number.toNat : Int) →',
        f'      {{ selected : {failure_type} // MmapHeaderFailureBindings bias fsBase isExternal native owned t.data caller',
        '          stop rep fd number path selected })',
    ]
    parameters=mmap_parameters+extra
    extra_application='caller stop classPointer rep path hTextOwned hStop success failure'
    post=f'(fun final => final.cpu.pc=stop ∧ MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 d.regs.r12 bytes rep path final.cpu ∧ final.world=world)'
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']+definitions+[
        f'theorem mmap_phase_header_success_base (bias : Nat) : {base}+36={success_base} := by',
        '  simp only [Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        f'theorem mmap_phase_header_failure_base (bias : Nat) : mmapResultTarget false ({base}+26)={failure_base} := by',
        '  simp only [mmapResultTarget,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        'theorem mmap_phase_header_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        f'  let call := mmap_header_inputs {application}',
        '  have hLive : call.live=resources.live := rfl',
        '  have hErrno : call.errnoAddress=resources.errnoAddress := rfl',
        f'  refine call.complete_with_returns {cpu} owned owned fsBase d caller {base} stop bytes fd classPointer rep path',
        '    (fun _ selected => selected) ?_ ?_ external world',
        '  · intro af t next returned mapped',
        '    rw [hLive,hErrno] at returned',
        '    obtain ⟨selected,bindings⟩ := success af t next returned mapped',
        f'    have frame := returned.args_frame owned resources.live resources.errnoAddress bytes d ({base}+26) af t resources.hseparate',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem t.data.dmem hText hTextOwned frame.memory',
    ]
    shared={'hText':'currentText','hTextOwned':'hTextOwned','hExternalCode':'hExternalCode','hNativeCode':'hNativeCode','hStop':'hStop'}
    def proof_arguments(parameters):
        return ' '.join(shared.get(label,'bindings.'+label) for label in
                        (p[5:-1].split(' : ',1)[0] for p in parameters if p.startswith('    (h')))
    lines.extend([
        '    have inputs := header_prepare_inputs bias fsBase isExternal native owned t.data caller classPointer',
        '      t.data.regs.rax d.regs.r12 (fun i => bytes[i]?.getD 0) stop selected',
        '      '+proof_arguments(success_parameters),
        f'    rw [mmap_phase_header_success_base bias]',
        f'    exact inputs.complete (optionalCpuEngine {cpu}) owned fsBase t.data caller classPointer',
        f'      t.data.regs.rax d.regs.r12 (fun i => bytes[i]?.getD 0) {success_base} stop',
        '  · intro af t number next returned failed positive signed errno',
        '    rw [hLive,hErrno] at returned',
        '    rw [hErrno] at errno',
        '    obtain ⟨selected,bindings⟩ := failure af t number next returned failed positive signed errno',
        f'    have frame := returned.args_frame owned resources.live resources.errnoAddress bytes d ({base}+26) af t resources.hseparate',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem t.data.dmem hText hTextOwned frame.memory',
        '    rw [mmap_phase_header_failure_base bias]',
        '    exact mmap_cleanup_header_runs bias fsBase isExternal native owned t.data caller stop rep fd number path selected',
        '      '+proof_arguments(failure_parameters),
    ])
    for suffix in ['safe_loaded','witness_loaded']:
        lines.extend(['theorem mmap_phase_header_'+suffix+(' {World : Type}' if suffix=='safe_loaded' else ''),*parameters])
        if suffix=='safe_loaded':
            lines.extend([
                '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
                f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
                f'  exact eventually_safe_prefixes (mmap_phase_header_complete_loaded {application} {extra_application} external world)',
            ])
        else:
            lines.extend([
                '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
                '        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 d.regs.r12 bytes rep path final.cpu ∧ final.world=() := by',
                f'  have completed := mmap_phase_header_complete_loaded (World := Unit) {application} {extra_application} (fun _ _ => False) ()',
                f'  exact eventually_world_witness {cpu}',
                '    (fun (_ : WorldState Unit) _ => False) (by intro state post impossible; exact False.elim impossible) _ _ completed',
            ])
    return lines+['end'],['mmap_phase_header_success_base','mmap_phase_header_failure_base','mmap_phase_header_complete_loaded','mmap_phase_header_safe_loaded','mmap_phase_header_witness_loaded']


def prefix_header_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    stat_offset=body.index(bytes.fromhex('4889e689c7'))+5
    malloc_offset=body.index(bytes.fromhex('bf20000000'))
    map_offset=body.index(bytes.fromhex('4c8b64243048c70000000000'))
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']
    reports=[]
    for stem,function,offset,count,args,inputs_args in [
        ('map_init_block',map_init_certificate_lines,map_offset,21,
         'fsBase isExternal native d bias hText hExternalCode hNativeCode owned size resources',
         'owned false fsBase d BASE size'),
        ('stat_call',stat_certificate_lines,stat_offset,13,
         'fsBase isExternal native d bias hText hExternalCode hNativeCode owned size fd resources hEntry hEntryExternal hEntryNative',
         'owned false fsBase d BASE size fd'),
        ('malloc_block',malloc_certificate_lines,malloc_offset,22,
         'fsBase isExternal native d bias hText hExternalCode hNativeCode owned resources hEntry hEntryExternal hEntryNative',
         'owned false fsBase d BASE'),
    ]:
        original,_=function(data,hints)
        first=original.index('noncomputable def '+stem+'_inputs')+1
        last=next(i for i in range(first,len(original)) if original[i].startswith('    : '))
        parameters=original[first:last]
        window_name=stem+'_header_window'
        window,_,cpu,old_cpu=header_window_lines(data,hints,offset,count,window_name)
        lines.extend(window)
        reports.append(window_name)
        base=f'(Int64.ofNat (bias+{address}+{offset}))'
        arguments=inputs_args.replace('BASE',base)
        declaration=original[last].split(' := by')[0].replace(old_cpu,cpu)+' := by'
        lines.extend([
            'noncomputable def '+stem+'_header_inputs',*parameters,declaration,
            f'  let inputs := {stem}_inputs {args}',
            f'  refine inputs.retarget {old_cpu} {cpu} {arguments}',
            f'    ({window_name} bias fsBase isExternal native)'+(' ?_' if stem!='map_init_block' else ''),
        ])
        if stem!='map_init_block':
            state=(f'⟨nearCallData d ({base}+5),resources.entry⟩' if stem=='stat_call' else
                   f'⟨nearCallData {{d with regs := {{d.regs with rdi := 32}}}} (({base}+5)+5),resources.entry⟩')
            lines.extend([
                f"  exact headerCpu_native_preserved image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch}",
                f'    {header_base} fsBase {selector} isExternal native (by decide) mochi_mmap_open_placement rfl (by decide)',
                f'    hNativeCode {state} (by rw [hEntryNative]; simp)',
            ])
        reports.append(stem+'_header_inputs')
        start=original.index('theorem '+stem+'_complete_loaded {World : Type}')
        text='\n'.join(original[start:])
        text=text.replace(stem+'_inputs',stem+'_header_inputs')
        for suffix in ['complete_loaded','safe_loaded','witness_loaded']:
            text=text.replace(stem+'_'+suffix,stem+'_header_'+suffix)
            reports.append(stem+'_header_'+suffix)
        text=text.replace(old_cpu,cpu)
        lines.extend(text.splitlines())
    return lines+['end'],reports


def mmap_phase_bundle_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    import re
    phase,_=mmap_phase_header_certificate_lines(data,hints)
    start=phase.index('theorem mmap_phase_header_complete_loaded {World : Type}')+1
    end=next(i for i in range(start,len(phase)) if phase[i].startswith('    (external :'))
    text='\n'.join(phase[start:end])
    blocks=dict(re.findall(r'^    \((\w+) : ([\s\S]*?)\)(?=\n    \(|\Z)',text,re.M))
    selected=['resources','hEntry','hExternalEntry','hNativeEntry','success','failure']
    assert set(selected)<=set(blocks),set(blocks)
    globals=['hText','hTextOwned','hExternalCode','hNativeCode','hStop']
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    args=body.index(bytes.fromhex('4531c931ff4189d8b901000000ba010000004c89e6'))
    base=f'(Int64.ofNat (bias+{address}+{args}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    context=[
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d caller : MachineData) (stop : Int64)',
        '    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
    ]
    application='bias fsBase isExternal native owned d caller stop bytes fd classPointer rep path'
    values={}
    for name in selected:
        value=re.sub(r'\bresources\b','call',blocks[name])
        value=value.replace('∀ af t,','∀ (af : Bool) (t : MachineState),').replace('∀ af t (number : UInt32),','∀ (af : Bool) (t : MachineState) (number : UInt32),')
        values[name]=value
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'def MmapHeaderPhaseResources',*context,'    : Type _ :=']
    for name in ['resources','hEntry','hExternalEntry','hNativeEntry']:
        lines.append("  Σ' ("+('call' if name=='resources' else name)+' : '+values[name]+'),')
    lines.append('  ('+values['success']+') × ('+values['failure']+')')
    post='(fun final => final.cpu.pc=stop ∧ MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 d.regs.r12 bytes rep path final.cpu ∧ final.world=world)'
    lines.extend([
        'theorem MmapHeaderPhaseResources.complete {World : Type}',*context,
        f'    (resources : MmapHeaderPhaseResources {application})',
        *['    ('+name+' : '+blocks[name]+')' for name in globals],
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        '  rcases resources with ⟨call,hEntry,hExternalEntry,hNativeEntry,success,failure⟩',
        '  exact mmap_phase_header_complete_loaded fsBase isExternal native owned d bias bytes fd call',
        '    hEntry hText hExternalCode hNativeCode hExternalEntry hNativeEntry',
        '    caller stop classPointer rep path hTextOwned hStop success failure external world',
        'end',
    ])
    return lines,['MmapHeaderPhaseResources.complete']


def close_header_bundle_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    import re
    original,_=close_header_certificate_lines(data,hints)
    start=original.index('noncomputable def close_header_inputs')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    : CloseVexInputs'))
    parameters=original[start:end]
    first_proof=next(i for i,p in enumerate(parameters) if p.startswith('    (h'))
    data_parameters=parameters[:first_proof]
    resource_type=next(p[17:-1] for p in data_parameters if p.startswith('    (resources :'))
    context=[p for p in data_parameters if not p.startswith('    (resources :')]
    fields=[]
    globals=[]
    for parameter in parameters[first_proof:]:
        name,statement=parameter[5:-1].split(' : ',1)
        (fields if 'resources' in statement else globals).append((name,statement))
    application='bias fsBase isExternal native owned d caller classPointer mapped size byte stop'
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'structure CloseHeaderBindings',*data_parameters,'    : Prop where']
    lines.extend('  '+name+' : '+statement for name,statement in fields)
    lines.extend([
        'def CloseHeaderPhaseResources',*context,'    : Type _ :=',
        '  { resources : '+resource_type+' // CloseHeaderBindings '+application+' resources }',
        'theorem CloseHeaderPhaseResources.runs',*context,
        '    (resources : CloseHeaderPhaseResources '+application+')',
        *['    ('+name+' : '+statement+')' for name,statement in globals],
    ])
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    base=f'(Int64.ofNat (bias+{address}+{dispatch+39}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    proof_arguments=' '.join('bindings.'+name if 'resources' in statement else name for name,statement in
                             (p[5:-1].split(' : ',1) for p in parameters[first_proof:]))
    lines.extend([
        '    : runsWith (optionalCpuEngine '+cpu+') stop',
        '        (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)',
        '        37 ⟨d,'+base+'⟩ := by',
        '  rcases resources with ⟨chosen,bindings⟩',
        '  have inputs := close_header_inputs '+application+' chosen',
        '    '+proof_arguments,
        '  exact inputs.complete (optionalCpuEngine '+cpu+') owned fsBase d caller classPointer mapped size byte '+base+' stop',
        'end',
    ])
    return lines,['CloseHeaderPhaseResources.runs']


def map_init_header_phase_certificate_lines(data,hints):
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    if body[20] == 0xb8:
        return [], []
    offset=body.index(bytes.fromhex('4c8b64243048c70000000000'))
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    mmap_base=f'(Int64.ofNat (bias+{address}+{offset+21}))'
    close_base=f'(Int64.ofNat (bias+{address}+{dispatch+39}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    original,_=map_init_certificate_lines(data,hints)
    start=original.index('noncomputable def map_init_block_inputs')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    : MapInitInputs'))
    parameters=original[start:end]+[
        '    (caller : MachineData) (stop : Int64) (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        f'    (hTextOwned : ∀ index, index < {hint["placement"][6]} → owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)))',
        '    (hStop : ¬ShimAddress image bias stop)',
        '    (empty : ∀ (af : Bool), size.toBitVec=0#64 →',
        '      (∀ p, owned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →',
        '      CloseHeaderPhaseResources bias fsBase isExternal native owned (mapAllocatedData d size af) caller',
        '        classPointer 0 size (fun i => bytes[i.toNat]?.getD 0) stop)',
        '    (mapped : ∀ (af : Bool), size.toBitVec ≠ 0#64 →',
        '      (∀ p, owned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →',
        '      MmapHeaderPhaseResources bias fsBase isExternal native owned (mapAllocatedData d size af) caller',
        '        stop bytes fd classPointer rep path)',
    ]
    application='fsBase isExternal native d bias hText hExternalCode hNativeCode owned size resources caller stop bytes fd classPointer rep path hTextOwned hStop empty mapped'
    post='(fun final => final.cpu.pc=stop ∧ MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 size bytes rep path final.cpu ∧ final.world=world)'
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        f'theorem map_init_header_empty_base (bias : Nat) : mapAllocInitTarget false {base}={close_base} := by',
        '  simp only [mapAllocInitTarget,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        f'theorem map_init_header_mapped_base (bias : Nat) : {base}+21={mmap_base} := by',
        '  simp only [Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        'theorem map_init_header_phase_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        '  let inputs := map_init_block_header_inputs fsBase isExternal native d bias hText hExternalCode hNativeCode owned size resources',
        f'  refine inputs.complete_with_returns {cpu} owned owned fsBase d caller {base} stop size bytes classPointer rep path',
        '    (fun _ selected => selected) external world ?_ ?_',
        '  · intro af zero frame',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem (mapAllocatedData d size af).dmem hText hTextOwned frame',
        '    rw [map_init_header_empty_base bias]',
        '    exact CloseHeaderPhaseResources.runs bias fsBase isExternal native owned (mapAllocatedData d size af) caller',
        '      classPointer 0 size (fun i => bytes[i.toNat]?.getD 0) stop (empty af zero frame)',
        '      currentText hTextOwned hExternalCode hNativeCode hStop',
        '  · intro af nonzero frame',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem (mapAllocatedData d size af).dmem hText hTextOwned frame',
        '    have completed := MmapHeaderPhaseResources.complete bias fsBase isExternal native owned (mapAllocatedData d size af)',
        '      caller stop bytes fd classPointer rep path (mapped af nonzero frame)',
        '      currentText hTextOwned hExternalCode hNativeCode hStop external world',
        '    rw [←map_init_header_mapped_base bias] at completed',
        '    exact completed',
        'theorem map_init_header_phase_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (map_init_header_phase_complete_loaded {application} external world)',
        'theorem map_init_header_phase_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 size bytes rep path final.cpu ∧ final.world=() := by',
        f'  have completed := map_init_header_phase_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post impossible; exact False.elim impossible) _ _ completed',
        'end',
    ]
    return lines,['map_init_header_empty_base','map_init_header_mapped_base','map_init_header_phase_complete_loaded','map_init_header_phase_safe_loaded','map_init_header_phase_witness_loaded']


def map_init_bundle_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    import re
    original,_=map_init_header_phase_certificate_lines(data,hints)
    start=original.index('theorem map_init_header_phase_complete_loaded {World : Type}')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    (external :'))
    parameters='\n'.join(original[start:end])
    fields=dict(re.findall(r'^    \((\w+) : ([\s\S]*?)\)(?=\n    \(|\Z)',parameters,re.M))
    context=[
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d caller : MachineData) (stop : Int64) (size : UInt64)',
        '    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
    ]
    application='bias fsBase isExternal native owned d caller stop size bytes fd classPointer rep path'
    hint=hints['mochi_mmap_open']
    file_offset,address,size,*_=hint['placement']
    body=data[file_offset:file_offset+size]
    offset=body.index(bytes.fromhex('4c8b64243048c70000000000'))
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        'def MapInitHeaderPhaseResources',*context,'    : Type _ :=',
        "  Σ' (initial : "+fields['resources']+'),',
        '  ('+fields['empty']+') × ('+fields['mapped']+')',
        'theorem MapInitHeaderPhaseResources.complete {World : Type}',*context,
        '    (resources : MapInitHeaderPhaseResources '+application+')',
        *['    ('+name+' : '+fields[name]+')' for name in ['hText','hTextOwned','hExternalCode','hNativeCode','hStop']],
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        '    Eventually (worldWithCpu '+cpu+' external)',
        '      (fun final => final.cpu.pc=stop ∧ MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 size bytes rep path final.cpu ∧ final.world=world)',
        '      ⟨⟨d,'+base+'⟩,world⟩ := by',
        '  rcases resources with ⟨initial,empty,mapped⟩',
        '  exact map_init_header_phase_complete_loaded fsBase isExternal native d bias hText hExternalCode hNativeCode',
        '    owned size initial caller stop bytes fd classPointer rep path hTextOwned hStop empty mapped external world',
        'end',
    ]
    return lines,['MapInitHeaderPhaseResources.complete']


def no_memory_bundle_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    original,_=cleanup_header_certificate_lines(data,hints)
    start=original.index('theorem no_memory_cleanup_header_runs')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    : runsWith'))
    parameters=original[start:end]
    first_proof=next(i for i,p in enumerate(parameters) if p.startswith('    (h'))
    data_parameters=parameters[:first_proof]
    context=[p for p in data_parameters if not p.startswith('    (resources :')]
    resource_type=next(p[17:-1] for p in data_parameters if p.startswith('    (resources :'))
    fields=[]
    globals=[]
    for parameter in parameters[first_proof:]:
        label,statement=parameter[5:-1].split(' : ',1)
        (fields if 'resources' in statement else globals).append((label,statement))
    application='bias fsBase isExternal native owned d caller stop rep path'
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'structure NoMemoryHeaderBindings',*data_parameters,'    : Prop where']
    lines.extend('  '+label+' : '+statement for label,statement in fields)
    lines.extend([
        'def NoMemoryHeaderPhaseResources',*context,'    : Type _ :=',
        '  { resources : '+resource_type+' // NoMemoryHeaderBindings '+application+' resources }',
        'theorem NoMemoryHeaderPhaseResources.runs',*context,
        '    (resources : NoMemoryHeaderPhaseResources '+application+')',
        *['    ('+label+' : '+statement+')' for label,statement in globals],
        original[end],
        '  rcases resources with ⟨chosen,bindings⟩',
        '  exact no_memory_cleanup_header_runs '+application+' chosen',
        '    '+' '.join('bindings.'+label if 'resources' in statement else label for label,statement in
                       (p[5:-1].split(' : ',1) for p in parameters[first_proof:])),
        'end',
    ])
    return lines,['NoMemoryHeaderPhaseResources.runs']


def malloc_header_phase_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    offset=body.index(bytes.fromhex('bf20000000'))
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    map_offset=body.index(bytes.fromhex('4c8b64243048c70000000000'))
    no_memory_offset=body.index(bytes.fromhex('4889eebf0c000000e9e7feffff'))-7
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    map_base=f'(Int64.ofNat (bias+{address}+{map_offset}))'
    no_memory_base=f'(Int64.ofNat (bias+{address}+{no_memory_offset}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    original,_=malloc_certificate_lines(data,hints)
    start=original.index('noncomputable def malloc_block_inputs')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    : MallocWorldInputs'))
    returned=f'MallocReturn owned resources.live (nearCallData {{d with regs := {{d.regs with rdi := 32}}}} (({base}+5)+5)) ⟨e,({base}+5)+5⟩'
    frame='(∀ p, owned p → (mallocDecisionData e af).dmem.get? p=d.dmem.get? p)'
    parameters=original[start:end]+[
        '    (caller : MachineData) (stop : Int64) (size : UInt64) (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        f'    (hTextOwned : ∀ index, index < {hint["placement"][6]} → owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)))',
        '    (hStop : ¬ShimAddress image bias stop)',
        f'    (allocated : ∀ (e : MachineData) (af : Bool), {returned} → e.regs.rax ≠ 0 → {frame} →',
        '      MapInitHeaderPhaseResources bias fsBase isExternal native owned (mallocDecisionData e af) caller',
        '        stop size bytes fd classPointer rep path)',
        f'    (failed : ∀ (e : MachineData) (af : Bool), {returned} → e.regs.rax=0 → {frame} →',
        '      NoMemoryHeaderPhaseResources bias fsBase isExternal native owned (mallocDecisionData e af) caller stop rep path)',
    ]
    application='fsBase isExternal native d bias hText hExternalCode hNativeCode owned resources hEntry hEntryExternal hEntryNative caller stop size bytes fd classPointer rep path hTextOwned hStop allocated failed'
    post='(fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=world)'
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        f'theorem malloc_header_allocated_base (bias : Nat) : (({base}+5)+5)+12={map_base} := by',
        '  simp only [Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        f'theorem malloc_header_failed_base (bias : Nat) : mallocResultTarget false (({base}+5)+5)={no_memory_base} := by',
        '  simp only [mallocResultTarget,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        'theorem malloc_header_phase_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        '  let inputs := malloc_block_header_inputs fsBase isExternal native d bias hText hExternalCode hNativeCode owned resources hEntry hEntryExternal hEntryNative',
        '  have hLive : inputs.live=resources.live := rfl',
        f'  refine inputs.complete_with_returns {cpu} owned owned fsBase d caller {base} stop size bytes classPointer rep path',
        '    (fun _ selected => selected) external world ?_ ?_',
        '  · intro e af returned nonzero',
        '    rw [hLive] at returned',
        f'    have nearFrame := nearCallData_memory owned {{d with regs := {{d.regs with rdi := 32}}}} (({base}+5)+5) resources.separate',
        '    have frame : ∀ p, owned p → (mallocDecisionData e af).dmem.get? p=d.dmem.get? p :=',
        '      fun p selected => (returned.memory p selected).trans (nearFrame p selected)',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem (mallocDecisionData e af).dmem hText hTextOwned frame',
        '    rw [malloc_header_allocated_base bias]',
        '    exact MapInitHeaderPhaseResources.complete bias fsBase isExternal native owned (mallocDecisionData e af) caller',
        '      stop size bytes fd classPointer rep path (allocated e af returned nonzero frame)',
        '      currentText hTextOwned hExternalCode hNativeCode hStop external world',
        '  · intro e af returned zero',
        '    rw [hLive] at returned',
        f'    have nearFrame := nearCallData_memory owned {{d with regs := {{d.regs with rdi := 32}}}} (({base}+5)+5) resources.separate',
        '    have frame : ∀ p, owned p → (mallocDecisionData e af).dmem.get? p=d.dmem.get? p :=',
        '      fun p selected => (returned.memory p selected).trans (nearFrame p selected)',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem (mallocDecisionData e af).dmem hText hTextOwned frame',
        '    rw [malloc_header_failed_base bias]',
        '    exact NoMemoryHeaderPhaseResources.runs bias fsBase isExternal native owned (mallocDecisionData e af) caller',
        '      stop rep path (failed e af returned zero frame) currentText hTextOwned hExternalCode hNativeCode hStop',
        'theorem malloc_header_phase_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (malloc_header_phase_complete_loaded {application} external world)',
        'theorem malloc_header_phase_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=() := by',
        f'  have completed := malloc_header_phase_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post impossible; exact False.elim impossible) _ _ completed',
        'end',
    ]
    return lines,['malloc_header_allocated_base','malloc_header_failed_base','malloc_header_phase_complete_loaded','malloc_header_phase_safe_loaded','malloc_header_phase_witness_loaded']


def malloc_bundle_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    import re
    original,_=malloc_header_phase_certificate_lines(data,hints)
    start=original.index('theorem malloc_header_phase_complete_loaded {World : Type}')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    (external :'))
    fields=dict(re.findall(r'^    \((\w+) : ([\s\S]*?)\)(?=\n    \(|\Z)','\n'.join(original[start:end]),re.M))
    context=[
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d caller : MachineData) (stop : Int64) (size : UInt64)',
        '    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
    ]
    application='bias fsBase isExternal native owned d caller stop size bytes fd classPointer rep path'
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'def MallocHeaderPhaseResources',*context,'    : Type _ :=']
    for name in ['resources','hEntry','hEntryExternal','hEntryNative']:
        value=re.sub(r'\bresources\b','call',fields[name])
        lines.append("  Σ' ("+('call' if name=='resources' else name)+' : '+value+'),')
    lines.append('  ('+re.sub(r'\bresources\b','call',fields['allocated'])+') × ('+re.sub(r'\bresources\b','call',fields['failed'])+')')
    lines.extend([
        'theorem MallocHeaderPhaseResources.complete {World : Type}',*context,
        '    (resources : MallocHeaderPhaseResources '+application+')',
        *['    ('+name+' : '+fields[name]+')' for name in ['hText','hTextOwned','hExternalCode','hNativeCode','hStop']],
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        next(line for line in original[end:] if line.startswith('    Eventually ')),
        '  rcases resources with ⟨call,hEntry,hEntryExternal,hEntryNative,allocated,failed⟩',
        '  exact malloc_header_phase_complete_loaded fsBase isExternal native d bias hText hExternalCode hNativeCode',
        '    owned call hEntry hEntryExternal hEntryNative caller stop size bytes fd classPointer rep path',
        '    hTextOwned hStop allocated failed external world',
        'end',
    ])
    return lines,['MallocHeaderPhaseResources.complete']


def stat_cleanup_bundle_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    original,_=cleanup_header_certificate_lines(data,hints)
    start=original.index('theorem stat_cleanup_header_runs')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    : runsWith'))
    parameters=original[start:end]
    first_proof=next(i for i,p in enumerate(parameters) if p.startswith('    (h'))
    data_parameters=parameters[:first_proof]
    context=[p for p in data_parameters if not p.startswith('    (resources :')]
    resource_type=next(p[17:-1] for p in data_parameters if p.startswith('    (resources :'))
    fields=[]
    globals=[]
    for parameter in parameters[first_proof:]:
        name,statement=parameter[5:-1].split(' : ',1)
        (fields if 'resources' in statement else globals).append((name,statement))
    application='bias fsBase isExternal native owned d caller stop rep fd number path'
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'structure StatCleanupHeaderBindings',*data_parameters,'    : Prop where']
    lines.extend('  '+name+' : '+statement for name,statement in fields)
    lines.extend([
        'def StatCleanupHeaderPhaseResources',*context,'    : Type _ :=',
        '  { resources : '+resource_type+' // StatCleanupHeaderBindings '+application+' resources }',
        'theorem StatCleanupHeaderPhaseResources.runs',*context,
        '    (resources : StatCleanupHeaderPhaseResources '+application+')',
        *['    ('+name+' : '+statement+')' for name,statement in globals],
        original[end],
        '  rcases resources with ⟨chosen,bindings⟩',
        '  exact stat_cleanup_header_runs '+application+' chosen',
        '    '+' '.join('bindings.'+name if 'resources' in statement else name for name,statement in
                       (p[5:-1].split(' : ',1) for p in parameters[first_proof:])),
        'end',
    ])
    return lines,['StatCleanupHeaderPhaseResources.runs']


def fstat_header_phase_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    offset=body.index(bytes.fromhex('4889e689c7'))+5
    malloc_offset=body.index(bytes.fromhex('bf20000000'))
    error_offset=body.index(bytes.fromhex('89df448b20'))-5
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    malloc_base=f'(Int64.ofNat (bias+{address}+{malloc_offset}))'
    error_base=f'(Int64.ofNat (bias+{address}+{error_offset}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    original,_=stat_certificate_lines(data,hints)
    start=original.index('noncomputable def stat_call_inputs')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    : FstatWorldInputs'))
    returned=f'FstatReturn owned resources.live resources.errnoAddress size (nearCallData d ({base}+5)) ⟨e,{base}+5⟩'
    frame='(∀ p, owned p → (statDecisionData e af).dmem.get? p=d.dmem.get? p)'
    size_word=f'Mem.loadInt e.dmem ((nearCallData d ({base}+5)).regs.rsi.toBitVec+48#64) 8=some (size.toNat : Int)'
    parameters=original[start:end]+[
        '    (caller : MachineData) (stop : Int64) (bytes : ByteArray) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        f'    (hTextOwned : ∀ index, index < {hint["placement"][6]} → owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)))',
        '    (hStop : ¬ShimAddress image bias stop)',
        f'    (succeeded : ∀ (e : MachineData) (af : Bool), {returned} → e.regs.rax.toBitVec.take 32=0#32 → {size_word} → {frame} →',
        '      MallocHeaderPhaseResources bias fsBase isExternal native owned (statDecisionData e af) caller',
        '        stop size bytes fd classPointer rep path)',
        f'    (failed : ∀ (e : MachineData) (af : Bool) (number : UInt32), {returned} → e.regs.rax.toBitVec.take 32=0xffffffff#32 →',
        '      0 < number.toNat → number.toNat < 2^31 → Mem.loadInt e.dmem resources.errnoAddress.toBitVec 4=some (number.toNat : Int) →',
        '      '+frame+' → StatCleanupHeaderPhaseResources bias fsBase isExternal native owned (statDecisionData e af) caller',
        '        stop rep fd number path)',
    ]
    application='fsBase isExternal native d bias hText hExternalCode hNativeCode owned size fd resources hEntry hEntryExternal hEntryNative caller stop bytes classPointer rep path hTextOwned hStop succeeded failed'
    post='(fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=world)'
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        f'theorem fstat_header_succeeded_base (bias : Nat) : ({base}+5)+8={malloc_base} := by',
        '  simp only [Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        f'theorem fstat_header_failed_base (bias : Nat) : statResultTarget false ({base}+5)={error_base} := by',
        '  simp only [statResultTarget,Bool.false_eq_true,ite_false,Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        'theorem fstat_header_phase_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        '  let inputs := stat_call_header_inputs fsBase isExternal native d bias hText hExternalCode hNativeCode owned size fd resources hEntry hEntryExternal hEntryNative',
        '  have hLive : inputs.live=resources.live := rfl',
        '  have hErrno : inputs.errnoAddress=resources.errnoAddress := rfl',
        f'  refine inputs.complete_with_returns {cpu} owned owned fsBase d caller {base} stop size bytes fd classPointer rep path',
        '    (fun _ selected => selected) external world ?_ ?_',
        '  · intro e af returned zero sizeWord',
        '    rw [hLive,hErrno] at returned',
        f'    have nearFrame := nearCallData_memory owned d ({base}+5) resources.separate',
        '    have frame : ∀ p, owned p → (statDecisionData e af).dmem.get? p=d.dmem.get? p :=',
        '      fun p selected => (returned.frame.memory p selected).trans (nearFrame p selected)',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem (statDecisionData e af).dmem hText hTextOwned frame',
        '    rw [fstat_header_succeeded_base bias]',
        '    exact MallocHeaderPhaseResources.complete bias fsBase isExternal native owned (statDecisionData e af) caller',
        '      stop size bytes fd classPointer rep path (succeeded e af returned zero sizeWord frame)',
        '      currentText hTextOwned hExternalCode hNativeCode hStop external world',
        '  · intro e af number returned failedReturn positive signed errno',
        '    rw [hLive,hErrno] at returned',
        '    rw [hErrno] at errno',
        f'    have nearFrame := nearCallData_memory owned d ({base}+5) resources.separate',
        '    have frame : ∀ p, owned p → (statDecisionData e af).dmem.get? p=d.dmem.get? p :=',
        '      fun p selected => (returned.frame.memory p selected).trans (nearFrame p selected)',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned d.dmem (statDecisionData e af).dmem hText hTextOwned frame',
        '    rw [fstat_header_failed_base bias]',
        '    exact StatCleanupHeaderPhaseResources.runs bias fsBase isExternal native owned (statDecisionData e af) caller',
        '      stop rep fd number path (failed e af number returned failedReturn positive signed errno frame)',
        '      currentText hTextOwned hExternalCode hNativeCode hStop',
        'theorem fstat_header_phase_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (fstat_header_phase_complete_loaded {application} external world)',
        'theorem fstat_header_phase_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=() := by',
        f'  have completed := fstat_header_phase_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post impossible; exact False.elim impossible) _ _ completed',
        'end',
    ]
    return lines,['fstat_header_succeeded_base','fstat_header_failed_base','fstat_header_phase_complete_loaded','fstat_header_phase_safe_loaded','fstat_header_phase_witness_loaded']


def fstat_bundle_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    import re
    original,_=fstat_header_phase_certificate_lines(data,hints)
    start=original.index('theorem fstat_header_phase_complete_loaded {World : Type}')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    (external :'))
    fields=dict(re.findall(r'^    \((\w+) : ([\s\S]*?)\)(?=\n    \(|\Z)','\n'.join(original[start:end]),re.M))
    context=[
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d caller : MachineData) (stop : Int64) (size : UInt64)',
        '    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
    ]
    application='bias fsBase isExternal native owned d caller stop size bytes fd classPointer rep path'
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'def FstatHeaderPhaseResources',*context,'    : Type _ :=']
    for name in ['resources','hEntry','hEntryExternal','hEntryNative']:
        value=re.sub(r'\bresources\b','call',fields[name])
        lines.append("  Σ' ("+('call' if name=='resources' else name)+' : '+value+'),')
    lines.append('  ('+re.sub(r'\bresources\b','call',fields['succeeded'])+') × ('+re.sub(r'\bresources\b','call',fields['failed'])+')')
    lines.extend([
        'theorem FstatHeaderPhaseResources.complete {World : Type}',*context,
        '    (resources : FstatHeaderPhaseResources '+application+')',
        *['    ('+name+' : '+fields[name]+')' for name in ['hText','hTextOwned','hExternalCode','hNativeCode','hStop']],
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        next(line for line in original[end:] if line.startswith('    Eventually ')),
        '  rcases resources with ⟨call,hEntry,hEntryExternal,hEntryNative,succeeded,failed⟩',
        '  exact fstat_header_phase_complete_loaded fsBase isExternal native d bias hText hExternalCode hNativeCode',
        '    owned size fd call hEntry hEntryExternal hEntryNative caller stop bytes classPointer rep path',
        '    hTextOwned hStop succeeded failed external world',
        'end',
    ])
    return lines,['FstatHeaderPhaseResources.complete']


def stat_prepare_header_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    offset=body.index(bytes.fromhex('4889e689c7'))
    window_name='stat_prepare_header_window'
    lines,header_base,cpu,old_cpu=header_window_lines(data,hints,offset,5,window_name)
    original,_=stat_certificate_lines(data,hints)
    start=original.index('theorem stat_prepare_complete_loaded {World : Type}')
    end=original.index('noncomputable def stat_call_inputs')
    text='\n'.join(original[start:end])
    for suffix in ['complete_loaded','safe_loaded','witness_loaded']:
        text=text.replace('stat_prepare_'+suffix,'stat_prepare_header_'+suffix)
    text=text.replace(old_cpu,cpu)
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    marker=f'  exact inputs.prepare {cpu} false fsBase d {base} external world'
    replacement=f'''  let changed := inputs.retarget {old_cpu} {cpu} false fsBase d {base}
    ({window_name} bias fsBase isExternal native)
  exact changed.prepare {cpu} false fsBase d {base} external world'''
    assert marker in text
    text=text.replace(marker,replacement,1)
    return ['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']+lines+text.splitlines()+['end'],[
        window_name,'stat_prepare_header_complete_loaded','stat_prepare_header_safe_loaded','stat_prepare_header_witness_loaded']


def fstat_prepared_header_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    offset=body.index(bytes.fromhex('4889e689c7'))
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    call=f'(Int64.ofNat (bias+{address}+{offset+5}))'
    header_base=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header_base}) (headerTiny false {header_base}) {selector} isExternal native)'
    parameters=[
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d caller : MachineData) (stop : Int64) (size : UInt64)',
        '    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        '    (resources : FstatHeaderPhaseResources bias fsBase isExternal native owned (statPreparedData false d) caller',
        '      stop size bytes fd classPointer rep path)',
        f'    (hText : TextLoaded image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias d.dmem)',
        f'    (hTextOwned : ∀ index, index < {hint["placement"][6]} → owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)))',
        '    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)',
        '    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)',
        '    (hStop : ¬ShimAddress image bias stop)',
    ]
    application='bias fsBase isExternal native owned d caller stop size bytes fd classPointer rep path resources hText hTextOwned hExternalCode hNativeCode hStop'
    post='(fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=world)'
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        f'theorem fstat_prepared_call_base (bias : Nat) : {base}+.ofNat 5={call} := by',
        '  simp only [Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        'theorem fstat_prepared_header_complete_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    Eventually (worldWithCpu {cpu} external) {post} ⟨⟨d,{base}⟩,world⟩ := by',
        '  have prepared := stat_prepare_header_complete_loaded fsBase isExternal native d bias hText hExternalCode hNativeCode external world',
        f'  refine eventually_trans (worldWithCpu {cpu} external) _ _ _ prepared ?_',
        '  intro state ready',
        '  rcases state with ⟨⟨current,pc⟩,w⟩',
        '  rcases ready with ⟨next,data,worldReady⟩',
        '  dsimp only at next data worldReady',
        '  subst current w pc',
        '  simp only [show (if false then 7 else 5)=5 by rfl,fstat_prepared_call_base bias]',
        '  exact FstatHeaderPhaseResources.complete bias fsBase isExternal native owned (statPreparedData false d) caller',
        '    stop size bytes fd classPointer rep path resources hText hTextOwned hExternalCode hNativeCode hStop external world',
        'theorem fstat_prepared_header_safe_loaded {World : Type}',*parameters,
        '    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :',
        f'    ∀ count, safePrefix (worldWithCpu {cpu} external) {post} count ⟨⟨d,{base}⟩,world⟩ := by',
        f'  exact eventually_safe_prefixes (fstat_prepared_header_complete_loaded {application} external world)',
        'theorem fstat_prepared_header_witness_loaded',*parameters,
        '    : ∃ final : WorldState Unit, final.cpu.pc=stop ∧',
        '        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=() := by',
        f'  have completed := fstat_prepared_header_complete_loaded (World := Unit) {application} (fun _ _ => False) ()',
        f'  exact eventually_world_witness {cpu}',
        '    (fun (_ : WorldState Unit) _ => False) (by intro state post impossible; exact False.elim impossible) _ _ completed',
        'end',
    ]
    return lines,['fstat_prepared_call_base','fstat_prepared_header_complete_loaded','fstat_prepared_header_safe_loaded','fstat_prepared_header_witness_loaded']


def open_initial_header_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    offset=56
    lines,header_base,cpu,old_cpu=header_window_lines(data,hints,offset,51,'open_initial_header_window')
    original,_=open_initial_certificate_lines(data,hints)
    start=original.index('theorem open_initial_complete_loaded {World : Type}')
    text='\n'.join(original[start:])
    for suffix in ['complete_loaded','safe_loaded','witness_loaded']:
        text=text.replace('open_initial_'+suffix,'open_initial_header_'+suffix)
    text=text.replace(old_cpu,cpu)
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    marker=f'  exact inputs.start {cpu} false fsBase d {base} external world'
    replacement=f'''  let changed := inputs.retarget {old_cpu} {cpu} false fsBase d {base}
    (open_initial_header_window bias fsBase isExternal native)
  exact changed.start {cpu} false fsBase d {base} external world'''
    assert marker in text
    text=text.replace(marker,replacement,1)
    return ['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']+lines+text.splitlines()+['end'],[
        'open_initial_header_window','open_initial_header_complete_loaded','open_initial_header_safe_loaded','open_initial_header_witness_loaded']


def open_retry_header_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    offset=body.index(bytes.fromhex('be000008004c89e731c0'))
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    lines,header_base,cpu,old_cpu=header_window_lines(data,hints,offset,43,'open_loop_header_window')
    cpu=cpu.replace('fsBase','resources.fsBase')
    old_cpu=old_cpu.replace('fsBase','resources.fsBase')
    original,_=open_retry_certificate_lines(data,hints)
    start=original.index('noncomputable def open_loop_context')+1
    end=original.index('    : OpenRetryContext := by')
    parameters=original[start:end]
    application='bias isExternal native resources hFields hText hExternalCode hNativeCode hOpenExternal hQueryExternal hQueryNative'
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    proof=[
        'noncomputable def open_loop_header_context',*parameters,
        '    : OpenRetryContext := by',
        f'  let original := open_loop_context {application}',
        f'  apply original.retarget {cpu}',
        '  · intro e offset bound',
        '    have small : offset < 43 := by simpa only [original,open_loop_context,OpenRetryRuntimeResources.from_elf,',
        '      OpenRetryRuntimeResources.context,hFields.1,Bool.false_eq_true,ite_false] using bound',
        f'    change optionalCpuEngine {cpu} ⟨e,resources.pc+.ofNat offset⟩=',
        f'      optionalCpuEngine {old_cpu} ⟨e,resources.pc+.ofNat offset⟩',
        '    simpa only [hFields.2.1] using open_loop_header_window bias resources.fsBase isExternal native e offset small',
        '  · intro e',
        f'    change optionalCpuEngine {cpu} ⟨e,resources.queryEntry⟩=',
        f'      optionalCpuEngine {old_cpu} ⟨e,resources.queryEntry⟩',
        f"    apply headerCpu_native_preserved image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch}",
        f'      {header_base} resources.fsBase {selector} isExternal native',
        '      (by decide) mochi_mmap_open_placement rfl (by decide) hNativeCode',
        '    rw [hQueryNative]',
        '    simp',
        '  · intro e',
        f'    change {cpu} ⟨e,resources.entry⟩={old_cpu} ⟨e,resources.entry⟩',
        f"    exact headerCpu_external_preserved image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch}",
        f'      {header_base} resources.fsBase {selector} isExternal native',
        '      (by decide) mochi_mmap_open_placement rfl (by decide) hExternalCode _ hOpenExternal',
    ]
    tail=original[original.index('theorem open_retry_complete_loaded'):]
    text='\n'.join(tail).replace('open_loop_context','open_loop_header_context')
    for suffix in ['complete_loaded','safe_loaded','witness_loaded']:
        text=text.replace('open_retry_'+suffix,'open_retry_header_'+suffix)
    text=text.replace(old_cpu,cpu)
    return ['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']+lines+proof+text.splitlines()+['end'],[
        'open_loop_header_window','open_loop_header_context','open_retry_header_complete_loaded','open_retry_header_safe_loaded','open_retry_header_witness_loaded']


def open_error_bundle_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    original,_=error_route_header_certificate_lines(data,hints)
    start=original.index('theorem open_error_header_runs')+1
    end=next(i for i in range(start,len(original)) if original[i].startswith('    : runsWith'))
    parameters=original[start:end]
    first_proof=next(i for i,p in enumerate(parameters) if p.startswith('    (h'))
    data_parameters=parameters[:first_proof]
    context=[p for p in data_parameters if not p.startswith('    (resources :')]
    resource_type=next(p[17:-1] for p in data_parameters if p.startswith('    (resources :'))
    fields=[]
    globals=[]
    for parameter in parameters[first_proof:]:
        name,statement=parameter[5:-1].split(' : ',1)
        (fields if 'resources' in statement else globals).append((name,statement))
    application='bias fsBase isExternal native owned d caller stop rep number path'
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'structure OpenErrorHeaderBindings',*data_parameters,'    : Prop where']
    lines.extend('  '+name+' : '+statement for name,statement in fields)
    lines.extend([
        'def OpenErrorHeaderPhaseResources',*context,'    : Type _ :=',
        '  { resources : '+resource_type+' // OpenErrorHeaderBindings '+application+' resources }',
        'theorem OpenErrorHeaderPhaseResources.runs',*context,
        '    (resources : OpenErrorHeaderPhaseResources '+application+')',
        *['    ('+name+' : '+statement+')' for name,statement in globals],
        original[end],
        '  rcases resources with ⟨chosen,bindings⟩',
        '  exact open_error_header_runs '+application+' chosen',
        '    '+' '.join('bindings.'+name if 'resources' in statement else name for name,statement in
                       (p[5:-1].split(' : ',1) for p in parameters[first_proof:])),
        'end',
    ])
    return lines,['OpenErrorHeaderPhaseResources.runs']


def open_phase_header_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    import struct
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    offset=body.index(bytes.fromhex('be000008004c89e731c0'))
    call_offset=offset+10
    error_offset=body.index(bytes.fromhex('4889eeeba0'))
    stat_offset=body.index(bytes.fromhex('4889e689c7'))
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    raw=list(body[call_offset+23:call_offset+27])
    query_address=address+call_offset+16+struct.unpack('<i',body[call_offset+12:call_offset+16])[0]
    root=f'(Int64.ofNat (bias+{address}))'
    base=f'(Int64.ofNat (bias+{address}+{offset}))'
    call=f'(Int64.ofNat (bias+{address}+{call_offset}))'
    error=f'(Int64.ofNat (bias+{address}+{error_offset}))'
    stat=f'(Int64.ofNat (bias+{address}+{stat_offset}))'
    header=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu resources.fsBase (headerOrdinary false {header}) (headerTiny false {header}) {selector} isExternal native)'
    original,_=open_retry_header_certificate_lines(data,hints)
    first=original.index('noncomputable def open_loop_header_context')+1
    last=original.index('    : OpenRetryContext := by')
    common=original[first:last]
    common_application='bias isExternal native resources hFields hText hExternalCode hNativeCode hOpenExternal hQueryExternal hQueryNative'
    ctx=f'open_loop_header_context {common_application}'
    parameters=common+[
        '    (caller : MachineData) (stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)',
        '    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        f'    (hTextOwned : ∀ index, index < {hint["placement"][6]} → resources.owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)))',
        '    (hStop : ¬ShimAddress image bias stop)',
        '    (hLive : resources.live resources.initial)',
        '    (succeeded : ∀ (fd : UInt32), fd.toNat < 2^31 → ∀ e,',
        '      OpenLoopFrame resources.owned resources.initial e → resources.live e → e.regs.rbx=fd.toUInt64 →',
        '      e.regs.rax.toBitVec.take 32=fd.toBitVec →',
        '      FstatHeaderPhaseResources bias resources.fsBase isExternal native resources.owned (statPreparedData false e) caller',
        '        stop size bytes fd classPointer rep path)',
        '    (failed : ∀ (number : UInt32), 0 < number.toNat → number.toNat < 2^31 → number ≠ 4 → ∀ e,',
        '      OpenLoopFrame resources.owned resources.initial e → resources.live e → e.regs.rdi.toUInt32=number →',
        '      OpenErrorHeaderPhaseResources bias resources.fsBase isExternal native resources.owned e caller stop rep number path)',
    ]
    application=common_application+' caller stop size bytes classPointer rep path hTextOwned hStop hLive succeeded failed'
    external='(libcOpenExternal resources.runtime)'
    post='(fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult resources.owned resources.initial.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=resources.stream.skip (n+1))'
    byte_args=' '.join(map(str,raw))
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        'theorem open_header_error_target (bias : Nat) :',
        f'    {error}=({call}+11)+16+rel32Offset {byte_args} := by',
        f'  have raw : Int64.ofNat ({address}+{error_offset})=(Int64.ofNat ({address}+{call_offset})+11)+16+rel32Offset {byte_args} := by decide',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using congrArg (fun x : Int64 => Int64.ofNat bias+x) raw',
        f'theorem open_header_stat_base (bias : Nat) : {base}+104={stat} := by',
        '  simp only [Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        f'theorem open_header_query_distinct (bias : Nat) : {call}+11 ≠ {error} := by',
        f'  have different := code_offset_ne {root} {call_offset+11} {error_offset} (by decide) (by decide)',
        '  simpa [Int64.ofNat_add,Int64.add_assoc] using different',
        f'theorem open_header_decision_distinct (bias offset : Nat) (member : offset ∈ [0,2,5]) :',
        f'    (({call}+11)+5)+.ofNat offset ≠ {error} := by',
        f'  have bound : {call_offset+16}+offset < {error_offset} := by simp at member; omega',
        f'  have different := code_offset_ne {root} ({call_offset+16}+offset) {error_offset} bound (by decide)',
        f'  have point : (({call}+11)+5)+.ofNat offset={root}+.ofNat ({call_offset+16}+offset) := by',
        f'    change (({call}+.ofNat 11)+.ofNat 5)+.ofNat offset={root}+.ofNat ({call_offset+16}+offset)',
        '    simp only [←Int64.ofNat_add]',
        '    congr 1',
        '    omega',
        '  rw [point]',
        '  simpa only [Int64.ofNat_add] using different',
        f'theorem open_header_entry_distinct (bias : Nat) : Int64.ofNat (bias+{query_address}) ≠ {error} := by',
    ]
    low,high=sorted([query_address,address+error_offset])
    lines.extend([
        f'  have different := code_offset_ne (Int64.ofNat bias) {low} {high} (by decide) (by decide)',
        '  simpa [Int64.ofNat_add,Int64.add_assoc] using different'+('.symm' if query_address>address+error_offset else ''),
        'theorem open_header_return_inputs',*parameters,
        f'    : OpenReturnInputs ({ctx}) resources.owned caller {error} stop size bytes classPointer rep path := by',
        f'  let ctx := {ctx}',
        '  refine {',
        '    callerInclude := fun _ selected => selected',
        '    initialLive := hLive',
        '    errorTarget := ?_',
        '    queryDistinct := ?_',
        '    entryDistinct := ?_',
        '    decisionDistinct := ?_',
        '    succeeded := ?_',
        '    failed := ?_',
        '  }',
        '  · change '+error+f'= (resources.callPC+11)+16+rel32Offset {byte_args}',
        '    rw [hFields.2.2.1]',
        '    exact open_header_error_target bias',
        f'  · change resources.callPC+11 ≠ {error}',
        '    rw [hFields.2.2.1]',
        '    exact open_header_query_distinct bias',
        f'  · change resources.queryEntry ≠ {error}',
        '    rw [hFields.2.2.2.2]',
        '    exact open_header_entry_distinct bias',
        '  · intro off member',
        f'    change ((resources.callPC+11)+5)+.ofNat off ≠ {error}',
        '    rw [hFields.2.2.1]',
        '    exact open_header_decision_distinct bias off member',
        '  · intro fd signed e frame live bx ax world',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias resources.owned resources.initial.dmem e.dmem hText hTextOwned frame.memory',
        f'    change Eventually (worldWithCpu {cpu} {external})',
        '      (fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult resources.owned e.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=world)',
        '      ⟨⟨e,resources.pc+104⟩,world⟩',
        '    rw [hFields.2.1,open_header_stat_base bias]',
        '    exact fstat_prepared_header_complete_loaded bias resources.fsBase isExternal native resources.owned e caller',
        '      stop size bytes fd classPointer rep path (succeeded fd signed e frame live bx ax)',
        '      currentText hTextOwned hExternalCode hNativeCode hStop _ world',
        '  · intro number positive signed terminal e frame live numberReg',
        f'    have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias resources.owned resources.initial.dmem e.dmem hText hTextOwned frame.memory',
        '    exact OpenErrorHeaderPhaseResources.runs bias resources.fsBase isExternal native resources.owned e caller',
        '      stop rep number path (failed number positive signed terminal e frame live numberReg)',
        '      currentText hTextOwned hExternalCode hNativeCode hStop',
        'theorem open_header_phase_complete_loaded',*parameters,
        '    (n : Nat) (hPrefix : resources.stream.InterruptedPrefix n) :',
        f'    Eventually (worldWithCpu {cpu} {external}) {post}',
        '      ⟨⟨resources.initial,resources.pc⟩,resources.stream⟩ := by',
        f'  exact (open_header_return_inputs {application}).complete ({ctx}) resources.owned caller',
        f'    {error} stop size bytes classPointer rep path n hPrefix',
        'theorem open_header_phase_safe_loaded',*parameters,
        f'    ∀ count, safePrefix (worldWithCpu {cpu} {external}) (fun final => final.cpu.pc=stop) count',
        '      ⟨⟨resources.initial,resources.pc⟩,resources.stream⟩ := by',
        f'  exact (open_header_return_inputs {application}).safe ({ctx}) resources.owned caller',
        f'    {error} stop size bytes classPointer rep path',
        'theorem open_header_phase_witness_loaded',*parameters,
        '    (n : Nat) (hPrefix : resources.stream.InterruptedPrefix n) :',
        '    ∃ final : WorldState LinuxOpenStream, final.cpu.pc=stop ∧',
        '      (∃ map, MmapPhaseResult resources.owned resources.initial.dmem caller classPointer map size bytes rep path final.cpu) ∧',
        '      final.world=resources.stream.skip (n+1) := by',
        f'  exact eventually_world_witness {cpu} {external} (libcOpenExternal_witness resources.runtime) _ _',
        f'    (open_header_phase_complete_loaded {application} n hPrefix)',
        'end',
    ])
    # The safe theorem has no finite-prefix premise.
    index=lines.index('theorem open_header_phase_safe_loaded')+1+len(parameters)
    lines[index]='    : '+lines[index].lstrip()
    return lines,[
        'open_header_error_target','open_header_stat_base','open_header_query_distinct','open_header_decision_distinct',
        'open_header_entry_distinct','open_header_return_inputs','open_header_phase_complete_loaded',
        'open_header_phase_safe_loaded','open_header_phase_witness_loaded']


def post_once_header_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    initial=f'(Int64.ofNat (bias+{address}+56))'
    loop=f'(Int64.ofNat (bias+{address}+64))'
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    header=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu resources.fsBase (headerOrdinary false {header}) (headerTiny false {header}) {selector} isExternal native)'
    original,_=open_phase_header_certificate_lines(data,hints)
    first=original.index('theorem open_header_phase_complete_loaded')+1
    last=original.index('    (n : Nat) (hPrefix : resources.stream.InterruptedPrefix n) :')
    parameters=original[first:last]+[
        '    (d : MachineData)',
        '    (hInitial : resources.initial={openInitialData false d with status := ⟨false,true,false,true,false,false⟩})',
        '    (hStringTag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1=some 249)',
    ]
    common='bias isExternal native resources hFields hText hExternalCode hNativeCode hOpenExternal hQueryExternal hQueryNative'
    application=common+' caller stop size bytes classPointer rep path hTextOwned hStop hLive succeeded failed'
    post='(fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult resources.owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=resources.stream.skip (n+1))'
    external='(libcOpenExternal resources.runtime)'
    start=[
        '  have memory : resources.initial.dmem=d.dmem := by rw [hInitial]; rfl',
        f'  have text : TextLoaded image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias d.dmem := by',
        '    simpa only [memory] using hText',
        '  have prepared := open_initial_header_complete_loaded resources.fsBase isExternal native d bias text',
        '    hExternalCode hNativeCode hStringTag '+external+' resources.stream',
    ]
    resumed=[
        '  intro state ready',
        '  rcases state with ⟨⟨current,pc⟩,world⟩',
        '  rcases ready with ⟨next,data,worldReady⟩',
        '  dsimp only at next data worldReady',
        '  subst current world pc',
        f'  have point : {initial}+8=resources.pc := by',
        '    rw [hFields.2.1]',
        '    simp only [Int64.ofNat_add,Int64.add_assoc]',
        '    rfl',
        '  rw [point,←hInitial]',
    ]
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        'theorem post_once_header_complete_loaded',*parameters,
        '    (n : Nat) (hPrefix : resources.stream.InterruptedPrefix n) :',
        f'    Eventually (worldWithCpu {cpu} {external}) {post} ⟨⟨d,{initial}⟩,resources.stream⟩ := by',
        *start,
        f'  refine eventually_trans (worldWithCpu {cpu} {external}) _ _ _ prepared ?_',
        *resumed,
        f'  simpa only [memory] using open_header_phase_complete_loaded {application} n hPrefix',
        'theorem post_once_header_safe_loaded',*parameters,
        f'    : ∀ count, safePrefix (worldWithCpu {cpu} {external}) (fun final => final.cpu.pc=stop) count',
        f'      ⟨⟨d,{initial}⟩,resources.stream⟩ := by',
        '  intro count',*start,
        '  apply eventually_safePrefix prepared',*resumed,
        f'  exact open_header_phase_safe_loaded {application} count',
        'theorem post_once_header_witness_loaded',*parameters,
        '    (n : Nat) (hPrefix : resources.stream.InterruptedPrefix n) :',
        '    ∃ final : WorldState LinuxOpenStream, final.cpu.pc=stop ∧',
        '      (∃ map, MmapPhaseResult resources.owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧',
        '      final.world=resources.stream.skip (n+1) := by',
        f'  exact eventually_world_witness {cpu} {external} (libcOpenExternal_witness resources.runtime) _ _',
        f'    (post_once_header_complete_loaded {application} d hInitial hStringTag n hPrefix)',
        'end',
    ]
    return lines,['post_once_header_complete_loaded','post_once_header_safe_loaded','post_once_header_witness_loaded']


def prologue_header_certificate_lines(data,hints,globals_found):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    offset,address,*_=hint['placement']
    lines,header,cpu,old_cpu=header_window_lines(data,hints,0,51,'prologue_header_window')
    original,_=prologue_certificate_lines(data,hints,globals_found)
    start=original.index('theorem prologue_fetched_complete_loaded {World : Type}')
    text='\n'.join(original[start:])
    for suffix in ['complete_loaded','safe_loaded','witness_loaded']:
        text=text.replace('prologue_fetched_'+suffix,'prologue_header_'+suffix)
    text=text.replace(old_cpu,cpu)
    text=text.replace('PrologueRuntimeResources.from_elf','PrologueRuntimeResources.header_from_elf',1)
    marker='    (prologue_init_target bias) (prologue_once_target bias) _ hExternalCode hNativeCode external world'
    assert marker in text
    text=text.replace(marker,marker+'\n    '+cpu+' (prologue_header_window bias fsBase isExternal native)',1)
    return ['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']+lines+text.splitlines()+['end'],[
        'prologue_header_window','prologue_header_complete_loaded','prologue_header_safe_loaded','prologue_header_witness_loaded']


def once_header_certificate_lines(data,hints,globals_found):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    import struct
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    init_hint=hints['map_init']
    init_address=init_hint['placement'][1]
    init_code=data[init_hint['placement'][0]:init_hint['placement'][0]+39]
    registration_address=init_address+27+struct.unpack_from('<i',init_code,23)[0]
    registration=f'(Int64.ofNat (bias+{registration_address}))'
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    lines,header,cpu,old_cpu=header_window_lines(data,hints,51,5,'once_header_call_window')
    init=f'(Int64.ofNat (bias+{init_address}))'
    selector=f'(initializerScalar {init})'
    lines.extend([
        'theorem initializer_header_window (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool)',
        '    (native : Int64 → Option (MachineState → Effects)) (d : MachineData) (offset : Nat)',
        '    (bound : offset < 39) :',
        f'    optionalCpuEngine {cpu} ⟨d,{init}+.ofNat offset⟩=',
        f'      optionalCpuEngine {old_cpu} ⟨d,{init}+.ofNat offset⟩ := by',
        f'  have preserved := headerCpu_prefix fsBase {selector} isExternal native (Int64.ofNat bias) d',
        f'    ({address}+{dispatch}) ({init_address}+offset) (by omega) (by decide)',
        '  simpa only [Int64.ofNat_add,Int64.add_assoc] using preserved',
    ])
    original,_=once_certificate_lines(data,hints,globals_found)
    start=original.index('theorem once_fetched_complete_loaded {World : Type}')
    text='\n'.join(original[start:])
    for suffix in ['complete_loaded','safe_loaded','witness_loaded']:
        text=text.replace('once_fetched_'+suffix,'once_header_'+suffix)
    text=text.replace(old_cpu,cpu)
    text=text.replace('resources : OnceRuntimeResources '+cpu,'resources : OnceRuntimeResources '+old_cpu)
    text=text.replace('OnceRuntimeResources.from_elf','OnceRuntimeResources.header_from_elf',1)
    marker='    hExternalCode hNativeCode hRegisterExternal hRegisterNative onceRuntime hOnceNative'
    assert marker in text
    record='⟨'+','.join(map(str,hint['placement']))+'⟩'
    indexes=f"{hint['symtab']} {hint['symbol']} {hint['load']}"
    addition=[
        '    '+cpu+' ?_ (initializer_header_window bias fsBase isExternal native) ?_ ?_',
        '  · have preserved := once_header_call_window bias fsBase isExternal native d 0 (by decide)',
        '    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using preserved',
        '  · intro e',
        f"    apply headerCpu_native_preserved image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch}",
        f'      {header} fsBase {selector} isExternal native',
        '      (by decide) mochi_mmap_open_placement rfl (by decide) hNativeCode',
        '    rw [hRegisterNative]',
        '    simp',
        '  · intro state outside',
        f"    exact headerCpu_outside_shim image {list(b'mochi_mmap_open')} {indexes} {record} bias {dispatch}",
        f'      {header} fsBase {selector} isExternal native',
        '      (by decide) mochi_mmap_open_placement rfl (by decide) state outside',
    ]
    text=text.replace(marker,marker+'\n'+'\n'.join(addition),1)
    return ['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']+lines+text.splitlines()+['end'],[
        'once_header_call_window','initializer_header_window','once_header_complete_loaded','once_header_safe_loaded','once_header_witness_loaded']


def entry_header_certificate_lines(data,hints,globals_found):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    header=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    base=f'(Int64.ofNat (bias+{address}))'
    call=f'(Int64.ofNat (bias+{address}+51))'
    init=f'(Int64.ofNat (bias+{hints["map_init"]["placement"][1]}))'
    old_cpu=f'(shimCpu fsBase (initializerScalar {init}) isExternal native)'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header}) (headerTiny false {header}) (initializerScalar {init}) isExternal native)'
    original,_=entry_certificate_lines(data,hints,globals_found)
    text='\n'.join(original)
    for suffix in ['complete_loaded','safe_loaded','witness_loaded']:
        text=text.replace('entry_fetched_'+suffix,'entry_header_'+suffix)
    text=text.replace(old_cpu,cpu)
    text=text.replace('OnceRuntimeResources '+cpu,'OnceRuntimeResources '+old_cpu)
    text=text.replace(f'available runtime e ({base}+51)',f'available runtime e {call}')
    first=text.index(' := by')+len(' := by')
    last=text.index('theorem entry_header_safe_loaded')
    proof=[
        '',
        '  have prepared := prologue_header_complete_loaded isExternal native owned saveOwned prepareOwned',
        '    fsBase caller bias stop canary prologue hText hExternalCode hNativeCode external world',
        f'  refine eventually_trans (worldWithCpu {cpu} external) _ _ _ prepared ?_',
        '  intro state ready',
        '  rcases state with ⟨⟨saved,pc⟩,w⟩',
        '  rcases ready with ⟨next,frame,worldReady⟩',
        '  dsimp only at next worldReady',
        '  subst pc w',
        f'  have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned caller.dmem saved.dmem hText hTextOwned frame.frame',
        '  have completed := once_header_complete_loaded fsBase isExternal native external world owned preserved preResources',
        '    available runtime onceRuntime saved bias callbackReturn live (once saved frame) currentText',
        '    (hCallbackText saved frame) hExternalCode hNativeCode hRegisterExternal hRegisterNative hOnceNative',
        f'  have point : {base}+51={call} := by simp only [Int64.ofNat_add]; rfl',
        '  simp only [←point] at completed',
        f'  apply eventually_weaken (worldWithCpu {cpu} external) _ _ _ ?_ completed',
        '  intro final returned',
        '  exact ⟨saved,frame,returned⟩',
        '',
    ]
    text=text[:first]+'\n'.join(proof)+text[last:]
    return ['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny']+text.splitlines()+['end'],[
        'entry_header_complete_loaded','entry_header_safe_loaded','entry_header_witness_loaded']


def post_once_bundle_certificate_lines(data,hints):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    import re
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    header=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    initial=f'(Int64.ofNat (bias+{address}+56))'
    selector=f'(initializerScalar (Int64.ofNat (bias+{hints["map_init"]["placement"][1]})))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header}) (headerTiny false {header}) {selector} isExternal native)'
    original,_=post_once_header_certificate_lines(data,hints)
    a=original.index('theorem post_once_header_complete_loaded')+1
    b=original.index('    (n : Nat) (hPrefix : resources.stream.InterruptedPrefix n) :')
    fields=dict(re.findall(r'^    \((\w+) : ([\s\S]*?)\)(?=\n    \(|\Z)','\n'.join(original[a:b]),re.M))
    context=[
        '    (bias : Nat) (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))',
        '    (owned : BitVec 64 → Prop) (d caller : MachineData) (stop : Int64) (size : UInt64) (bytes : ByteArray)',
        '    (classPointer : UInt64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        '    (stream : LinuxOpenStream) (openRuntime : LinuxOpenReply → MachineState → Effects)',
    ]
    application='bias fsBase isExternal native owned d caller stop size bytes classPointer rep path stream openRuntime'
    selected=['hFields','hOpenExternal','hQueryExternal','hQueryNative','hInitial','hStringTag','hLive']
    lines=['section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
           'def PostOnceHeaderPhaseResources',*context,'    : Type _ :=',
           "  Σ' (call : OpenRetryRuntimeResources),",
           "  Σ' (bindings : call.owned=owned ∧ call.fsBase=fsBase ∧ call.runtime=openRuntime ∧ call.stream=stream),"]
    for name in selected:
        lines.append("  Σ' ("+name+' : '+re.sub(r'\bresources\b','call',fields[name])+'),')
    lines.append('  ('+re.sub(r'\bresources\b','call',fields['succeeded'])+') × ('+re.sub(r'\bresources\b','call',fields['failed'])+')')
    globals=[
        f'    (hText : TextLoaded image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias d.dmem)',
        f'    (hTextOwned : ∀ index, index < {hint["placement"][6]} → owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)))',
        '    (hExternalCode : ∀ pc, ShimAddress image bias pc → isExternal pc=false)',
        '    (hNativeCode : ∀ pc, ShimAddress image bias pc → native pc=none)',
        '    (hStop : ¬ShimAddress image bias stop)',
    ]
    unpack=[
        '  rcases resources with ⟨call,bindings,hFields,hOpenExternal,hQueryExternal,hQueryNative,hInitial,hStringTag,hLive,succeeded,failed⟩',
        '  rcases bindings with ⟨owner,fs,runtime,streamReady⟩',
        '  have memory : call.initial.dmem=d.dmem := by rw [hInitial]; rfl',
        f'  have text : TextLoaded image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias call.initial.dmem := by',
        '    simpa only [memory] using hText',
        f'  have textOwned : ∀ index, index < {hint["placement"][6]} → call.owned (BitVec.ofNat 64 (bias+{hint["placement"][5]}+index)) := by',
        '    simpa only [owner] using hTextOwned',
    ]
    call_args='bias isExternal native call hFields text hExternalCode hNativeCode hOpenExternal hQueryExternal hQueryNative caller stop size bytes classPointer rep path textOwned hStop hLive succeeded failed d hInitial hStringTag'
    lines.extend([
        'theorem PostOnceHeaderPhaseResources.complete',*context,
        '    (resources : PostOnceHeaderPhaseResources '+application+')',*globals,
        '    (n : Nat) (hPrefix : stream.InterruptedPrefix n) :',
        f'    Eventually (worldWithCpu {cpu} (libcOpenExternal openRuntime))',
        '      (fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧',
        f'        final.world=stream.skip (n+1)) ⟨⟨d,{initial}⟩,stream⟩ := by',
        *unpack,
        '  have responsivePrefix : call.stream.InterruptedPrefix n := by simpa only [streamReady] using hPrefix',
        '  have completed := post_once_header_complete_loaded '+call_args+' n responsivePrefix',
        '  simpa only [owner,fs,runtime,streamReady] using completed',
        'theorem PostOnceHeaderPhaseResources.safe',*context,
        '    (resources : PostOnceHeaderPhaseResources '+application+')',*globals,
        f'    : ∀ count, safePrefix (worldWithCpu {cpu} (libcOpenExternal openRuntime))',
        f'      (fun final => final.cpu.pc=stop) count ⟨⟨d,{initial}⟩,stream⟩ := by',
        *unpack,
        '  have checked := post_once_header_safe_loaded '+call_args,
        '  simpa only [owner,fs,runtime,streamReady] using checked',
        'end',
    ])
    return lines,['PostOnceHeaderPhaseResources.complete','PostOnceHeaderPhaseResources.safe']


def constructor_header_certificate_lines(data,hints,globals_found):
    open_file_offset=hints["mochi_mmap_open"]["placement"][0]
    if data[open_file_offset+20] == 0xb8:
        return [], []
    hint=hints['mochi_mmap_open']
    file_offset,address,length,*_=hint['placement']
    body=data[file_offset:file_offset+length]
    dispatch=body.index(bytes.fromhex('4183fc080f83'))
    base=f'(Int64.ofNat (bias+{address}))'
    initial=f'(Int64.ofNat (bias+{address}+56))'
    header=f'(Int64.ofNat (bias+{address}+{dispatch}))'
    init=f'(Int64.ofNat (bias+{hints["map_init"]["placement"][1]}))'
    control=f'(Int64.ofNat (bias+{globals_found["map_once"]["placement"][0]}))'
    foreach=f'(Int64.ofNat (bias+{hints["map_foreach"]["placement"][1]}))'
    finalizer=f'(Int64.ofNat (bias+{hints["map_finalize"]["placement"][1]}))'
    slot=f'(Int64.ofNat (bias+{globals_found["map_class"]["placement"][0]}))'
    cpu=f'(headerCpu fsBase (headerOrdinary false {header}) (headerTiny false {header}) (initializerScalar {init}) isExternal native)'
    external='(libcOpenExternal openRuntime)'
    ready=f'OpenEntryReady owned false fsBase caller {init} {control} stop canary'
    original,_=entry_header_certificate_lines(data,hints,globals_found)
    first=original.index('theorem entry_header_complete_loaded {World : Type}')+1
    last=next(i for i in range(first,len(original)) if original[i].startswith('    : Eventually'))
    parameters=original[first:last]
    parameters=[p.replace('    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)',
                          '    (openRuntime : LinuxOpenReply → MachineState → Effects) (stream : LinuxOpenStream)')
                .replace('external world',external+' stream') for p in parameters]
    parameters += [
        '    (size : UInt64) (bytes : ByteArray) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)',
        '    (hStop : ¬ShimAddress image bias stop)',
        f'    (after : ∀ saved, {ready} saved → ∀ (e : MachineData) (classPointer : UInt64),',
        '      OpenLoopFrame owned saved e →',
        f'      Mem.loadInt e.dmem {slot}.toBitVec 8=some classPointer.toNat →',
        f'      ExternalClassMemory e.dmem classPointer {finalizer}.toUInt64 {foreach}.toUInt64 →',
        '      live e classPointer →',
        '      PostOnceHeaderPhaseResources bias fsBase isExternal native owned e caller stop size bytes classPointer rep path stream openRuntime)',
    ]
    entry_application='fsBase isExternal native '+external+' stream owned saveOwned prepareOwned preserved preResources available runtime onceRuntime caller bias callbackReturn stop canary live prologue once hText hTextOwned hCallbackText hExternalCode hNativeCode hRegisterExternal hRegisterNative hOnceNative'
    application='fsBase isExternal native openRuntime stream owned saveOwned prepareOwned preserved preResources available runtime onceRuntime caller bias callbackReturn stop canary live prologue once hText hTextOwned hCallbackText hExternalCode hNativeCode hRegisterExternal hRegisterNative hOnceNative size bytes rep path hStop after'
    unpack=[
        '  intro state returned',
        '  rcases returned with ⟨saved,savedReady,pc,⟨classPointer,frame,global,classMemory,live⟩,worldReady⟩',
        '  have memory : ∀ p, owned p → state.cpu.data.dmem.get? p=caller.dmem.get? p :=',
        '    fun p selected => (frame.memory p selected).trans (savedReady.frame p selected)',
        f'  have currentText := TextLoaded.frame image {hint["placement"][4]} {hint["placement"][5]} {hint["placement"][6]} bias owned caller.dmem state.cpu.data.dmem hText hTextOwned memory',
        '  let resources := after saved savedReady state.cpu.data classPointer frame global classMemory live',
    ]
    post='(fun final => final.cpu.pc=stop ∧ (∃ classPointer map, MmapPhaseResult owned caller.dmem caller classPointer map size bytes rep path final.cpu) ∧ final.world=stream.skip (n+1))'
    lines=[
        'section','attribute [local irreducible] headerCpu headerOrdinary headerTiny',
        f'theorem constructor_header_post_once_base (bias : Nat) : ({base}+51)+5={initial} := by',
        '  simp only [Int64.ofNat_add,Int64.add_assoc]',
        '  rfl',
        'theorem constructor_header_complete_loaded',*parameters,
        '    (n : Nat) (hPrefix : stream.InterruptedPrefix n) :',
        f'    Eventually (worldWithCpu {cpu} {external}) {post} ⟨⟨caller,{base}⟩,stream⟩ := by',
        '  have entered := entry_header_complete_loaded '+entry_application,
        f'  refine eventually_trans (worldWithCpu {cpu} {external}) _ _ _ entered ?_',
        *unpack,
        '  have body := PostOnceHeaderPhaseResources.complete bias fsBase isExternal native owned state.cpu.data caller',
        '    stop size bytes classPointer rep path stream openRuntime resources currentText hTextOwned hExternalCode hNativeCode hStop n hPrefix',
        f'  have current : Eventually (worldWithCpu {cpu} {external})',
        '      (fun final => final.cpu.pc=stop ∧ (∃ map, MmapPhaseResult owned state.cpu.data.dmem caller classPointer map size bytes rep path final.cpu) ∧',
        '        final.world=stream.skip (n+1)) state := by',
        '    rcases state with ⟨⟨e,nextPC⟩,w⟩',
        '    dsimp only at pc worldReady body',
        '    subst nextPC w',
        '    simpa only [constructor_header_post_once_base bias] using body',
        f'  apply eventually_weaken (worldWithCpu {cpu} {external}) _ _ _ ?_ current',
        '  intro final result',
        '  rcases result with ⟨pc,⟨map,represented⟩,worldReady⟩',
        '  exact ⟨pc,⟨classPointer,map,represented.memory_frame memory⟩,worldReady⟩',
        'theorem constructor_header_safe_loaded',*parameters,
        f'    : ∀ count, safePrefix (worldWithCpu {cpu} {external}) (fun final => final.cpu.pc=stop) count',
        f'      ⟨⟨caller,{base}⟩,stream⟩ := by',
        '  intro count',
        '  have entered := entry_header_complete_loaded '+entry_application,
        '  apply eventually_safePrefix entered',*unpack,
        '  have body := PostOnceHeaderPhaseResources.safe bias fsBase isExternal native owned state.cpu.data caller',
        '    stop size bytes classPointer rep path stream openRuntime resources currentText hTextOwned hExternalCode hNativeCode hStop count',
        '  rcases state with ⟨⟨e,nextPC⟩,w⟩',
        '  dsimp only at pc worldReady body',
        '  subst nextPC w',
        '  simpa only [constructor_header_post_once_base bias] using body',
        'theorem constructor_header_witness_loaded',*parameters,
        '    (n : Nat) (hPrefix : stream.InterruptedPrefix n) :',
        '    ∃ final : WorldState LinuxOpenStream, final.cpu.pc=stop ∧',
        '      (∃ classPointer map, MmapPhaseResult owned caller.dmem caller classPointer map size bytes rep path final.cpu) ∧',
        '      final.world=stream.skip (n+1) := by',
        f'  exact eventually_world_witness {cpu} {external} (libcOpenExternal_witness openRuntime) _ _',
        f'    (constructor_header_complete_loaded {application} n hPrefix)',
        'end',
    ]
    return lines,['constructor_header_post_once_base','constructor_header_complete_loaded','constructor_header_safe_loaded','constructor_header_witness_loaded']


def lean_certificate(path, data, hints, phnum):
    lines = [
        "import MochiMmap.ElfAccessor",
        "import MochiMmap.Safety",
        "import MochiMmap.ElfGlobals",
        "import MochiMmap.ElfInit",
        "import MochiMmap.InitResources",
        "import MochiMmap.DecoderRanges",
        "import MochiMmap.ElfShimScope",
        "import MochiMmap.ElfPrologue",
        "import MochiMmap.PrologueResources",
        "import MochiMmap.ElfMmap",
        "import MochiMmap.MmapShim",
        "import MochiMmap.OnceResources",
        "import MochiMmap.ElfConstructorEntry",
        "import MochiMmap.ElfOpenRetry",
        "import MochiMmap.ElfOpenInitial",
        "import MochiMmap.ElfFstat",
        "import MochiMmap.ElfMalloc",
        "import MochiMmap.ElfMapInit",
        "import MochiMmap.IOResources",
        "import MochiMmap.ExternalResources",
        "import MochiMmap.CloseVexResources",
        "import MochiMmap.ErrorRouteResources",
        "import MochiMmap.NoMemoryCleanupResources",
        "import MochiMmap.StatCleanupResources",
        "import MochiMmap.MmapCleanupResources",
        "import MochiMmap.HeaderCopyResources",
        "import MochiMmap.IOHeaderResources",
        "import MochiMmap.InstructionWindowPlacement",
        "import MochiMmap.HeaderScope",
        "import MochiMmap.SuffixHeaderInputs",
        "import MochiMmap.HeaderPrepareCpu",
        "import MochiMmap.HeaderPrepareResources",
        "import MochiMmap.MmapDispatchInputs",
        "import MochiMmap.DecodeHeaderResources",
        "import MochiMmap.CleanupHeaderResources",
        "import MochiMmap.ErrorRouteHeader",
        "import MochiMmap.MmapPhaseReturns",
        "import MochiMmap.PrefixInputs",
        "import MochiMmap.MapInitReturns",
        "import MochiMmap.AllocationStatReturns",
        "import MochiMmap.StatPrepareRetarget",
        "import MochiMmap.OpenRetarget",
        "import MochiMmap.OpenReturns",
        "import MochiMmap.EntryHeaderInputs",
        "import MochiMmap.OpenSafety",
        "import MochiMmap.WorldWitness",
        "import MochiMmap.PrefixSafety",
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

    globals_found = global_hints(data)
    for name, hint in sorted(globals_found.items()):
        encoded = str(list(name.encode("ascii")))
        indexes = f"{hint['symtab']} {hint['symbol']} {hint['load']}"
        placement = "⟨" + ",".join(map(str, hint["placement"])) + "⟩"
        address, size, *_ = hint["placement"]
        lines.extend([
            f"theorem {name}_placement : locateBss image {encoded} {indexes} = some {placement} := by decide",
            f"theorem {name}_zero_loaded (bias : Nat) (env : DataMem) :",
            f"    ∃ mem, Mem.loadInt mem (BitVec.ofNat 64 (bias+{address})) {size} = some 0 := by",
            f"  exact bss_object_loads image {encoded} {indexes} {placement} bias env {name}_placement",
        ])
        reports.extend([name + "_placement", name + "_zero_loaded"])

    once = globals_found["map_once"]
    klass = globals_found["map_class"]
    lower = "⟨" + ",".join(map(str, once["placement"])) + "⟩"
    higher = "⟨" + ",".join(map(str, klass["placement"])) + "⟩"
    once_address, once_size, *_ = once["placement"]
    class_address, class_size, *_ = klass["placement"]
    _, _, _, _, text_offset, text_address, text_size, *_ = hints["mochi_mmap_u8"]["placement"]
    wrong = list(once["placement"])
    wrong[0] += 1
    wrong_placement = "⟨" + ",".join(map(str, wrong)) + "⟩"
    encoded = str(list(b"map_once"))
    indexes = f"{once['symtab']} {once['symbol']} {once['load']}"
    lines.extend([
        "theorem initial_globals_loads (bias : Nat) (env : DataMem) :",
        f"    ∃ mem, TextLoaded image {text_offset} {text_address} {text_size} bias mem ∧",
        f"      Mem.loadInt mem (BitVec.ofNat 64 (bias+{once_address})) {once_size} = some 0 ∧",
        f"      Mem.loadInt mem (BitVec.ofNat 64 (bias+{class_address})) {class_size} = some 0 := by",
        f"  exact text_bss_loads image {text_offset} {text_address} {text_size} bias env {lower} {higher}",
        "    (by rw [image_size]; decide) (by rw [image_size]; decide)",
        "    (by decide) (by decide) (by decide)",
        f"theorem reject_global_symbol : locateBss image {encoded} {once['symtab']} 0 {once['load']} = none := by decide",
        f"theorem reject_global_segment : locateBss image {encoded} {once['symtab']} {once['symbol']} {phnum} = none := by decide",
        f"theorem reject_global_address : locateBss image {encoded} {indexes} ≠ some {wrong_placement} := by decide",
    ])
    reports.extend(["initial_globals_loads", "reject_global_symbol", "reject_global_segment",
                    "reject_global_address"])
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

    init_lines, init_reports = init_certificate_lines(data, hints, globals_found)
    lines.extend(init_lines)
    reports.extend(init_reports)
    scope_lines, scope_reports = shim_scope_certificate_lines(hints)
    lines.extend(scope_lines)
    reports.extend(scope_reports)
    prologue_lines, prologue_reports = prologue_certificate_lines(data, hints, globals_found)
    lines.extend(prologue_lines)
    reports.extend(prologue_reports)
    mmap_lines, mmap_reports = mmap_certificate_lines(data, hints)
    lines.extend(mmap_lines)
    reports.extend(mmap_reports)
    once_lines, once_reports = once_certificate_lines(data, hints, globals_found)
    lines.extend(once_lines)
    reports.extend(once_reports)
    entry_lines, entry_reports = entry_certificate_lines(data, hints, globals_found)
    lines.extend(entry_lines)
    reports.extend(entry_reports)
    retry_lines, retry_reports = open_retry_certificate_lines(data, hints)
    lines.extend(retry_lines)
    reports.extend(retry_reports)
    initial_lines, initial_reports = open_initial_certificate_lines(data, hints)
    lines.extend(initial_lines)
    reports.extend(initial_reports)
    stat_lines, stat_reports = stat_certificate_lines(data, hints)
    lines.extend(stat_lines)
    reports.extend(stat_reports)
    malloc_lines, malloc_reports = malloc_certificate_lines(data, hints)
    lines.extend(malloc_lines)
    reports.extend(malloc_reports)
    map_lines, map_reports = map_init_certificate_lines(data, hints)
    lines.extend(map_lines)
    reports.extend(map_reports)
    io_lines, io_reports = io_certificate_lines(data, hints)
    lines.extend(io_lines)
    reports.extend(io_reports)
    external_lines, external_reports = external_certificate_lines(data, hints)
    lines.extend(external_lines)
    reports.extend(external_reports)
    class_lines, class_reports = class_vex_certificate_lines(data, hints)
    lines.extend(class_lines)
    reports.extend(class_reports)
    close_lines, close_reports = close_vex_certificate_lines(data, hints)
    lines.extend(close_lines)
    reports.extend(close_reports)
    error_io_lines, error_io_reports = error_io_certificate_lines(data, hints)
    lines.extend(error_io_lines)
    reports.extend(error_io_reports)
    decoder_lines, decoder_reports = decode_error_certificate_lines(data, hints)
    lines.extend(decoder_lines)
    reports.extend(decoder_reports)
    error_route_lines, error_route_reports = error_route_certificate_lines(data, hints)
    lines.extend(error_route_lines)
    reports.extend(error_route_reports)
    no_memory_cleanup_lines, no_memory_cleanup_reports = no_memory_cleanup_certificate_lines(data, hints)
    lines.extend(no_memory_cleanup_lines)
    reports.extend(no_memory_cleanup_reports)
    stat_cleanup_lines, stat_cleanup_reports = stat_cleanup_certificate_lines(data, hints)
    lines.extend(stat_cleanup_lines)
    reports.extend(stat_cleanup_reports)
    free_error_lines, free_error_reports = free_error_certificate_lines(data, hints)
    lines.extend(free_error_lines)
    reports.extend(free_error_reports)
    mmap_cleanup_lines, mmap_cleanup_reports = mmap_cleanup_certificate_lines(data, hints)
    lines.extend(mmap_cleanup_lines)
    reports.extend(mmap_cleanup_reports)
    header_copy_lines, header_copy_reports = header_copy_certificate_lines(data, hints)
    lines.extend(header_copy_lines)
    reports.extend(header_copy_reports)
    io_header_lines, io_header_reports = io_header_certificate_lines(data, hints)
    lines.extend(io_header_lines)
    reports.extend(io_header_reports)
    close_header_lines, close_header_reports = close_header_certificate_lines(data, hints)
    lines.extend(close_header_lines)
    reports.extend(close_header_reports)
    header_vex_lines, header_vex_reports = header_vex_certificate_lines(data, hints)
    lines.extend(header_vex_lines)
    reports.extend(header_vex_reports)
    header_prepare_lines, header_prepare_reports = header_prepare_certificate_lines(data, hints)
    lines.extend(header_prepare_lines)
    reports.extend(header_prepare_reports)
    mmap_header_lines, mmap_header_reports = mmap_header_certificate_lines(data, hints)
    lines.extend(mmap_header_lines)
    reports.extend(mmap_header_reports)
    error_header_lines, error_header_reports = error_header_certificate_lines(data, hints)
    lines.extend(error_header_lines)
    reports.extend(error_header_reports)
    decode_header_lines, decode_header_reports = decode_header_certificate_lines(data, hints)
    lines.extend(decode_header_lines)
    reports.extend(decode_header_reports)
    error_route_header_lines, error_route_header_reports = error_route_header_certificate_lines(data, hints)
    lines.extend(error_route_header_lines)
    reports.extend(error_route_header_reports)
    cleanup_header_lines, cleanup_header_reports = cleanup_header_certificate_lines(data, hints)
    lines.extend(cleanup_header_lines)
    reports.extend(cleanup_header_reports)
    mmap_phase_header_lines, mmap_phase_header_reports = mmap_phase_header_certificate_lines(data, hints)
    lines.extend(mmap_phase_header_lines)
    reports.extend(mmap_phase_header_reports)
    prefix_header_lines, prefix_header_reports = prefix_header_certificate_lines(data, hints)
    lines.extend(prefix_header_lines)
    reports.extend(prefix_header_reports)
    mmap_phase_bundle_lines, mmap_phase_bundle_reports = mmap_phase_bundle_certificate_lines(data, hints)
    lines.extend(mmap_phase_bundle_lines)
    reports.extend(mmap_phase_bundle_reports)
    close_header_bundle_lines, close_header_bundle_reports = close_header_bundle_certificate_lines(data, hints)
    lines.extend(close_header_bundle_lines)
    reports.extend(close_header_bundle_reports)
    map_init_header_phase_lines, map_init_header_phase_reports = map_init_header_phase_certificate_lines(data, hints)
    lines.extend(map_init_header_phase_lines)
    reports.extend(map_init_header_phase_reports)
    map_init_bundle_lines, map_init_bundle_reports = map_init_bundle_certificate_lines(data, hints)
    lines.extend(map_init_bundle_lines)
    reports.extend(map_init_bundle_reports)
    no_memory_bundle_lines, no_memory_bundle_reports = no_memory_bundle_certificate_lines(data, hints)
    lines.extend(no_memory_bundle_lines)
    reports.extend(no_memory_bundle_reports)
    malloc_header_phase_lines, malloc_header_phase_reports = malloc_header_phase_certificate_lines(data, hints)
    lines.extend(malloc_header_phase_lines)
    reports.extend(malloc_header_phase_reports)
    malloc_bundle_lines, malloc_bundle_reports = malloc_bundle_certificate_lines(data, hints)
    lines.extend(malloc_bundle_lines)
    reports.extend(malloc_bundle_reports)
    stat_cleanup_bundle_lines, stat_cleanup_bundle_reports = stat_cleanup_bundle_certificate_lines(data, hints)
    lines.extend(stat_cleanup_bundle_lines)
    reports.extend(stat_cleanup_bundle_reports)
    fstat_header_phase_lines, fstat_header_phase_reports = fstat_header_phase_certificate_lines(data, hints)
    lines.extend(fstat_header_phase_lines)
    reports.extend(fstat_header_phase_reports)
    fstat_bundle_lines, fstat_bundle_reports = fstat_bundle_certificate_lines(data, hints)
    lines.extend(fstat_bundle_lines)
    reports.extend(fstat_bundle_reports)
    stat_prepare_header_lines, stat_prepare_header_reports = stat_prepare_header_certificate_lines(data, hints)
    lines.extend(stat_prepare_header_lines)
    reports.extend(stat_prepare_header_reports)
    fstat_prepared_header_lines, fstat_prepared_header_reports = fstat_prepared_header_certificate_lines(data, hints)
    lines.extend(fstat_prepared_header_lines)
    reports.extend(fstat_prepared_header_reports)
    open_initial_header_lines, open_initial_header_reports = open_initial_header_certificate_lines(data, hints)
    lines.extend(open_initial_header_lines)
    reports.extend(open_initial_header_reports)
    open_retry_header_lines, open_retry_header_reports = open_retry_header_certificate_lines(data, hints)
    lines.extend(open_retry_header_lines)
    reports.extend(open_retry_header_reports)
    open_error_bundle_lines, open_error_bundle_reports = open_error_bundle_certificate_lines(data, hints)
    lines.extend(open_error_bundle_lines)
    reports.extend(open_error_bundle_reports)
    open_phase_header_lines, open_phase_header_reports = open_phase_header_certificate_lines(data, hints)
    lines.extend(open_phase_header_lines)
    reports.extend(open_phase_header_reports)
    post_once_header_lines, post_once_header_reports = post_once_header_certificate_lines(data, hints)
    lines.extend(post_once_header_lines)
    reports.extend(post_once_header_reports)
    prologue_header_lines, prologue_header_reports = prologue_header_certificate_lines(data, hints, globals_found)
    lines.extend(prologue_header_lines)
    reports.extend(prologue_header_reports)
    once_header_lines, once_header_reports = once_header_certificate_lines(data, hints, globals_found)
    lines.extend(once_header_lines)
    reports.extend(once_header_reports)
    entry_header_lines, entry_header_reports = entry_header_certificate_lines(data, hints, globals_found)
    lines.extend(entry_header_lines)
    reports.extend(entry_header_reports)
    post_once_bundle_lines, post_once_bundle_reports = post_once_bundle_certificate_lines(data, hints)
    lines.extend(post_once_bundle_lines)
    reports.extend(post_once_bundle_reports)
    constructor_header_lines, constructor_header_reports = constructor_header_certificate_lines(data, hints, globals_found)
    lines.extend(constructor_header_lines)
    reports.extend(constructor_header_reports)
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
