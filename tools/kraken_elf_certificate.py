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
    lines.extend([
        "theorem mmap_complete_loaded {World : Type}",
        *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        "    Eventually (worldWithCpu (constructorCpu fsBase isExternal native) external)",
        f"      {post} ⟨⟨d,{base}⟩,world⟩ := by",
        f"  apply MmapRuntimeResources.from_elf image {list(b'mochi_mmap_open')} {indexes} {record} bias {args_offset}",
        f"    fsBase isExternal native owned {large} d {base} bytes fd resources {byte_arguments}",
        "    (by decide) mochi_mmap_open_placement hText rfl mmap_span mmap_args_code mmap_call_code mmap_result_code",
        "    _ hExternalCode hNativeCode hExternalEntry hNativeEntry external world",
        "  simpa only [hEntry] using mmap_native_target bias",
        "theorem mmap_safe_loaded {World : Type}",
        *parameters,
        "    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :",
        "    ∀ count, safePrefix (worldWithCpu (constructorCpu fsBase isExternal native) external)",
        f"      {post} count ⟨⟨d,{base}⟩,world⟩ := by",
        f"  exact eventually_safe_prefixes (mmap_complete_loaded {application} external world)",
        "theorem mmap_witness_loaded",
        *parameters,
        "    : ∃ final : MachineState, ∃ af : Bool,",
        f"      final.pc={result_pc.replace('t.cpu', 'final')} ∧",
        "      LibcMmapReturn owned resources.live resources.errnoAddress bytes",
        f"        (nearCallData (mmapArgsData d af) ({base}+26)) final ∧",
        "      final.data.status.zf=(final.data.regs.rax.toBitVec == 0xffffffffffffffff#64) := by",
        f"  have hComplete := mmap_complete_loaded (World := Unit) {application} (fun _ _ => False) ()",
        "  obtain ⟨final,af,hPC,hReturn,hZF,_⟩ := eventually_world_witness",
        "    (constructorCpu fsBase isExternal native) (fun (_ : WorldState Unit) _ => False)",
        "    (by intro s post h; exact False.elim h) _ _ hComplete",
        "  exact ⟨final.cpu,af,hPC,hReturn,hZF⟩",
    ])
    reports.extend(["mmap_complete_loaded", "mmap_safe_loaded", "mmap_witness_loaded"])
    return lines, reports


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
        "import MochiMmap.ElfMmap",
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
