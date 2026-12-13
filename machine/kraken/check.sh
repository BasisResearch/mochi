#!/usr/bin/env bash
set -euo pipefail
invocation_dir=$PWD
cd "$(dirname "$0")"
if (( $# > 1 )); then
  echo 'usage: machine/kraken/check.sh [LINKED_ELF]' >&2
  exit 2
fi
repo=$(cd ../.. && pwd)
lake=${KRAKEN_LAKE:-lake}
cc=${CC:-cc}
if [[ -z ${MOCHI_LEAN_PREFIX:-} ]]; then
  mochi_lean=$(elan which --toolchain "$(cat "$repo/spec/lean-toolchain")" lean)
  MOCHI_LEAN_PREFIX=$($mochi_lean --print-prefix)
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
export PYTHONDONTWRITEBYTECODE=1
if (( LEAN_NUM_THREADS > 8 )); then
  echo 'LEAN_NUM_THREADS must be at most 8' >&2
  exit 2
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/mochi-kraken.XXXXXX")
trap 'rm -rf -- "$out"' EXIT


linked_elf=
if (( $# == 1 )); then
  linked_source=$1
  [[ $linked_source == /* ]] || linked_source="$invocation_dir/$linked_source"
  linked_elf="$out/linked.elf"
  python3 - "$linked_source" "$linked_elf" <<'PY'
import hashlib
import shutil
import sys
from pathlib import Path
source, target = map(Path, sys.argv[1:])
with source.open('rb') as src, target.open('wb') as dst:
    shutil.copyfileobj(src, dst)
print(f'Linked ELF snapshot SHA-256 {hashlib.sha256(target.read_bytes()).hexdigest()}')
PY
fi

python3 - "$repo" <<'PY'
import hashlib
import json
import sys
from pathlib import Path
root = Path(sys.argv[1]) / 'vendor/kraken'
manifest = json.loads((root / 'provenance.json').read_text())
for path, expected in manifest['files'].items():
    if hashlib.sha256((root / path).read_bytes()).hexdigest() != expected:
        raise SystemExit(f'vendored Kraken source differs: {path}')
print('Pinned Kraken source hashes agree')
PY

nice "$lake" build MochiMmap MochiMread Kraken.X64.Parser.Basic > "$out/build.log" 2>&1 || {
  cat "$out/build.log"
  exit 1
}
nice "$lake" env lean Axioms.lean > "$out/axioms.log" 2>&1
cat "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re
import sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.M)
reports += [(name, '') for name in re.findall(r"^'([^']+)' does not depend on any axioms$", text, re.M)]
expected = {
    'Mochi.Machine.Mmap.ErrorHeartbeatInputs.complete',
    'Mochi.Machine.Mmap.error_footprint_rep',
    'Mochi.Machine.Mmap.error_footprint_io_loaded',
    'Mochi.Machine.Mmap.DecodeErrorIOInputs.complete',
    'Mochi.Machine.Mmap.OpenErrorIOInputs.complete',
    'Mochi.Machine.Mmap.MmapErrorIOInputs.complete',
    'Mochi.Machine.Mmap.NoMemoryErrorIOInputs.complete',
    'Mochi.Machine.Mmap.decode_error_footprint_contract',
    'Mochi.Machine.Mmap.MappedIOObjectReturn.mono',
    'Mochi.Machine.Mmap.HeaderCopyInputs.continue',
    'Mochi.Machine.Mmap.HeaderVexInputs.complete',
    'Mochi.Machine.Mmap.HeaderLegacyInputs.complete',
    'Mochi.Machine.Mmap.HeaderPrepareVexInputs.complete',
    'Mochi.Machine.Mmap.HeaderPrepareLegacyInputs.complete',
    'Mochi.Machine.Mmap.mmap_result_outside',
    'Mochi.Machine.Mmap.mmap_result_complete',
    'Mochi.Machine.Mmap.mmap_result_world',
    'Mochi.Machine.Mmap.mmap_call_world',
    'Mochi.Machine.Mmap.mmap_call_classify_world',
    'Mochi.Machine.Mmap.mmap_args_complete',
    'Mochi.Machine.Mmap.mmap_args_world',
    'Mochi.Machine.Mmap.mmap_prepared_classify_world',
    'Mochi.Machine.Mmap.eventually_safe_prefixes',
    'Mochi.Machine.Mmap.safePrefix_bind',
    'Mochi.Machine.Mmap.MappedIOObjectReturn.memory_frame',
    'Mochi.Machine.Mmap.ExternalVexInputs.complete',
    'Mochi.Machine.Mmap.ExternalLegacyInputs.complete',
    'Mochi.Machine.Mmap.HeartbeatVexInputs.complete',
    'Mochi.Machine.Mmap.HeartbeatLegacyInputs.complete',
    'Mochi.Machine.Mmap.class_vex_io_loaded',
    'Mochi.Machine.Mmap.class_legacy_io_loaded',
    'Mochi.Machine.Mmap.ClassVexInputs.complete',
    'Mochi.Machine.Mmap.ClassLegacyInputs.complete',
    'Mochi.Machine.Mmap.CloseVexInputs.complete',
    'Mochi.Machine.Mmap.CloseLegacyInputs.complete',
    'Mochi.Machine.Mmap.InitInputs.complete',
    'Mochi.Machine.Mmap.init_bytes_length',
    'Mochi.Machine.Mmap.init_bytes_fields',
    'Mochi.Machine.Mmap.InitInputs.complete_bytes',
    'Mochi.Machine.Mmap.InitInputs.world_bytes',
    'Mochi.Machine.Mmap.Elf.init_from_elf',
    'Mochi.Machine.Mmap.init_once_world',
    'Mochi.Machine.Mmap.near_call_world',
    'Mochi.Machine.Mmap.init_once_call_world',
    'Mochi.Machine.Mmap.safePrefix_down',
    'Mochi.Machine.Mmap.safePrefix_finish',
    'Mochi.Machine.Mmap.eventually_safePrefix',
    'Mochi.Machine.Mmap.safePrefix_loop',
    'Mochi.Machine.Mmap.safePrefix_cpu',
    'Mochi.Machine.Mmap.eventually_guarded',
    'Mochi.Machine.Mmap.OpenRetryContext.skip_ne_next',
    'Mochi.Machine.Mmap.OpenRetryContext.boundary_step',
    'Mochi.Machine.Mmap.OpenRetryContext.safe_prefix',
    'Mochi.Machine.Mmap.OpenRetryContext.initial_safe',
    'Mochi.Machine.Mmap.Elf.locateBss_bounds',
    'Mochi.Machine.Mmap.Elf.bss_object_loads',
    'Mochi.Machine.Mmap.Elf.relocated_ranges_ne',
    'Mochi.Machine.Mmap.Elf.TextLoaded.store_bss',
    'Mochi.Machine.Mmap.Elf.bss_memory_high_word',
    'Mochi.Machine.Mmap.Elf.text_bss_loads',
    'Mochi.Machine.Mmap.externalSelected_iff',
    'Mochi.Machine.Mmap.IOFinishInputs.complete',
    'Mochi.Machine.Mmap.external_vex_alloc_io_loaded',
    'Mochi.Machine.Mmap.external_legacy_alloc_io_loaded',
    'Mochi.Machine.Mmap.Elf.size_refines_elf',
    'Mochi.Machine.Mmap.runsWith_safeFor',
    'Mochi.Machine.Mmap.returns_safeFor',
    'Mochi.Machine.Mmap.returns_witness',
    'Mochi.Machine.Mmap.Elf.numeralBytes_get',
    'Mochi.Machine.Mmap.Elf.numeral_leaf_eq',
    'Mochi.Machine.Mmap.Elf.numeralBytes_size',
    'Mochi.Machine.Mmap.Elf.read_some',
    'Mochi.Machine.Mmap.Elf.read_none',
    'Mochi.Machine.Mmap.Elf.slice_read',
    'Mochi.Machine.Mmap.Elf.slice_append',
    'Mochi.Machine.Mmap.Elf.packed_stored',
    'Mochi.Machine.Mmap.Elf.valid_stored',
    'Mochi.Machine.Mmap.Elf.readSlice_length',
    'Mochi.Machine.Mmap.Elf.readSlice_storage',
    'Mochi.Machine.Mmap.Elf.locateSymbol_bounds',
    'Mochi.Machine.Mmap.Elf.headerOK_size',
    'Mochi.Machine.Mmap.Elf.bytesAt_store',
    'Mochi.Machine.Mmap.Elf.textMemory_loaded',
    'Mochi.Machine.Mmap.Elf.symbol_loaded',
    'Mochi.Machine.Mmap.Elf.symbol_prefix_loaded',
    'Mochi.Machine.Mmap.Elf.symbol_loads',
    'Mochi.Machine.Mmap.Elf.u8_refines_elf',

    'Mochi.Machine.Mmap.external_map_resources_of_memory',
    'Mochi.Machine.Mmap.ExternalMapResources.call_separate',
    'Mochi.Machine.Mmap.external_vex_alloc_wrap_resources_loaded',
    'Mochi.Machine.Mmap.external_legacy_alloc_wrap_resources_loaded',
    'Mochi.Machine.Mmap.IOObjectReturn.mono',
    'Mochi.Machine.Mmap.ExternalMapResources.io_object_return',
    'Mochi.Machine.Mmap.ExternalMapResources.io_return',
    'Mochi.Machine.Mmap.external_io_finish_object_loaded',
    'Mochi.Machine.Mmap.external_io_finish_loaded',

    'Mochi.Machine.Mmap.DecodeErrorReturn.call_frame',
    'Mochi.Machine.Mmap.decode_error_call_published_loaded',
    'Mochi.Machine.Mmap.open_error_decode_loaded',
    'Mochi.Machine.Mmap.mmap_error_decode_loaded',
    'Mochi.Machine.Mmap.no_memory_error_decode_loaded',
    'Mochi.Machine.Mmap.LibcCloseReturn.saved_errno_frame',
    'Mochi.Machine.Mmap.error_locate_close_loaded',
    'Mochi.Machine.Mmap.OpenRetryContext.terminal_errno',
    'Mochi.Machine.Mmap.OpenRetryContext.terminal_complete',
    'Mochi.Machine.Mmap.IOObjectReturn.memory_frame',
    'Mochi.Machine.Mmap.heartbeat_error_finish_loaded',
    'Mochi.Machine.Mmap.heartbeat_io_finish_loaded',

    'Mochi.Machine.Mmap.open_loop_bytes_length',
    'Mochi.Machine.Mmap.open_loop_bytes_fields',
    'Mochi.Machine.Mmap.OpenLoopFrame.code',
    'Mochi.Machine.Mmap.open_loop_owned_fields',
    'Mochi.Machine.Mmap.OpenRetryContext.loaded',
    'Mochi.Machine.Mmap.OpenRetryContext.attempt',
    'Mochi.Machine.Mmap.OpenRetryContext.interrupted',
    'Mochi.Machine.Mmap.OpenRetryContext.finite_prefix',
    'Mochi.Machine.Mmap.OpenRetryContext.complete',
    'Mochi.Machine.Mmap.OpenRetryContext.interrupted_prefix',
    'Mochi.Machine.Mmap.OpenRetryContext.permanent_interruption',

    'Mochi.Machine.Mmap.saved_errno_fetch',
    'Mochi.Machine.Mmap.saved_errno_number',
    'Mochi.Machine.Mmap.saved_errno_loaded',
    'Mochi.Machine.Mmap.error_close_loaded',
    'Mochi.Machine.Mmap.free_call_loaded',
    'Mochi.Machine.Mmap.error_free_args_fetch',
    'Mochi.Machine.Mmap.error_free_args_loaded',
    'Mochi.Machine.Mmap.error_free_prepared_call_loaded',
    'Mochi.Machine.Mmap.error_free_return_frame',
    'Mochi.Machine.Mmap.error_path_fetch',
    'Mochi.Machine.Mmap.error_path_loaded',
    'Mochi.Machine.Mmap.no_memory_args_fetch_0',
    'Mochi.Machine.Mmap.no_memory_args_fetch_3',
    'Mochi.Machine.Mmap.no_memory_args_loaded',
    'Mochi.Machine.Mmap.no_memory_args_number',
    'Mochi.Machine.Mmap.open_error_jump_fetch',
    'Mochi.Machine.Mmap.open_error_jump_loaded',
    'Mochi.Machine.Mmap.error_near_jump_loaded',
    'Mochi.Machine.Mmap.open_error_route_loaded',
    'Mochi.Machine.Mmap.mmap_error_route_loaded',
    'Mochi.Machine.Mmap.no_memory_error_route_loaded',

    'Mochi.Machine.Mmap.io_object_return_of_words',
    'Mochi.Machine.Mmap.IOObjectReturn.mapMemory',
    'Mochi.Machine.Mmap.error_alloc_finish_loaded',
    'Mochi.Machine.Mmap.io_alloc_finish_loaded',
    'Mochi.Machine.Mmap.decode_error_call_loaded',
    'Mochi.Machine.Mmap.decode_error_args_fetch_0',
    'Mochi.Machine.Mmap.decode_error_args_fetch_3',
    'Mochi.Machine.Mmap.decode_error_args_number',
    'Mochi.Machine.Mmap.decode_error_args_loaded',
    'Mochi.Machine.Mmap.decode_error_prepared_call_loaded',
    'Mochi.Machine.Mmap.DecodeErrorReturn.prepared_frame',
    'Mochi.Machine.Mmap.decode_error_published_loaded',
    'Mochi.Machine.Mmap.external_object_mapMemory_tail',
    'Mochi.Machine.Mmap.external_vex_alloc_wrap_loaded',
    'Mochi.Machine.Mmap.external_legacy_alloc_wrap_loaded',

    'Mochi.Machine.Mmap.MapMemory.frame_tail',
    'Mochi.Machine.Mmap.error_alloc_guard_fetch_0',
    'Mochi.Machine.Mmap.error_alloc_guard_fetch_3',
    'Mochi.Machine.Mmap.error_alloc_guard_loaded',
    'Mochi.Machine.Mmap.error_object_move_fetch',
    'Mochi.Machine.Mmap.error_object_move_loaded',
    'Mochi.Machine.Mmap.error_alloc_guard_return',
    'Mochi.Machine.Mmap.error_alloc_ready_loaded',
    'Mochi.Machine.Mmap.io_alloc_ready_loaded',
    'Mochi.Machine.Mmap.external_alloc_ready_loaded',
    'Mochi.Machine.Mmap.io_error_finish_loaded',
    'Mochi.Machine.Mmap.loadInt_window_frame',
    'Mochi.Machine.Mmap.MapMemory.frame',
    'Mochi.Machine.Mmap.io_success_jump_fetch',
    'Mochi.Machine.Mmap.io_success_jump_loaded',
    'Mochi.Machine.Mmap.io_success_jump_epilogue',
    'Mochi.Machine.Mmap.io_success_finish_loaded',
    'Mochi.Machine.Mmap.constructor_store_fetch_nonsecond',
    'Mochi.Machine.Mmap.external_vex_store_reject',
    'Mochi.Machine.Mmap.external_legacy_store_reject',
    'Mochi.Machine.Mmap.external_vex_wrap_store_loaded',
    'Mochi.Machine.Mmap.external_legacy_wrap_store_loaded',
    'Mochi.Machine.Mmap.object_alloc_args_fetch',
    'Mochi.Machine.Mmap.object_alloc_args_loaded',
    'Mochi.Machine.Mmap.external_alloc_guard_fetch_0',
    'Mochi.Machine.Mmap.external_alloc_guard_fetch_3',
    'Mochi.Machine.Mmap.external_alloc_guard_fetch_6',
    'Mochi.Machine.Mmap.external_alloc_guard_loaded',
    'Mochi.Machine.Mmap.io_alloc_guard_fetch_0',
    'Mochi.Machine.Mmap.io_alloc_guard_fetch_3',
    'Mochi.Machine.Mmap.io_alloc_guard_loaded',
    'Mochi.Machine.Mmap.object_alloc_call_loaded',
    'Mochi.Machine.Mmap.AllocAbiReturn.nearCall_memory',
    'Mochi.Machine.Mmap.AllocAbiReturn.nonnull_bits',
    'Mochi.Machine.Mmap.external_alloc_guard_return',
    'Mochi.Machine.Mmap.io_alloc_guard_return',
    'Mochi.Machine.Mmap.heartbeat_call_loaded',
    'Mochi.Machine.Mmap.stepConstructorStoreUsing_base',
    'Mochi.Machine.Mmap.stepConstructorStoreUsing_store',
    'Mochi.Machine.Mmap.constructor_class_spill_decodes',
    'Mochi.Machine.Mmap.constructor_class_spill_fetch',
    'Mochi.Machine.Mmap.constructor_class_spill_effect',
    'Mochi.Machine.Mmap.constructor_store_aux_reject',
    'Mochi.Machine.Mmap.constructor_store_fetch_nonprefix',
    'Mochi.Machine.Mmap.stepConstructorStoreUsing_nonprefix',
    'Mochi.Machine.Mmap.constructor_store_fetch_nonopcode',
    'Mochi.Machine.Mmap.constructor_class_spill_loaded',
    'Mochi.Machine.Mmap.class_vector_load_decodes',
    'Mochi.Machine.Mmap.class_vector_load_fetch',
    'Mochi.Machine.Mmap.class_vector_load_effect',
    'Mochi.Machine.Mmap.class_vector_load_loaded',
    'Mochi.Machine.Mmap.class_vector_prefix_loaded',
    'Mochi.Machine.Mmap.class_scalar_load_decodes',
    'Mochi.Machine.Mmap.class_scalar_load_fetch',
    'Mochi.Machine.Mmap.class_scalar_load_loaded',
    'Mochi.Machine.Mmap.pair_low_bytes',
    'Mochi.Machine.Mmap.pair_high_bytes',
    'Mochi.Machine.Mmap.pair_store_low',
    'Mochi.Machine.Mmap.pair_store_high',
    'Mochi.Machine.Mmap.external_object_header_bytes',
    'Mochi.Machine.Mmap.external_object_fields',
    'Mochi.Machine.Mmap.external_object_memory_frame',
    'Mochi.Machine.Mmap.external_object_mapMemory',
    'Mochi.Machine.Mmap.external_value_fetch',
    'Mochi.Machine.Mmap.external_store_fetch',
    'Mochi.Machine.Mmap.external_vex_store_fetch',
    'Mochi.Machine.Mmap.external_vex_store_effect',
    'Mochi.Machine.Mmap.constructor_scalar_48',
    'Mochi.Machine.Mmap.constructor_existing_vex',
    'Mochi.Machine.Mmap.external_vex_wrap_loaded',
    'Mochi.Machine.Mmap.external_legacy_value_fetch',
    'Mochi.Machine.Mmap.external_legacy_store_fetch',
    'Mochi.Machine.Mmap.external_map_move_fetch',
    'Mochi.Machine.Mmap.external_unpack_fetch',
    'Mochi.Machine.Mmap.external_legacy_vector_store_fetch',
    'Mochi.Machine.Mmap.external_map_move_effect',
    'Mochi.Machine.Mmap.external_unpack_effect',
    'Mochi.Machine.Mmap.external_legacy_store_effect',
    'Mochi.Machine.Mmap.constructor_existing_legacy',
    'Mochi.Machine.Mmap.legacy_xmm1_set',
    'Mochi.Machine.Mmap.widen_take_word',
    'Mochi.Machine.Mmap.external_legacy_wrap_loaded',
    'Mochi.Machine.Mmap.stepConstructorVectorUsing_base',
    'Mochi.Machine.Mmap.stepConstructorVectorUsing_constructor',
    'Mochi.Machine.Mmap.constructor_insert_decodes',
    'Mochi.Machine.Mmap.constructor_load_decodes',
    'Mochi.Machine.Mmap.constructor_insert_effect',
    'Mochi.Machine.Mmap.constructor_load_effect',
    'Mochi.Machine.Mmap.constructor_insert_fetch',
    'Mochi.Machine.Mmap.constructor_load_fetch',
    'Mochi.Machine.Mmap.constructor_vector_aux_reject',
    'Mochi.Machine.Mmap.constructor_vector_fetch_nonprefix',
    'Mochi.Machine.Mmap.stepConstructorVectorUsing_nonprefix',
    'Mochi.Machine.Mmap.constructor_insert_fields',
    'Mochi.Machine.Mmap.constructor_load_fields',
    'Mochi.Machine.Mmap.constructor_insert_loaded',
    'Mochi.Machine.Mmap.constructor_load_loaded',
    'Mochi.Machine.Mmap.constructor_vector_fetch_noninsert',
    'Mochi.Machine.Mmap.constructor_vector_fetch_nonload',
    'Mochi.Machine.Mmap.io_result_header_bytes',
    'Mochi.Machine.Mmap.io_result_words_fetch_0',
    'Mochi.Machine.Mmap.io_result_words_fetch_10',
    'Mochi.Machine.Mmap.io_result_words_fetch_14',
    'Mochi.Machine.Mmap.io_result_words_fields',
    'Mochi.Machine.Mmap.io_result_words_loaded',
    'Mochi.Machine.Mmap.close_call_loaded',
    'Mochi.Machine.Mmap.close_args_fetch',
    'Mochi.Machine.Mmap.close_args_fd',
    'Mochi.Machine.Mmap.close_args_loaded',
    'Mochi.Machine.Mmap.close_prepared_call_loaded',
    'Mochi.Machine.Mmap.close_args_frame',
    'Mochi.Machine.Mmap.LibcCloseReturn.prepared_frame',
    'Mochi.Machine.Mmap.native_prefix_header_disjoint',
    'Mochi.Machine.Mmap.native_pointer_store_load',
    'Mochi.Machine.Mmap.header_published_storage',
    'Mochi.Machine.Mmap.HeaderCopyCode.frame',
    'Mochi.Machine.Mmap.header_publish_copy_loaded',
    'Mochi.Machine.Mmap.header_snapshot_mapMemory',
    'Mochi.Machine.Mmap.header_copy_targets',
    'Mochi.Machine.Mmap.HeaderCopyResult.of_status',
    'Mochi.Machine.Mmap.header_copy_all_loaded',
    'Mochi.Machine.Mmap.header_window_length',
    'Mochi.Machine.Mmap.header_window_get',
    'Mochi.Machine.Mmap.header_window_load',
    'Mochi.Machine.Mmap.header_suffix_address',
    'Mochi.Machine.Mmap.header_source_suffix_address',
    'Mochi.Machine.Mmap.header_count_four_iff',
    'Mochi.Machine.Mmap.header_dispatch_length',
    'Mochi.Machine.Mmap.header_dispatch_fragments',
    'Mochi.Machine.Mmap.header_dispatch_all_loaded',
    'Mochi.Machine.Mmap.header_qwords_copy_loaded',
    'Mochi.Machine.Mmap.header_dwords_copy_loaded',
    'Mochi.Machine.Mmap.header_tiny_copy_loaded',
    'Mochi.Machine.Mmap.map_header_small_fetch_0',
    'Mochi.Machine.Mmap.map_header_small_fetch_2',
    'Mochi.Machine.Mmap.map_header_small_fetch_5',
    'Mochi.Machine.Mmap.map_header_small_fetch_9',
    'Mochi.Machine.Mmap.map_header_small_fetch_14',
    'Mochi.Machine.Mmap.map_header_small_fetch_19',
    'Mochi.Machine.Mmap.map_header_small_loaded',
    'Mochi.Machine.Mmap.map_header_dword_memory_bytes',
    'Mochi.Machine.Mmap.map_header_dword_memory_frame',
    'Mochi.Machine.Mmap.Encoding.decodeH_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.scanH_eq_of_some',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_0',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_3',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_7',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_11',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_17',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_20',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_26',
    'Mochi.Machine.Mmap.map_header_tiny_fetch_32',
    'Mochi.Machine.Mmap.map_header_tiny_loaded',
    'Mochi.Machine.Mmap.map_header_dispatch_fetch_0',
    'Mochi.Machine.Mmap.map_header_dispatch_fetch_4',
    'Mochi.Machine.Mmap.map_header_dispatch_loaded',
    'Mochi.Machine.Mmap.map_header_four_fetch_0',
    'Mochi.Machine.Mmap.map_header_four_fetch_4',
    'Mochi.Machine.Mmap.map_header_four_loaded',
    'Mochi.Machine.Mmap.map_header_nonzero_fetch_0',
    'Mochi.Machine.Mmap.map_header_nonzero_fetch_3',
    'Mochi.Machine.Mmap.map_header_nonzero_loaded',
    'Mochi.Machine.Mmap.map_header_tiny_memory_bytes',
    'Mochi.Machine.Mmap.map_header_tiny_memory_frame',
    'Mochi.Machine.Mmap.map_header_bulk_loaded',
    'Mochi.Machine.Mmap.load_byte_of_load_bytes',
    'Mochi.Machine.Mmap.map_header_qword_memory_bytes',
    'Mochi.Machine.Mmap.map_header_qword_memory_frame',
    'Mochi.Machine.Mmap.map_header_bulk_length',
    'Mochi.Machine.Mmap.map_header_bulk_fragments',
    'Mochi.Machine.Mmap.map_header_bulk_eight_target',
    'Mochi.Machine.Mmap.map_header_bulk_done_target',

    'Mochi.Machine.Mmap.map_header_count_fetch_0',
    'Mochi.Machine.Mmap.map_header_count_fetch_3',
    'Mochi.Machine.Mmap.map_header_count_loaded',
    'Mochi.Machine.Mmap.header_count_low32',
    'Mochi.Machine.Mmap.header_count_sub_one',
    'Mochi.Machine.Mmap.header_count_aligned',
    'Mochi.Machine.Mmap.map_header_align_fetch_0',
    'Mochi.Machine.Mmap.map_header_align_fetch_4',
    'Mochi.Machine.Mmap.map_header_align_loaded',
    'Mochi.Machine.Mmap.map_header_advance_fetch_0',
    'Mochi.Machine.Mmap.map_header_advance_fetch_2',
    'Mochi.Machine.Mmap.map_header_advance_loaded',
    'Mochi.Machine.Mmap.map_header_eight_fetch_0',
    'Mochi.Machine.Mmap.map_header_eight_fetch_4',
    'Mochi.Machine.Mmap.map_header_eight_loaded',
    'Mochi.Machine.Mmap.map_header_finish_fetch_0',
    'Mochi.Machine.Mmap.map_header_finish_fetch_3',
    'Mochi.Machine.Mmap.map_header_finish_loaded',
    'Mochi.Machine.Mmap.rel32_jump_fetchG',
    'Mochi.Machine.Mmap.map_header_done_fetch',
    'Mochi.Machine.Mmap.map_header_done_loaded',
    'Mochi.Machine.Mmap.open_initial_fetch_0',
    'Mochi.Machine.Mmap.open_initial_fetch_4',
    'Mochi.Machine.Mmap.open_initial_tag_target',
    'Mochi.Machine.Mmap.open_initial_loaded',
    'Mochi.Machine.Mmap.store_int_readable_byte',
    'Mochi.Machine.Mmap.load_bytes_of_readable',
    'Mochi.Machine.Mmap.store_int_readable_word',

    'Mochi.Machine.Mmap.map_header_prepare_fetch_0',
    'Mochi.Machine.Mmap.map_header_prepare_fetch_5',
    'Mochi.Machine.Mmap.map_header_prepare_fetch_9',
    'Mochi.Machine.Mmap.map_header_prepare_fetch_12',
    'Mochi.Machine.Mmap.map_header_prepare_loaded',
    'Mochi.Machine.Mmap.loaded_word_bytes',
    'Mochi.Machine.Mmap.store_loaded_word_bytes',
    'Mochi.Machine.Mmap.get_of_load_byte',
    'Mochi.Machine.Mmap.load_bytes_of_byte_reads',
    'Mochi.Machine.Mmap.load_int_of_byte_reads',
    'Mochi.Machine.Mmap.get_of_load_bytes',
    'Mochi.Machine.Mmap.map_header_last_word_fetch_0',
    'Mochi.Machine.Mmap.map_header_last_word_fetch_5',
    'Mochi.Machine.Mmap.map_header_last_word_loaded',
    'Mochi.Machine.Mmap.map_header_first_word_fetch_0',
    'Mochi.Machine.Mmap.map_header_first_word_fetch_4',
    'Mochi.Machine.Mmap.map_header_first_word_loaded',

    'Mochi.Machine.Mmap.mmap_args_fetch_0',
    'Mochi.Machine.Mmap.mmap_args_fetch_3',
    'Mochi.Machine.Mmap.mmap_args_fetch_5',
    'Mochi.Machine.Mmap.mmap_args_fetch_8',
    'Mochi.Machine.Mmap.mmap_args_fetch_13',
    'Mochi.Machine.Mmap.mmap_args_fetch_18',
    'Mochi.Machine.Mmap.mmap_args_loaded',
    'Mochi.Machine.Mmap.mmap_result_fetch_0',
    'Mochi.Machine.Mmap.mmap_result_fetch_4',
    'Mochi.Machine.Mmap.mmap_result_loaded',
    'Mochi.Machine.Mmap.mmap_call_loaded',
    'Mochi.Machine.Mmap.mmap_path_loaded',
    'Mochi.Machine.Mmap.mmap_prepared_path_loaded',

    'Mochi.Machine.Mmap.fstat_path_loaded',
    'Mochi.Machine.Mmap.malloc_args_fetch',
    'Mochi.Machine.Mmap.malloc_args_loaded',
    'Mochi.Machine.Mmap.malloc_result_fetch_0',
    'Mochi.Machine.Mmap.malloc_result_fetch_3',
    'Mochi.Machine.Mmap.malloc_result_fetch_6',
    'Mochi.Machine.Mmap.malloc_result_loaded',
    'Mochi.Machine.Mmap.malloc_call_loaded',
    'Mochi.Machine.Mmap.map_alloc_init_fetch_0',
    'Mochi.Machine.Mmap.map_alloc_init_fetch_5',
    'Mochi.Machine.Mmap.map_alloc_init_fetch_12',
    'Mochi.Machine.Mmap.map_alloc_init_fetch_16',
    'Mochi.Machine.Mmap.map_alloc_init_fetch_19',
    'Mochi.Machine.Mmap.map_heap_words_disjoint',
    'Mochi.Machine.Mmap.map_allocated_words',
    'Mochi.Machine.Mmap.map_alloc_init_loaded',

    'Mochi.Machine.Mmap.stat_result_fetch_0',
    'Mochi.Machine.Mmap.stat_result_fetch_2',
    'Mochi.Machine.Mmap.stat_result_loaded',
    'Mochi.Machine.Mmap.fstat_call_loaded',

    'Mochi.Machine.Mmap.open_interrupted_attempt_world',
    'Mochi.Machine.Mmap.open_retry_query_point',
    'Mochi.Machine.Mmap.open_retry_point_ne',
    'Mochi.Machine.Mmap.open_retry_tag_target',

    'Mochi.Machine.Mmap.stat_prepare_fetch_0',
    'Mochi.Machine.Mmap.stat_prepare_fetch_fd',
    'Mochi.Machine.Mmap.stat_prepare_loaded',

    'Mochi.Machine.Mmap.open_attempt_frame_world',
    'Mochi.Machine.Mmap.OpenLoopFrame.refl',
    'Mochi.Machine.Mmap.OpenLoopFrame.trans',
    'Mochi.Machine.Mmap.OpenLoopFrame.mono',
    'Mochi.Machine.Mmap.ByteReturn.nearLoopFrame',
    'Mochi.Machine.Mmap.open_args_frame',
    'Mochi.Machine.Mmap.open_result_frame',
    'Mochi.Machine.Mmap.open_attempt_result_frame',

    'Mochi.Machine.Mmap.open_errno_retry_loaded',
    'Mochi.Machine.Mmap.open_result_after_arguments_target',
    'Mochi.Machine.Mmap.open_attempt_arguments_world',

    'Mochi.Machine.Mmap.effects_all_conj',
    'Mochi.Machine.Mmap.effects_all_witness',
    'Mochi.Machine.Mmap.runsWith_witness',
    'Mochi.Machine.Mmap.open_result_data_eq',
    'Mochi.Machine.Mmap.open_attempt_result_world',

    'Mochi.Machine.Mmap.libc_open_call_world_with',
    'Mochi.Machine.Mmap.errno_location_call_loaded',
    'Mochi.Machine.Mmap.open_errno_path_loaded',

    'Mochi.Machine.Mmap.open_tag_fetch_0',
    'Mochi.Machine.Mmap.open_tag_fetch_4',
    'Mochi.Machine.Mmap.open_tag_loaded',
    'Mochi.Machine.Mmap.open_args_fetch_0',
    'Mochi.Machine.Mmap.open_args_fetch_5',
    'Mochi.Machine.Mmap.open_args_fetch_xor',
    'Mochi.Machine.Mmap.open_args_loaded',
    'Mochi.Machine.Mmap.libc_open_call_world',

    'Mochi.Machine.Mmap.open_errno_fetch_0',
    'Mochi.Machine.Mmap.open_errno_fetch_2',
    'Mochi.Machine.Mmap.open_errno_fetch_5',
    'Mochi.Machine.Mmap.open_errno_loaded',

    'Mochi.Machine.Mmap.cpuWorldTransition_cpu',
    'Mochi.Machine.Mmap.runsWith_world',
    'Mochi.Machine.Mmap.optionalCpuEngine_some',
    'Mochi.Machine.Mmap.worldWithCpu_step',
    'Mochi.Machine.Mmap.runsWith_optional_world',
    'Mochi.Machine.Mmap.code_offset_ne',
    'Mochi.Machine.Mmap.open_prologue_continuation',
    'Mochi.Machine.Mmap.open_prologue_boundary',
    'Mochi.Machine.Mmap.open_prologue_world',
    'Mochi.Machine.Mmap.LinuxOpenReply.result_sign',
    'Mochi.Machine.Mmap.LinuxOpenReply.retry_iff',
    'Mochi.Machine.Mmap.LinuxOpenStream.skip_zero',
    'Mochi.Machine.Mmap.LinuxOpenStream.skip_succ',
    'Mochi.Machine.Mmap.LinuxOpenStream.advance_skip',
    'Mochi.Machine.Mmap.LinuxOpenStream.prefix_zero',
    'Mochi.Machine.Mmap.LinuxOpenStream.prefix_succ',
    'Mochi.Machine.Mmap.LinuxOpenStream.prefix_unique',
    'Mochi.Machine.Mmap.LinuxOpenStream.prefix_or_terminal',
    'Mochi.Machine.Mmap.LinuxOpenStream.interrupted_not_responsive',
    'Mochi.Machine.Mmap.libc_open_external_return',
    'Mochi.Machine.Mmap.LibcOpenReturn.sign',
    'Mochi.Machine.Mmap.linux_open_retry_eventually',
    'Mochi.Machine.Mmap.open_result_fetch_0',
    'Mochi.Machine.Mmap.open_result_fetch_2',
    'Mochi.Machine.Mmap.open_result_fetch_4',
    'Mochi.Machine.Mmap.open_result_loaded',
    'Mochi.Machine.Mmap.twoByte_nz_none',
    'Mochi.Machine.Mmap.raw_nz_partial',
    'Mochi.Machine.Mmap.decodeG_nz_3',
    'Mochi.Machine.Mmap.decodeG_nz_4',
    'Mochi.Machine.Mmap.decodeG_nz_5',
    'Mochi.Machine.Mmap.decodeG_nz_6',
    'Mochi.Machine.Mmap.rel32_nz_fetchG',

    'Mochi.Machine.Mmap.open_prologue_save_bytes',
    'Mochi.Machine.Mmap.open_prologue_prepare_bytes',
    'Mochi.Machine.Mmap.open_saved_canary_address',
    'Mochi.Machine.Mmap.open_prologue_loaded',

    'Mochi.Machine.Mmap.open_prepare_fetch_0',
    'Mochi.Machine.Mmap.open_prepare_fetch_9',
    'Mochi.Machine.Mmap.open_prepare_fetch_17',
    'Mochi.Machine.Mmap.open_prepare_fetch_20',
    'Mochi.Machine.Mmap.mov64_rbp_all_ram',
    'Mochi.Machine.Mmap.open_prepare_loaded',

    'Mochi.Machine.Mmap.open_saved_memory',
    'Mochi.Machine.Mmap.open_saved_stack',
    'Mochi.Machine.Mmap.OpenReturnStack.saved',
    'Mochi.Machine.Mmap.OpenReturnStack.frame',

    'Mochi.Machine.Mmap.open_save_fetch_0',
    'Mochi.Machine.Mmap.open_save_fetch_4',
    'Mochi.Machine.Mmap.open_save_fetch_6',
    'Mochi.Machine.Mmap.open_save_fetch_13',
    'Mochi.Machine.Mmap.open_save_fetch_15',
    'Mochi.Machine.Mmap.open_save_fetch_16',
    'Mochi.Machine.Mmap.open_save_fetch_17',
    'Mochi.Machine.Mmap.open_save_loaded',

    'Mochi.Machine.Mmap.canary_raw_non_fs',
    'Mochi.Machine.Mmap.decodeG_non_fs',
    'Mochi.Machine.Mmap.exactG_non_fs',
    'Mochi.Machine.Mmap.fetchAuxG_non_fs',
    'Mochi.Machine.Mmap.fetchG_non_fs',

    'Mochi.Machine.Mmap.open_epilogue_small_decodes',
    'Mochi.Machine.Mmap.open_epilogue_large_decodes',

    'Mochi.Machine.Mmap.open_epilogue_check_bytes',
    'Mochi.Machine.Mmap.open_epilogue_return_bytes',
    'Mochi.Machine.Mmap.open_epilogue_fetch_0',
    'Mochi.Machine.Mmap.open_epilogue_loaded',

    'Mochi.Machine.Mmap.canary_check_fetch_0',
    'Mochi.Machine.Mmap.canary_check_fetch_9',
    'Mochi.Machine.Mmap.canary_check_loaded',
    'Mochi.Machine.Mmap.open_return_fetch_0',
    'Mochi.Machine.Mmap.open_return_fetch_7',
    'Mochi.Machine.Mmap.open_return_fetch_8',
    'Mochi.Machine.Mmap.open_return_fetch_9',
    'Mochi.Machine.Mmap.open_return_fetch_11',
    'Mochi.Machine.Mmap.open_return_fetch_13',
    'Mochi.Machine.Mmap.open_return_loaded',

    'Mochi.Machine.Mmap.canary_load_loaded',
    'Mochi.Machine.Mmap.canary_equal_loaded',

    'Mochi.Machine.Mmap.canary_address',
    'Mochi.Machine.Mmap.Encoding.decodeG_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.canary_load_decodes',
    'Mochi.Machine.Mmap.Encoding.canary_sub_decodes',
    'Mochi.Machine.Mmap.canary_load_fetch',
    'Mochi.Machine.Mmap.canary_sub_fetch',
    'Mochi.Machine.Mmap.canary_load_all',
    'Mochi.Machine.Mmap.canary_sub_equal_all',

    'Mochi.Machine.Mmap.ByteArrayMeta.natSize',
    'Mochi.Machine.Mmap.ByteReturn.callFrame',
    'Mochi.Machine.Mmap.ByteReturn.frame',
    'Mochi.Machine.Mmap.ByteReturn.ofWord',
    'Mochi.Machine.Mmap.Encoding.decodeC_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.decodeD_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.decodeE_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.decodeF_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.legacy_movq_decodes',
    'Mochi.Machine.Mmap.Encoding.legacy_store_decodes',
    'Mochi.Machine.Mmap.Encoding.legacy_unpack_decodes',
    'Mochi.Machine.Mmap.Encoding.scanC_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.scanD_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.scanE_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.scanF_eq_of_some',
    'Mochi.Machine.Mmap.Encoding.vector_movq_decodes',
    'Mochi.Machine.Mmap.Encoding.vector_store_decodes',
    'Mochi.Machine.Mmap.Encoding.vector_unpack_decodes',
    'Mochi.Machine.Mmap.EqCallMemory.frame',
    'Mochi.Machine.Mmap.EqClampResult.lengthNat',
    'Mochi.Machine.Mmap.EqClampResult.returnFrame',
    'Mochi.Machine.Mmap.EqExecutor.base',
    'Mochi.Machine.Mmap.EqExecutor.runtime',
    'Mochi.Machine.Mmap.EqLoopFrame.trans',
    'Mochi.Machine.Mmap.MemcmpReturn.finish',
    'Mochi.Machine.Mmap.NatABI.scalar_eq',
    'Mochi.Machine.Mmap.NatReturn.frame',
    'Mochi.Machine.Mmap.NatReturn.ofScalar',
    'Mochi.Machine.Mmap.SliceReturnStack.frame',
    'Mochi.Machine.Mmap.SliceReturnStack.saved',
    'Mochi.Machine.Mmap.U64Executor.runtime',
    'Mochi.Machine.Mmap.WordFrame.addStack',
    'Mochi.Machine.Mmap.boolWord_byte',
    'Mochi.Machine.Mmap.boxed_size',
    'Mochi.Machine.Mmap.bytesAt_frame',
    'Mochi.Machine.Mmap.clampWords_toNat',
    'Mochi.Machine.Mmap.clamp_slice_eq',
    'Mochi.Machine.Mmap.duplicate_high_bytes',
    'Mochi.Machine.Mmap.duplicate_low_bytes',
    'Mochi.Machine.Mmap.duplicate_store_capacity',
    'Mochi.Machine.Mmap.duplicate_store_size',
    'Mochi.Machine.Mmap.eqAt_bytes_iff',
    'Mochi.Machine.Mmap.eqAt_empty_true',
    'Mochi.Machine.Mmap.eqAt_size_false',
    'Mochi.Machine.Mmap.eqCallData.memory',
    'Mochi.Machine.Mmap.eqCallData.returnPC',
    'Mochi.Machine.Mmap.eqCallData.returnStack',
    'Mochi.Machine.Mmap.eq_begin_loop',
    'Mochi.Machine.Mmap.eq_call_continue',
    'Mochi.Machine.Mmap.eq_clamp_continue',
    'Mochi.Machine.Mmap.eq_clamp_continue_exec',
    'Mochi.Machine.Mmap.eq_clamp_refines',
    'Mochi.Machine.Mmap.eq_clamp_returns',
    'Mochi.Machine.Mmap.eq_empty_refines',
    'Mochi.Machine.Mmap.eq_empty_refines_exec',
    'Mochi.Machine.Mmap.eq_empty_tail',
    'Mochi.Machine.Mmap.eq_empty_tail_exec',
    'Mochi.Machine.Mmap.eq_false_decodes',
    'Mochi.Machine.Mmap.eq_false_fetch_376',
    'Mochi.Machine.Mmap.eq_false_fetch_378',
    'Mochi.Machine.Mmap.eq_false_returns',
    'Mochi.Machine.Mmap.eq_false_returns_exec',
    'Mochi.Machine.Mmap.eq_header_all_refines',
    'Mochi.Machine.Mmap.eq_header_bound',
    'Mochi.Machine.Mmap.eq_header_iteration',
    'Mochi.Machine.Mmap.eq_header_loop',
    'Mochi.Machine.Mmap.eq_header_refines',
    'Mochi.Machine.Mmap.eq_memcmp_call',
    'Mochi.Machine.Mmap.eq_memcmp_suffix',
    'Mochi.Machine.Mmap.eq_mismatch_refines',
    'Mochi.Machine.Mmap.eq_mismatch_refines_exec',
    'Mochi.Machine.Mmap.eq_mismatch_tail',
    'Mochi.Machine.Mmap.eq_mismatch_tail_exec',
    'Mochi.Machine.Mmap.eq_nonempty_refines_runtime',
    'Mochi.Machine.Mmap.eq_payload_complete',
    'Mochi.Machine.Mmap.eq_payload_entry',
    'Mochi.Machine.Mmap.eq_payload_prepare',
    'Mochi.Machine.Mmap.eq_payload_refines',
    'Mochi.Machine.Mmap.eq_prefix_decodes',
    'Mochi.Machine.Mmap.eq_refines_runtime',
    'Mochi.Machine.Mmap.eq_suffix_decodes',
    'Mochi.Machine.Mmap.eq_suffix_fetch_216',
    'Mochi.Machine.Mmap.eq_suffix_fetch_218',
    'Mochi.Machine.Mmap.eq_suffix_fetch_221',
    'Mochi.Machine.Mmap.eq_suffix_fetch_225',
    'Mochi.Machine.Mmap.eq_suffix_returns',
    'Mochi.Machine.Mmap.eq_suffix_returns_exec',
    'Mochi.Machine.Mmap.eq_true_returns_exec',
    'Mochi.Machine.Mmap.extract_eq_bytes',
    'Mochi.Machine.Mmap.fetchAuxWith_base',
    'Mochi.Machine.Mmap.fetchWith_base',
    'Mochi.Machine.Mmap.forall_range_split',
    'Mochi.Machine.Mmap.forall_range_suffix',
    'Mochi.Machine.Mmap.foreach_correct',
    'Mochi.Machine.Mmap.foreach_correct_at',
    'Mochi.Machine.Mmap.foreach_loads',
    'Mochi.Machine.Mmap.header_count_decodes',
    'Mochi.Machine.Mmap.header_count_effect',
    'Mochi.Machine.Mmap.header_count_fetch',
    'Mochi.Machine.Mmap.header_count_scalar',
    'Mochi.Machine.Mmap.header_pointer_decodes',
    'Mochi.Machine.Mmap.header_pointer_effect',
    'Mochi.Machine.Mmap.header_pointer_fetch',
    'Mochi.Machine.Mmap.header_pointer_scalar',
    'Mochi.Machine.Mmap.header_store_protected',
    'Mochi.Machine.Mmap.header_tag_store_decodes',
    'Mochi.Machine.Mmap.header_tag_store_effect',
    'Mochi.Machine.Mmap.header_tag_store_fetch',
    'Mochi.Machine.Mmap.header_tag_store_scalar',
    'Mochi.Machine.Mmap.header_tag_value_decodes',
    'Mochi.Machine.Mmap.header_tag_value_effect',
    'Mochi.Machine.Mmap.header_tag_value_fetch',
    'Mochi.Machine.Mmap.header_tag_value_scalar',
    'Mochi.Machine.Mmap.initialized_header_layout',
    'Mochi.Machine.Mmap.initialized_header_meta',
    'Mochi.Machine.Mmap.legacy_aux_reject',
    'Mochi.Machine.Mmap.legacy_fetch_mov16',
    'Mochi.Machine.Mmap.legacy_fetch_nonprefix',
    'Mochi.Machine.Mmap.legacy_fetch_nonstore',
    'Mochi.Machine.Mmap.legacy_header_dup',
    'Mochi.Machine.Mmap.legacy_moved_low',
    'Mochi.Machine.Mmap.legacy_movq_effect',
    'Mochi.Machine.Mmap.legacy_movq_fetch',
    'Mochi.Machine.Mmap.legacy_store_effect',
    'Mochi.Machine.Mmap.legacy_store_eq',
    'Mochi.Machine.Mmap.legacy_store_fetch',
    'Mochi.Machine.Mmap.legacy_unpack_effect',
    'Mochi.Machine.Mmap.legacy_unpack_fetch',
    'Mochi.Machine.Mmap.legacy_xmm0_set',
    'Mochi.Machine.Mmap.loadInt_frame',
    'Mochi.Machine.Mmap.load_byte_frame',
    'Mochi.Machine.Mmap.load_store_offsets_disjoint',
    'Mochi.Machine.Mmap.lowByte_replace',
    'Mochi.Machine.Mmap.low_tag8_32',
    'Mochi.Machine.Mmap.minWord_comm',
    'Mochi.Machine.Mmap.model_entry_decodes',
    'Mochi.Machine.Mmap.model_entry_handoff',
    'Mochi.Machine.Mmap.model_fetch_0',
    'Mochi.Machine.Mmap.model_fetch_10',
    'Mochi.Machine.Mmap.model_fetch_14',
    'Mochi.Machine.Mmap.model_fetch_16',
    'Mochi.Machine.Mmap.model_fetch_4',
    'Mochi.Machine.Mmap.model_fetch_8',
    'Mochi.Machine.Mmap.mov16_not_legacy',
    'Mochi.Machine.Mmap.nearCallData_eq',
    'Mochi.Machine.Mmap.nearCallData_memory',
    'Mochi.Machine.Mmap.nearCallData_returnPC',
    'Mochi.Machine.Mmap.near_call_concrete',
    'Mochi.Machine.Mmap.near_call_continue',
    'Mochi.Machine.Mmap.offsetWord_bits8',
    'Mochi.Machine.Mmap.offsetWord_min_eq',
    'Mochi.Machine.Mmap.offset_address_ne',
    'Mochi.Machine.Mmap.pop_continue',
    'Mochi.Machine.Mmap.pop_effect',
    'Mochi.Machine.Mmap.push_continue',
    'Mochi.Machine.Mmap.push_effect',
    'Mochi.Machine.Mmap.push_pop_registers',
    'Mochi.Machine.Mmap.pushedData_lower_slot',
    'Mochi.Machine.Mmap.pushedData_protected',
    'Mochi.Machine.Mmap.pushedData_saved',
    'Mochi.Machine.Mmap.rdU64_bound',
    'Mochi.Machine.Mmap.rel32_call_fetch',
    'Mochi.Machine.Mmap.rel32_call_fetchF',
    'Mochi.Machine.Mmap.rel32_fetch',
    'Mochi.Machine.Mmap.rel32_jump_fetchE',
    'Mochi.Machine.Mmap.returnsWith_base',
    'Mochi.Machine.Mmap.returnsWith_fuel_mono',
    'Mochi.Machine.Mmap.returnsWith_post_mono',
    'Mochi.Machine.Mmap.runsWith_base',
    'Mochi.Machine.Mmap.runsWith_fuel_mono',
    'Mochi.Machine.Mmap.runsWith_post_mono',
    'Mochi.Machine.Mmap.shift8_or_byte',
    'Mochi.Machine.Mmap.shift8_or_byte_ofNat',
    'Mochi.Machine.Mmap.size_refines',
    'Mochi.Machine.Mmap.slice_body_fetch_0',
    'Mochi.Machine.Mmap.slice_body_fetch_13',
    'Mochi.Machine.Mmap.slice_body_fetch_17',
    'Mochi.Machine.Mmap.slice_body_fetch_2',
    'Mochi.Machine.Mmap.slice_body_fetch_20',
    'Mochi.Machine.Mmap.slice_body_fetch_24',
    'Mochi.Machine.Mmap.slice_body_fetch_27',
    'Mochi.Machine.Mmap.slice_body_fetch_30',
    'Mochi.Machine.Mmap.slice_body_fetch_34',
    'Mochi.Machine.Mmap.slice_body_fetch_37',
    'Mochi.Machine.Mmap.slice_body_fetch_41',
    'Mochi.Machine.Mmap.slice_body_fetch_47',
    'Mochi.Machine.Mmap.slice_body_fetch_5',
    'Mochi.Machine.Mmap.slice_body_fetch_50',
    'Mochi.Machine.Mmap.slice_body_fetch_7',
    'Mochi.Machine.Mmap.slice_body_fetch_8',
    'Mochi.Machine.Mmap.slice_body_fetch_9',
    'Mochi.Machine.Mmap.slice_body_prefix_decodes',
    'Mochi.Machine.Mmap.slice_clamp_continue',
    'Mochi.Machine.Mmap.slice_clamp_loaded',
    'Mochi.Machine.Mmap.slice_entry_decodes',
    'Mochi.Machine.Mmap.slice_entry_handoff',
    'Mochi.Machine.Mmap.slice_entry_spec',
    'Mochi.Machine.Mmap.slice_fetch_0',
    'Mochi.Machine.Mmap.slice_fetch_14',
    'Mochi.Machine.Mmap.slice_fetch_17',
    'Mochi.Machine.Mmap.slice_fetch_20',
    'Mochi.Machine.Mmap.slice_fetch_22',
    'Mochi.Machine.Mmap.slice_fetch_25',
    'Mochi.Machine.Mmap.slice_fetch_29',
    'Mochi.Machine.Mmap.slice_fetch_32',
    'Mochi.Machine.Mmap.slice_fetch_35',
    'Mochi.Machine.Mmap.slice_fetch_39',
    'Mochi.Machine.Mmap.slice_fetch_4',
    'Mochi.Machine.Mmap.slice_fetch_43',
    'Mochi.Machine.Mmap.slice_fetch_45',
    'Mochi.Machine.Mmap.slice_fetch_49',
    'Mochi.Machine.Mmap.slice_fetch_52',
    'Mochi.Machine.Mmap.slice_fetch_7',
    'Mochi.Machine.Mmap.slice_helper_clamp_eq',
    'Mochi.Machine.Mmap.slice_length',
    'Mochi.Machine.Mmap.slice_payload_return_decodes',
    'Mochi.Machine.Mmap.slice_payload_return_fetch_211',
    'Mochi.Machine.Mmap.slice_payload_return_fetch_215',
    'Mochi.Machine.Mmap.slice_payload_return_fetch_216',
    'Mochi.Machine.Mmap.slice_payload_return_fetch_217',
    'Mochi.Machine.Mmap.slice_payload_return_fetch_220',
    'Mochi.Machine.Mmap.slice_payload_return_fetch_222',
    'Mochi.Machine.Mmap.slice_payload_return_fetch_224',
    'Mochi.Machine.Mmap.slice_payload_return_scalar',
    'Mochi.Machine.Mmap.slice_payload_returns',
    'Mochi.Machine.Mmap.slice_payload_returns_concrete',
    'Mochi.Machine.Mmap.slice_prefix_no_vector',
    'Mochi.Machine.Mmap.slice_prefix_scalar',
    'Mochi.Machine.Mmap.slice_prepare_correct',
    'Mochi.Machine.Mmap.slice_prepare_loaded',
    'Mochi.Machine.Mmap.slice_prepare_refines',
    'Mochi.Machine.Mmap.slice_save_continue',
    'Mochi.Machine.Mmap.slice_save_loaded',
    'Mochi.Machine.Mmap.slice_short_return_decodes',
    'Mochi.Machine.Mmap.slice_short_return_fetch_156',
    'Mochi.Machine.Mmap.slice_short_return_fetch_160',
    'Mochi.Machine.Mmap.slice_short_return_fetch_163',
    'Mochi.Machine.Mmap.slice_short_return_fetch_164',
    'Mochi.Machine.Mmap.slice_short_return_fetch_165',
    'Mochi.Machine.Mmap.slice_short_return_fetch_167',
    'Mochi.Machine.Mmap.slice_short_return_fetch_169',
    'Mochi.Machine.Mmap.slice_short_return_scalar',
    'Mochi.Machine.Mmap.slice_short_returns',
    'Mochi.Machine.Mmap.slice_short_returns_concrete',
    'Mochi.Machine.Mmap.stack_store_other',
    'Mochi.Machine.Mmap.stack_words_disjoint',
    'Mochi.Machine.Mmap.stepLegacyVectorUsing_base',
    'Mochi.Machine.Mmap.stepLegacyVectorUsing_legacy',
    'Mochi.Machine.Mmap.stepLegacy_nonprefix',
    'Mochi.Machine.Mmap.stepLegacy_scalar_byte',
    'Mochi.Machine.Mmap.stepMixed_mov16',
    'Mochi.Machine.Mmap.stepMixed_vex',
    'Mochi.Machine.Mmap.stepVectorUsing_base',
    'Mochi.Machine.Mmap.stepVectorUsing_scalar',
    'Mochi.Machine.Mmap.stepVector_base',
    'Mochi.Machine.Mmap.stepVector_vex',
    'Mochi.Machine.Mmap.stored_byte',
    'Mochi.Machine.Mmap.stored_word',
    'Mochi.Machine.Mmap.toBytes_drop_chunk',
    'Mochi.Machine.Mmap.toBytes_take_prefix',
    'Mochi.Machine.Mmap.u64Ref_eq',
    'Mochi.Machine.Mmap.u64_bad_refines',
    'Mochi.Machine.Mmap.u64_bad_refines_exec',
    'Mochi.Machine.Mmap.u64_bad_returns',
    'Mochi.Machine.Mmap.u64_bad_returns_exec',
    'Mochi.Machine.Mmap.u64_big_convert',
    'Mochi.Machine.Mmap.u64_big_refines',
    'Mochi.Machine.Mmap.u64_big_tail',
    'Mochi.Machine.Mmap.u64_even_returns',
    'Mochi.Machine.Mmap.u64_even_returns_exec',
    'Mochi.Machine.Mmap.u64_large_refines',
    'Mochi.Machine.Mmap.u64_prefix_decodes',
    'Mochi.Machine.Mmap.u64_read_iteration',
    'Mochi.Machine.Mmap.u64_read_iteration_exec',
    'Mochi.Machine.Mmap.u64_refines_runtime',
    'Mochi.Machine.Mmap.u64_runtime_fetch',
    'Mochi.Machine.Mmap.u64_scalar_refines',
    'Mochi.Machine.Mmap.u64_scalar_refines_exec',
    'Mochi.Machine.Mmap.u64_small_returns',
    'Mochi.Machine.Mmap.u64_small_returns_exec',
    'Mochi.Machine.Mmap.u64_word_loop',
    'Mochi.Machine.Mmap.u64_word_loop_exec',
    'Mochi.Machine.Mmap.u64_word_refines',
    'Mochi.Machine.Mmap.u64_word_returns',
    'Mochi.Machine.Mmap.u64_word_returns_exec',
    'Mochi.Machine.Mmap.u8_even_returns',
    'Mochi.Machine.Mmap.u8_large_refines',
    'Mochi.Machine.Mmap.u8_odd_returns',
    'Mochi.Machine.Mmap.u8_refines',
    'Mochi.Machine.Mmap.u8_refines_at',
    'Mochi.Machine.Mmap.vector_movq_fetch',
    'Mochi.Machine.Mmap.vector_store_eq',
    'Mochi.Machine.Mmap.vector_store_fetch',
    'Mochi.Machine.Mmap.vector_unpack_fetch',
    'Mochi.Machine.Mmap.vex_header_dup',
    'Mochi.Machine.Mmap.vex_moved_low',
    'Mochi.Machine.Mmap.vex_movq_effect',
    'Mochi.Machine.Mmap.vex_store_effect',
    'Mochi.Machine.Mmap.vex_unpack_effect',
    'Mochi.Machine.Mmap.vex_xmm0_set',
    'Mochi.Machine.Mmap.withRuntimeUsing_base',
    'Mochi.Machine.Mmap.withRuntimeUsing_call',
    'Mochi.Machine.Mmap.withRuntimeUsing_code',
    'Mochi.Machine.Mmap.wordBits_eq',
    'Mochi.Machine.Mmap.wordBits_rdU64',
    'Mochi.Machine.Mmap.wordLoop_eight_bound',
    'Mochi.Machine.Mmap.bytesAt_fragment',
    'Mochi.Machine.Mmap.bytesAt_fragment_at',
    'Mochi.Machine.Mmap.vex_header_parts',
    'Mochi.Machine.Mmap.legacy_header_parts',
    'Mochi.Machine.Mmap.runsWith_next',
    'Mochi.Machine.Mmap.header_count_step',
    'Mochi.Machine.Mmap.header_pointer_step',
    'Mochi.Machine.Mmap.header_tag_value_step',
    'Mochi.Machine.Mmap.header_tag_store_step',
    'Mochi.Machine.Mmap.vex_header_move_step',
    'Mochi.Machine.Mmap.vex_header_unpack_step',
    'Mochi.Machine.Mmap.vex_header_store_step',
    'Mochi.Machine.Mmap.legacy_header_move_step',
    'Mochi.Machine.Mmap.legacy_header_unpack_step',
    'Mochi.Machine.Mmap.legacy_header_store_step',
    'Mochi.Machine.Mmap.header_write_frame',
    'Mochi.Machine.Mmap.initialized_header_frame',
    'Mochi.Machine.Mmap.vex_header_continue',
    'Mochi.Machine.Mmap.legacy_header_continue',
    'Mochi.Machine.Mmap.vex_header_correct',
    'Mochi.Machine.Mmap.legacy_header_correct',
    'Mochi.Machine.Mmap.slice_copy_loop_decodes',
    'Mochi.Machine.Mmap.slice_copy_fetch_128',
    'Mochi.Machine.Mmap.slice_copy_fetch_132',
    'Mochi.Machine.Mmap.slice_copy_fetch_136',
    'Mochi.Machine.Mmap.slice_copy_fetch_138',
    'Mochi.Machine.Mmap.slice_copy_fetch_143',
    'Mochi.Machine.Mmap.slice_copy_fetch_147',
    'Mochi.Machine.Mmap.slice_copy_fetch_151',
    'Mochi.Machine.Mmap.slice_copy_fetch_154',
    'Mochi.Machine.Mmap.slice_copy_no_vector',
    'Mochi.Machine.Mmap.slice_copy_scalar',
    'Mochi.Machine.Mmap.byte_toBytes',
    'Mochi.Machine.Mmap.load_stored_byte',
    'Mochi.Machine.Mmap.SliceCopyFrame.trans',
    'Mochi.Machine.Mmap.SliceCopyFrame.reg',
    'Mochi.Machine.Mmap.SliceCopyFrame.of_step',
    'Mochi.Machine.Mmap.slice_copy_iteration',
    'Mochi.Machine.Mmap.payload_address_offset',
    'Mochi.Machine.Mmap.payload_address_ne',
    'Mochi.Machine.Mmap.load_store_byte_other',
    'Mochi.Machine.Mmap.slice_copy_header_loop',
    'Mochi.Machine.Mmap.slice_copy_payload_entry',
    'Mochi.Machine.Mmap.slice_copy_prefix_loop',
    'Mochi.Machine.Mmap.ByteArrayMeta.frame',
    'Mochi.Machine.Mmap.slice_copy_header_correct',
    'Mochi.Machine.Mmap.slice_copy_prefix_bound',
    'Mochi.Machine.Mmap.slice_vex_setup_decodes',
    'Mochi.Machine.Mmap.slice_legacy_setup_decodes',
    'Mochi.Machine.Mmap.double66_not_legacy',
    'Mochi.Machine.Mmap.legacy_fetch_double66',
    'Mochi.Machine.Mmap.stepMixed_double66',
    'Mochi.Machine.Mmap.slice_vex_setup_fetch_90',
    'Mochi.Machine.Mmap.slice_vex_setup_fetch_95',
    'Mochi.Machine.Mmap.slice_vex_setup_fetch_98',
    'Mochi.Machine.Mmap.slice_vex_setup_fetch_103',
    'Mochi.Machine.Mmap.slice_vex_setup_fetch_106',
    'Mochi.Machine.Mmap.slice_vex_setup_fetch_117',
    'Mochi.Machine.Mmap.slice_vex_setup_fetch_93',
    'Mochi.Machine.Mmap.slice_legacy_setup_fetch_89',
    'Mochi.Machine.Mmap.slice_legacy_setup_fetch_94',
    'Mochi.Machine.Mmap.slice_legacy_setup_fetch_97',
    'Mochi.Machine.Mmap.slice_legacy_setup_fetch_102',
    'Mochi.Machine.Mmap.slice_legacy_setup_fetch_106',
    'Mochi.Machine.Mmap.slice_legacy_setup_fetch_117',
    'Mochi.Machine.Mmap.slice_legacy_setup_fetch_92',
    'Mochi.Machine.Mmap.slice_vex_setup_nonempty',
    'Mochi.Machine.Mmap.slice_vex_setup_empty',
    'Mochi.Machine.Mmap.slice_legacy_setup_nonempty',
    'Mochi.Machine.Mmap.slice_legacy_setup_empty',
    'Mochi.Machine.Mmap.slice_vex_setup_scalar',
    'Mochi.Machine.Mmap.slice_legacy_setup_scalar',
    'Mochi.Machine.Mmap.slice_vex_setup_correct',
    'Mochi.Machine.Mmap.slice_legacy_setup_correct',
    'Mochi.Machine.Mmap.slice_payload_prefix_decodes',
    'Mochi.Machine.Mmap.slice_payload_reload_decodes',
    'Mochi.Machine.Mmap.slice_payload_fetch_176',
    'Mochi.Machine.Mmap.slice_payload_fetch_181',
    'Mochi.Machine.Mmap.slice_payload_fetch_184',
    'Mochi.Machine.Mmap.slice_payload_fetch_189',
    'Mochi.Machine.Mmap.slice_payload_fetch_193',
    'Mochi.Machine.Mmap.slice_payload_fetch_198',
    'Mochi.Machine.Mmap.slice_payload_fetch_206',
    'Mochi.Machine.Mmap.slice_payload_fetch_179',
    'Mochi.Machine.Mmap.slice_payload_prepare',
    'Mochi.Machine.Mmap.slice_payload_reload',
    'Mochi.Machine.Mmap.slice_payload_prefix_no_vector',
    'Mochi.Machine.Mmap.slice_payload_prefix_scalar',
    'Mochi.Machine.Mmap.slice_payload_reload_scalar',
    'Mochi.Machine.Mmap.slice_payload_prepare_correct',
    'Mochi.Machine.Mmap.slice_payload_reload_correct',
    'Mochi.Machine.Mmap.runtimeEngine_using',
    'Mochi.Machine.Mmap.runtimeEngine_code',
    'Mochi.Machine.Mmap.runtimeEngine_call',
    'Mochi.Machine.Mmap.memcpy_summary',
    'Mochi.Machine.Mmap.MemcpyReturn.rcx_frame',
    'Mochi.Machine.Mmap.memcpy_array_complete',
    'Mochi.Machine.Mmap.slice_memcpy_continue',
    'Mochi.Machine.Mmap.AllocReturn.header_slots',
    'Mochi.Machine.Mmap.AllocReturn.fresh_header',
    'Mochi.Machine.Mmap.slice_alloc_continue',
    'Mochi.Machine.Mmap.alloc_call_loaded',
    'Mochi.Machine.Mmap.ArrayReturn.of_result',
    'Mochi.Machine.Mmap.ArrayReturn.rebase',
    'Mochi.Machine.Mmap.slice_vex_zero_returns',
    'Mochi.Machine.Mmap.slice_legacy_zero_returns',
    'Mochi.Machine.Mmap.slice_zero_body',
    'Mochi.Machine.Mmap.slice_vex_zero_correct',
    'Mochi.Machine.Mmap.slice_legacy_zero_correct',
    'Mochi.Machine.Mmap.slice_saved_call_slot',
    'Mochi.Machine.Mmap.slice_saved_call_rsp',
    'Mochi.Machine.Mmap.stack_align_sub64',
    'Mochi.Machine.Mmap.slice_vex_alloc_zero',
    'Mochi.Machine.Mmap.slice_legacy_alloc_zero',
    'Mochi.Machine.Mmap.slice_vex_zero_helper',
    'Mochi.Machine.Mmap.slice_legacy_zero_helper',
    'Mochi.Machine.Mmap.rel32_jump_fetchF',
    'Mochi.Machine.Mmap.slice_fetchF_0',
    'Mochi.Machine.Mmap.slice_fetchF_4',
    'Mochi.Machine.Mmap.slice_fetchF_7',
    'Mochi.Machine.Mmap.slice_fetchF_14',
    'Mochi.Machine.Mmap.slice_fetchF_17',
    'Mochi.Machine.Mmap.slice_fetchF_20',
    'Mochi.Machine.Mmap.slice_fetchF_22',
    'Mochi.Machine.Mmap.slice_fetchF_25',
    'Mochi.Machine.Mmap.slice_fetchF_29',
    'Mochi.Machine.Mmap.slice_fetchF_32',
    'Mochi.Machine.Mmap.slice_fetchF_35',
    'Mochi.Machine.Mmap.slice_fetchF_39',
    'Mochi.Machine.Mmap.slice_fetchF_43',
    'Mochi.Machine.Mmap.slice_fetchF_45',
    'Mochi.Machine.Mmap.slice_fetchF_49',
    'Mochi.Machine.Mmap.slice_fetchF_52',
    'Mochi.Machine.Mmap.model_fetchF_0',
    'Mochi.Machine.Mmap.model_fetchF_4',
    'Mochi.Machine.Mmap.model_fetchF_8',
    'Mochi.Machine.Mmap.model_fetchF_10',
    'Mochi.Machine.Mmap.model_fetchF_14',
    'Mochi.Machine.Mmap.model_fetchF_16',
    'Mochi.Machine.Mmap.slice_entry_loaded',
    'Mochi.Machine.Mmap.model_entry_loaded',
    'Mochi.Machine.Mmap.slice_entry_no_vector',
    'Mochi.Machine.Mmap.slice_entry_scalar',
    'Mochi.Machine.Mmap.model_entry_no_vector',
    'Mochi.Machine.Mmap.model_entry_scalar',
    'Mochi.Machine.Mmap.slice_tail_scalar',
    'Mochi.Machine.Mmap.NatArgument.zero_word',
    'Mochi.Machine.Mmap.WordFrame.slice_saved_memory',
    'Mochi.Machine.Mmap.WordFrame.slice_saved_rsp',
    'Mochi.Machine.Mmap.ArrayReturn.word_frame',
    'Mochi.Machine.Mmap.slice_vex_zero_entry',
    'Mochi.Machine.Mmap.slice_legacy_zero_entry',
    'Mochi.Machine.Mmap.initialized_header_payload',
    'Mochi.Machine.Mmap.slice_vex_header_copy_returns',
    'Mochi.Machine.Mmap.slice_legacy_header_copy_returns',
    'Mochi.Machine.Mmap.slice_vex_header_copy_correct',
    'Mochi.Machine.Mmap.slice_legacy_header_copy_correct',
    'Mochi.Machine.Mmap.slice_vex_alloc_header_copy',
    'Mochi.Machine.Mmap.slice_legacy_alloc_header_copy',
    'Mochi.Machine.Mmap.slice_size',
    'Mochi.Machine.Mmap.slice_byte',
    'Mochi.Machine.Mmap.slice_vex_header_helper',
    'Mochi.Machine.Mmap.slice_legacy_header_helper',
    'Mochi.Machine.Mmap.slice_vex_header_entry',
    'Mochi.Machine.Mmap.slice_legacy_header_entry',
    'Mochi.Machine.Mmap.slice_vex_header_copy_at',
    'Mochi.Machine.Mmap.slice_legacy_header_copy_at',
    'Mochi.Machine.Mmap.slice_vex_zero_at',
    'Mochi.Machine.Mmap.slice_legacy_zero_at',
    'Mochi.Machine.Mmap.initialized_header_runtime_meta',
    'Mochi.Machine.Mmap.AllocAbiContract.to_base',
    'Mochi.Machine.Mmap.AllocAbiReturn.object_word',
    'Mochi.Machine.Mmap.alloc_abi_call_loaded',
    'Mochi.Machine.Mmap.call_spill_disjoint',
    'Mochi.Machine.Mmap.AllocAbiReturn.fresh_scratch',
    'Mochi.Machine.Mmap.prefix_tail_disjoint',
    'Mochi.Machine.Mmap.runtime_owner_call_separate',
    'Mochi.Machine.Mmap.slice_copy_prefix_framed',
    'Mochi.Machine.Mmap.slice_memcpy_loaded',
    'Mochi.Machine.Mmap.slice_memcpy_returns',
    'Mochi.Machine.Mmap.slice_payload_complete',
    'Mochi.Machine.Mmap.slice_copy_complete',
    'Mochi.Machine.Mmap.slice_copy_complete_bound',
    'Mochi.Machine.Mmap.slice_copy_complete_concrete',
    'Mochi.Machine.Mmap.slice_vex_nonempty_at',
    'Mochi.Machine.Mmap.slice_legacy_nonempty_at',
    'Mochi.Machine.Mmap.slice_nonempty_complete_bound',
    'Mochi.Machine.Mmap.slice_vex_alloc_nonempty',
    'Mochi.Machine.Mmap.slice_legacy_alloc_nonempty',
    'Mochi.Machine.Mmap.slice_alloc_nonempty_bound',
    'Mochi.Machine.Mmap.slice_header_source',
    'Mochi.Machine.Mmap.slice_payload_source',
    'Mochi.Machine.Mmap.slice_vex_all_at',
    'Mochi.Machine.Mmap.slice_legacy_all_at',
    'Mochi.Machine.Mmap.slice_vex_alloc_all',
    'Mochi.Machine.Mmap.slice_legacy_alloc_all',
    'Mochi.Machine.Mmap.slice_vex_helper_all',
    'Mochi.Machine.Mmap.slice_legacy_helper_all',
    'Mochi.Machine.Mmap.slice_helper_all_bound',
    'Mochi.Machine.Mmap.slice_vex_helper_concrete',
    'Mochi.Machine.Mmap.slice_legacy_helper_concrete',
    'Mochi.Machine.Mmap.slice_vex_entry_all',
    'Mochi.Machine.Mmap.slice_legacy_entry_all',
    'Mochi.Machine.Mmap.slice_entry_all_bound',
    'Mochi.Machine.Mmap.slice_whole',
    'Mochi.Machine.Mmap.NatArgument.scalar_input',
    'Mochi.Machine.Mmap.NatArgument.scalar_offset',
    'Mochi.Machine.Mmap.model_vex_entry_all',
    'Mochi.Machine.Mmap.model_legacy_entry_all',
    'Mochi.Machine.Mmap.model_entry_all_bound',
    'Mochi.Machine.Mmap.finalize_prefix_decodes',
    'Mochi.Machine.Mmap.finalize_prepare_decodes',
    'Mochi.Machine.Mmap.finalize_reload_decodes',
    'Mochi.Machine.Mmap.finalize_fetch_0',
    'Mochi.Machine.Mmap.finalize_fetch_4',
    'Mochi.Machine.Mmap.finalize_fetch_8',
    'Mochi.Machine.Mmap.finalize_fetch_11',
    'Mochi.Machine.Mmap.finalize_fetch_24',
    'Mochi.Machine.Mmap.finalize_fetch_28',
    'Mochi.Machine.Mmap.finalize_fetch_31',
    'Mochi.Machine.Mmap.finalize_fetch_41',
    'Mochi.Machine.Mmap.finalize_fetch_46',
    'Mochi.Machine.Mmap.finalize_fetch_14',
    'Mochi.Machine.Mmap.finalize_prefix_loaded',
    'Mochi.Machine.Mmap.finalize_prepare_loaded',
    'Mochi.Machine.Mmap.finalize_reload_loaded',
    'Mochi.Machine.Mmap.finalize_prefix_scalar',
    'Mochi.Machine.Mmap.finalize_prepare_scalar',
    'Mochi.Machine.Mmap.finalize_reload_scalar',
    'Mochi.Machine.Mmap.finalize_prefix_correct',
    'Mochi.Machine.Mmap.finalize_prepare_correct',
    'Mochi.Machine.Mmap.finalize_reload_correct',
    'Mochi.Machine.Mmap.free_tail_loaded',
    'Mochi.Machine.Mmap.munmap_call_loaded',
    'Mochi.Machine.Mmap.finalize_release_loaded',
    'Mochi.Machine.Mmap.finalize_all_loaded',
    'Mochi.Machine.Mmap.finalize_refines',
    'Mochi.Machine.Mmap.init_prefix_decodes',
    'Mochi.Machine.Mmap.init_return_decodes',
    'Mochi.Machine.Mmap.init_fetch_0',
    'Mochi.Machine.Mmap.init_fetch_4',
    'Mochi.Machine.Mmap.init_foreach_fixed_fetch',
    'Mochi.Machine.Mmap.init_finalizer_fixed_fetch',
    'Mochi.Machine.Mmap.init_class_local_fetch',
    'Mochi.Machine.Mmap.init_class_legacy_fetch',
    'Mochi.Machine.Mmap.init_class_client_fetch',
    'Mochi.Machine.Mmap.ExternalClassMemory.frame',
    'Mochi.Machine.Mmap.register_class_call_loaded',
    'Mochi.Machine.Mmap.Encoding.memory_rip_of_unsigned',
    'Mochi.Machine.Mmap.Encoding.raw_rip_lea_rsi_of_memory',
    'Mochi.Machine.Mmap.Encoding.decodeF_rip_lea_rsi',
    'Mochi.Machine.Mmap.Encoding.raw_rip_lea_rdi_of_memory',
    'Mochi.Machine.Mmap.Encoding.decodeF_rip_lea_rdi',
    'Mochi.Machine.Mmap.Encoding.raw_rip_mov_rax_of_memory',
    'Mochi.Machine.Mmap.Encoding.decodeF_rip_mov_rax',
    'Mochi.Machine.Mmap.fetchWith_seven',
    'Mochi.Machine.Mmap.rip_lea_rsi_fetch',
    'Mochi.Machine.Mmap.rip_lea_rdi_fetch',
    'Mochi.Machine.Mmap.rip_mov_rax_fetch',
    'Mochi.Machine.Mmap.init_prepare_relocated',
    'Mochi.Machine.Mmap.mov64_rax_all_ram',
    'Mochi.Machine.Mmap.load_stored_u64',
    'Mochi.Machine.Mmap.init_store_loaded',
    'Mochi.Machine.Mmap.init_return_loaded',
    'Mochi.Machine.Mmap.init_publish_loaded',
    'Mochi.Machine.Mmap.init_all_loaded',
    'Mochi.Machine.Mmap.init_refines_runtime',
    'Mochi.Machine.Mmap.init_return_fetch_0',
    'Mochi.Machine.Mmap.init_return_fetch_4',
    'Mochi.Machine.Mmap.rip_address',
    'Mochi.Machine.Mmap.lea64_all',
    'Mochi.Machine.Mmap.init_prepare_callbacks',
}
expected.update({
    'Mochi.Machine.Mmap.PreparedErrorIOInputs.complete',
    'Mochi.Machine.Mmap.FreeMmapErrorIOInputs.complete',
    'Mochi.Machine.Mmap.NoMemoryCloseIOInputs.complete',
    'Mochi.Machine.Mmap.LocateCloseInputs.continue',
    'Mochi.Machine.Mmap.StatErrorIOInputs.complete',
    'Mochi.Machine.Mmap.MmapCleanupErrorIOInputs.complete',
    'Mochi.Machine.Mmap.LibcMmapReturn.args_frame',
    'Mochi.Machine.Mmap.MmapWorldInputs.classify',
    'Mochi.Machine.Mmap.MmapVexPhaseInputs.complete',
    'Mochi.Machine.Mmap.MmapLegacyPhaseInputs.complete',
    'Mochi.Machine.Mmap.MmapPhaseResult.memory_frame',
    'Mochi.Machine.Mmap.map_alloc_init_outside',
    'Mochi.Machine.Mmap.MapInitInputs.initialize',
    'Mochi.Machine.Mmap.MapInitVexInputs.complete',
    'Mochi.Machine.Mmap.MapInitLegacyInputs.complete',
})
expected.update({
    'Mochi.Machine.Mmap.malloc_result_outside',
    'Mochi.Machine.Mmap.MallocWorldInputs.classify',
    'Mochi.Machine.Mmap.MallocVexInputs.complete',
    'Mochi.Machine.Mmap.MallocLegacyInputs.complete',
    'Mochi.Machine.Mmap.stat_result_outside',
    'Mochi.Machine.Mmap.FstatWorldInputs.classify',
    'Mochi.Machine.Mmap.FstatVexInputs.complete',
    'Mochi.Machine.Mmap.FstatLegacyInputs.complete',
    'Mochi.Machine.Mmap.StatPrepareInputs.prepare',
    'Mochi.Machine.Mmap.FstatPreparedVexInputs.complete',
    'Mochi.Machine.Mmap.FstatPreparedLegacyInputs.complete',
    'Mochi.Machine.Mmap.OpenPhaseVexInputs.complete',
    'Mochi.Machine.Mmap.OpenPhaseLegacyInputs.complete',
    'Mochi.Machine.Mmap.OpenInitialInputs.start',
    'Mochi.Machine.Mmap.OpenInitialVexPhaseInputs.complete',
    'Mochi.Machine.Mmap.OpenInitialLegacyPhaseInputs.complete',
})
expected.update({
    'Mochi.Machine.Mmap.OpenPhaseVexInputs.finish',
    'Mochi.Machine.Mmap.OpenPhaseVexInputs.safe',
    'Mochi.Machine.Mmap.OpenPhaseLegacyInputs.finish',
    'Mochi.Machine.Mmap.OpenPhaseLegacyInputs.safe',
})
expected.update({
    'Mochi.Machine.Mmap.native_eventually',
    'Mochi.Machine.Mmap.OnceNativeInputs.complete',
    'Mochi.Machine.Mmap.OpenPrologueInputs.boundary',
    'Mochi.Machine.Mmap.ConstructorVexInputs.complete',
    'Mochi.Machine.Mmap.ConstructorLegacyInputs.complete',
    'Mochi.Machine.Mmap.OpenInitialVexPhaseInputs.safe',
    'Mochi.Machine.Mmap.OpenInitialLegacyPhaseInputs.safe',
})
expected.update({
    'Mochi.Machine.Mmap.worldWithCpu_witness',
    'Mochi.Machine.Mmap.eventually_world_witness',
    'Mochi.Machine.Mmap.libcOpenExternal_witness',
})
expected.update({
    'Mochi.Machine.Mmap.ConstructorVexInputs.enter',
    'Mochi.Machine.Mmap.ConstructorVexInputs.safe',
    'Mochi.Machine.Mmap.ConstructorVexInputs.witness',
    'Mochi.Machine.Mmap.ConstructorLegacyInputs.enter',
    'Mochi.Machine.Mmap.ConstructorLegacyInputs.safe',
    'Mochi.Machine.Mmap.ConstructorLegacyInputs.witness',
})
expected.update({
    'Mochi.Machine.Mmap.constructor_scalar_nonprefix',
    'Mochi.Machine.Mmap.constructor_scalar_0f',
    'Mochi.Machine.Mmap.constructor_endbr64',
    'Mochi.Machine.Mmap.legacy_66_c7_reject',
    'Mochi.Machine.Mmap.constructor_scalar_66_c7',
    'Mochi.Machine.Mmap.constructor_call',
    'Mochi.Machine.Mmap.Elf.shim_symbol_span',
    'Mochi.Machine.Mmap.Elf.shim_symbol_entry',
    'Mochi.Machine.Mmap.Elf.native_excludes_shim_symbol',
    'Mochi.Machine.Mmap.OpenPrologueResources.boundary',
    'Mochi.Machine.Mmap.Elf.prologue_from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.constructorCpu_code',
    'Mochi.Machine.Mmap.constructorCpu_native',
    'Mochi.Machine.Mmap.constructorCpu_external',
    'Mochi.Machine.Mmap.constructorCpu_shim',
    'Mochi.Machine.Mmap.constructor_scalar_at',
    'Mochi.Machine.Mmap.mmap_args_constructor_engine',
    'Mochi.Machine.Mmap.mmap_result_constructor_engine',
    'Mochi.Machine.Mmap.MmapResources.inputs',
    'Mochi.Machine.Mmap.MmapResources.classify',
    'Mochi.Machine.Mmap.Elf.symbol_fragment_loaded',
    'Mochi.Machine.Mmap.MmapRuntimeResources.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.shimCpu_scalar',
    'Mochi.Machine.Mmap.shimCpu_mixed',
    'Mochi.Machine.Mmap.shimCpu_native',
    'Mochi.Machine.Mmap.shimCpu_external',
    'Mochi.Machine.Mmap.shimCpu_initializer',
    'Mochi.Machine.Mmap.shimCpu_constructor',
    'Mochi.Machine.Mmap.InitRuntimeResources.inputs',
    'Mochi.Machine.Mmap.InitRuntimeResources.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.initializerScalar_inside',
    'Mochi.Machine.Mmap.initializerScalar_outside',
    'Mochi.Machine.Mmap.initializerScalar_constructor',
})
expected.update({
    'Mochi.Machine.Mmap.open_save_constructor_engine',
    'Mochi.Machine.Mmap.open_prepare_constructor_engine',
    'Mochi.Machine.Mmap.PrologueRuntimeResources.inputs',
    'Mochi.Machine.Mmap.PrologueRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.MmapResources.shimInputs',
    'Mochi.Machine.Mmap.MmapResources.shimClassify',
    'Mochi.Machine.Mmap.MmapRuntimeResources.shim_from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.OnceRuntimeResources.inputs',
    'Mochi.Machine.Mmap.OnceRuntimeResources.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.Elf.TextLoaded.frame',
    'Mochi.Machine.Mmap.constructor_entry_from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.open_initial_constructor_engine',
    'Mochi.Machine.Mmap.open_args_constructor_engine',
    'Mochi.Machine.Mmap.open_result_constructor_engine',
    'Mochi.Machine.Mmap.open_tag_constructor_engine',
    'Mochi.Machine.Mmap.open_errno_constructor_engine',
    'Mochi.Machine.Mmap.OpenRetryRuntimeResources.context',
    'Mochi.Machine.Mmap.OpenRetryRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.OpenInitialInputs.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.stat_prepare_constructor_engine',
    'Mochi.Machine.Mmap.stat_result_constructor_engine',
    'Mochi.Machine.Mmap.FstatRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.StatPrepareInputs.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.malloc_result_constructor_engine',
    'Mochi.Machine.Mmap.MallocRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.map_init_constructor_engine',
    'Mochi.Machine.Mmap.MapInitRuntimeResources.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.object_args_constructor_engine',
    'Mochi.Machine.Mmap.io_guard_constructor_engine',
    'Mochi.Machine.Mmap.io_words_constructor_engine',
    'Mochi.Machine.Mmap.io_jump_constructor_engine',
    'Mochi.Machine.Mmap.open_load_constructor_engine',
    'Mochi.Machine.Mmap.canary_check_constructor_engine',
    'Mochi.Machine.Mmap.open_return_constructor_engine',
    'Mochi.Machine.Mmap.IOFinishRuntimeResources.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.external_guard_constructor_engine',
    'Mochi.Machine.Mmap.external_wrap_constructor_engine',
    'Mochi.Machine.Mmap.ExternalVexRuntimeResources.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.HeartbeatVexRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.ClassVexInputs.from_elf',
    'Mochi.Machine.Mmap.CloseVexRuntimeResources.from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.error_guard_constructor_engine',
    'Mochi.Machine.Mmap.ErrorHeartbeatRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.ErrorIOFootprintResources.to_footprint',
    'Mochi.Machine.Mmap.ErrorIOFootprintResources.complete_from_elf',
    'Mochi.Machine.Mmap.DecodeErrorRuntimeResources.complete_from_elf',
    'Mochi.Machine.Mmap.open_error_route_from_elf',
    'Mochi.Machine.Mmap.mmap_error_route_from_elf',
    'Mochi.Machine.Mmap.no_memory_error_route_from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.CleanupCloseRuntimeResources.continue_from_elf',
    'Mochi.Machine.Mmap.CleanupFreeRuntimeResources.continue_from_elf',
    'Mochi.Machine.Mmap.LocateCloseRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.prepared_error_args_from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.headerCpu_outside',
    'Mochi.Machine.Mmap.headerCpu_scalar',
    'Mochi.Machine.Mmap.headerCpu_tiny',
    'Mochi.Machine.Mmap.instructionWindow_inside',
    'Mochi.Machine.Mmap.instructionWindow_outside',
    'Mochi.Machine.Mmap.headerOrdinary_dispatch',
    'Mochi.Machine.Mmap.headerOrdinary_qwords',
    'Mochi.Machine.Mmap.headerOrdinary_dwords',
    'Mochi.Machine.Mmap.headerTiny_inside',
    'Mochi.Machine.Mmap.headerOrdinary_tiny',
    'Mochi.Machine.Mmap.HeaderCopyRuntimeResources.from_elf',
    'Mochi.Machine.Mmap.headerOrdinary_close',
    'Mochi.Machine.Mmap.headerTiny_close',
    'Mochi.Machine.Mmap.headerCpu_close',
    'Mochi.Machine.Mmap.IOFinishInputs.retarget',
    'Mochi.Machine.Mmap.IOFinishInputs.with_header_cpu',
    'Mochi.Machine.Mmap.instructionWindow_relocated_before',
    'Mochi.Machine.Mmap.instructionWindow_relocated_after',
})
expected.update({
    'Mochi.Machine.Mmap.instructionWindow_member',
    'Mochi.Machine.Mmap.instructionWindow_shim',
    'Mochi.Machine.Mmap.headerOrdinary_shim',
    'Mochi.Machine.Mmap.headerTiny_shim',
    'Mochi.Machine.Mmap.headerCpu_native_preserved',
    'Mochi.Machine.Mmap.ExternalVexInputs.retarget',
    'Mochi.Machine.Mmap.HeartbeatVexInputs.retarget',
    'Mochi.Machine.Mmap.ClassVexInputs.retarget',
    'Mochi.Machine.Mmap.CloseVexInputs.retarget',
    'Mochi.Machine.Mmap.IOFinishInputs.with_header_dispatch',
    'Mochi.Machine.Mmap.ExternalVexInputs.with_header_dispatch',
    'Mochi.Machine.Mmap.HeartbeatVexInputs.with_header_dispatch',
    'Mochi.Machine.Mmap.ClassVexInputs.with_header_dispatch',
    'Mochi.Machine.Mmap.CloseVexInputs.with_header_dispatch',
    'Mochi.Machine.Mmap.headerOrdinary_before',
    'Mochi.Machine.Mmap.headerTiny_before',
    'Mochi.Machine.Mmap.headerCpu_before',
})
expected.update({
    'Mochi.Machine.Mmap.headerOrdinary_prefix',
    'Mochi.Machine.Mmap.headerTiny_prefix',
    'Mochi.Machine.Mmap.headerCpu_prefix',
    'Mochi.Machine.Mmap.headerCpu_external_preserved',
    'Mochi.Machine.Mmap.MmapWorldInputs.retarget',
    'Mochi.Machine.Mmap.MmapRuntimeResources.shim_inputs_from_elf',
    'Mochi.Machine.Mmap.MmapWorldInputs.with_header_dispatch',
    'Mochi.Machine.Mmap.ErrorHeartbeatInputs.retarget',
    'Mochi.Machine.Mmap.ErrorHeartbeatInputs.with_header_dispatch',
    'Mochi.Machine.Mmap.ErrorHeartbeatRuntimeResources.header_from_elf',
    'Mochi.Machine.Mmap.ErrorIOFootprintResources.complete_header_from_elf',
    'Mochi.Machine.Mmap.DecodeErrorRuntimeResources.complete_header_from_elf',
})
expected.update({
    'Mochi.Machine.Mmap.headerCpu_offset_unchanged',
    'Mochi.Machine.Mmap.CleanupCloseRuntimeResources.continue_header_from_elf',
    'Mochi.Machine.Mmap.CleanupFreeRuntimeResources.continue_header_from_elf',
    'Mochi.Machine.Mmap.LocateCloseRuntimeResources.header_from_elf',
    'Mochi.Machine.Mmap.open_error_route_header_from_elf',
    'Mochi.Machine.Mmap.mmap_error_route_header_from_elf',
    'Mochi.Machine.Mmap.no_memory_error_route_header_from_elf',
    'Mochi.Machine.Mmap.prepared_error_args_header_from_elf',
    'Mochi.Machine.Mmap.MmapWorldInputs.complete_with_returns',
})
expected.update({
    'Mochi.Machine.Mmap.MapInitInputs.retarget',
    'Mochi.Machine.Mmap.FstatWorldInputs.retarget',
    'Mochi.Machine.Mmap.MallocWorldInputs.retarget',
    'Mochi.Machine.Mmap.MapInitInputs.complete_with_returns',
})
expected.update({
    'Mochi.Machine.Mmap.MallocWorldInputs.complete_with_returns',
    'Mochi.Machine.Mmap.FstatWorldInputs.complete_with_returns',
})
expected.update({
    'Mochi.Machine.Mmap.StatPrepareInputs.retarget',
})
expected.update({
    'Mochi.Machine.Mmap.OpenRetryContext.retarget',
    'Mochi.Machine.Mmap.OpenInitialInputs.retarget',
    'Mochi.Machine.Mmap.OpenReturnInputs.finish',
    'Mochi.Machine.Mmap.OpenReturnInputs.complete',
    'Mochi.Machine.Mmap.OpenReturnInputs.safe',
    'Mochi.Machine.Mmap.nativeTransition_retarget',
    'Mochi.Machine.Mmap.InitInputs.retarget',
    'Mochi.Machine.Mmap.OnceNativeInputs.retarget',
    'Mochi.Machine.Mmap.headerCpu_outside_shim',
    'Mochi.Machine.Mmap.OpenPrologueResources.retarget',
    'Mochi.Machine.Mmap.PrologueRuntimeResources.header_from_elf',
    'Mochi.Machine.Mmap.OnceRuntimeResources.header_from_elf',
})
expected.add('Mochi.Machine.Mmap.MappedIOObjectReturn.accessor_representation')
if {name for name, _ in reports} != expected:
    raise SystemExit('axiom audit did not report every required theorem')
for name, report in reports:
    used = {axiom.strip() for axiom in report.split(',') if axiom.strip()}
    if used - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'unapproved axioms in {name}: {used}')
print('Standard-axiom audit passed')
PY
nice "$lake" env lean --run DumpBytes.lean "$out"
# These are exactly mochiMmap's buildO arguments, using its pinned runtime headers.
nice "$cc" -c -o "$out/mochi_mmap.o" "$repo/spec/c/mochi_mmap.c" \
  -I "$MOCHI_LEAN_PREFIX/include" -O2 -fPIC -Wall
# Resolve local code addresses in a small ELF. External runtime calls stay dynamic.
nice "$cc" -shared "$out/mochi_mmap.o" -o "$out/mochi_mmap.so"

check_elf() {
  local elf=$1
  python3 "$repo/tools/kraken_elf_certificate.py" "$elf" "$out/ElfCertificate.lean"
  nice "$lake" env lean "$out/ElfCertificate.lean" > "$out/elf-certificate.log" 2>&1 || {
    cat "$out/elf-certificate.log"
    return 1
  }
  python3 - "$out/elf-certificate.log" "$elf" "$repo/tools" <<'PYELF'
import re
import sys
from pathlib import Path
log = Path(sys.argv[1]).read_text()
reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
reports += [(name, '') for name in re.findall(
    r"^'([^']+)' does not depend on any axioms$", log, re.M)]
symbols = {
    'map_foreach', 'map_init', 'map_finalize', 'slice', 'mochi_mmap_open',
    'mochi_mmap_size', 'mochi_mmap_u8', 'mochi_mmap_u64',
    'mochi_mmap_slice', 'mochi_mmap_eq', 'mochi_mmap_model',
}
expected = {'image_size', 'image_storage', 'u8_count', 'u8_code',
            'reject_symbol', 'reject_segment', 'reject_offset', 'u8_refines_loaded',
            'size_count', 'size_code', 'size_refines_loaded',
            'u8_code_loads', 'u8_safe_loaded', 'u8_complete_loaded',
            'size_code_loads', 'size_safe_loaded', 'size_complete_loaded',
            'map_class_placement', 'map_class_zero_loaded',
            'map_once_placement', 'map_once_zero_loaded', 'initial_globals_loads',
            'reject_global_symbol', 'reject_global_segment', 'reject_global_address',
            'init_count', 'init_code', 'init_foreach_target', 'init_finalizer_target',
            'init_registration_target', 'init_class_target', 'init_complete_loaded',
            'init_safe_loaded', 'init_witness_loaded'}
expected |= {name + '_placement' for name in symbols}
expected |= {name + '_shim_span' for name in symbols}
expected |= {'prologue_count', 'prologue_code', 'prologue_init_target',
             'prologue_once_target', 'prologue_complete_loaded', 'prologue_safe_loaded'}
expected |= {'mmap_span', 'mmap_args_code', 'mmap_call_code', 'mmap_result_code',
             'mmap_native_target', 'mmap_complete_loaded', 'mmap_safe_loaded',
             'mmap_witness_loaded'}
expected |= {'decoder_ranges_order', 'decoder_ranges_bound', 'initializer_scalar_selected',
             'constructor_scalar_excluded', 'init_fetched_complete_loaded',
             'init_fetched_safe_loaded', 'init_fetched_witness_loaded'}
expected |= {'prologue_fetched_complete_loaded', 'prologue_fetched_safe_loaded',
             'prologue_fetched_witness_loaded', 'mmap_shim_complete_loaded',
             'mmap_shim_safe_loaded', 'mmap_shim_witness_loaded'}
expected |= {'once_span', 'once_code', 'once_native_target', 'once_fetched_complete_loaded',
             'once_fetched_safe_loaded', 'once_fetched_witness_loaded'}
expected |= {'entry_fetched_complete_loaded', 'entry_fetched_safe_loaded',
             'entry_fetched_witness_loaded'}
expected |= {'open_loop_count', 'open_loop_code', 'open_loop_entry_target',
             'open_loop_query_target', 'open_loop_context', 'open_retry_complete_loaded',
             'open_retry_safe_loaded', 'open_retry_witness_loaded', 'open_initial_count',
             'open_initial_code', 'open_initial_tag_code', 'open_initial_complete_loaded',
             'open_initial_safe_loaded', 'open_initial_witness_loaded'}
expected |= {
    'stat_prepare_count',
    'stat_prepare_code',
    'stat_call_count',
    'stat_call_code',
    'stat_result_code',
    'stat_native_target',
    'stat_prepare_complete_loaded',
    'stat_prepare_safe_loaded',
    'stat_prepare_witness_loaded',
    'stat_call_inputs',
    'stat_call_complete_loaded',
    'stat_call_safe_loaded',
    'stat_call_witness_loaded',
}
expected |= {
    'malloc_block_count',
    'malloc_args_code',
    'malloc_call_code',
    'malloc_result_code',
    'malloc_native_target',
    'malloc_block_inputs',
    'malloc_block_complete_loaded',
    'malloc_block_safe_loaded',
    'malloc_block_witness_loaded',
    'map_init_block_count',
    'map_init_block_code',
    'map_init_block_inputs',
    'map_init_block_complete_loaded',
    'map_init_block_safe_loaded',
    'map_init_block_witness_loaded',
}
expected |= {
    'io_success_before',
    'io_success_count',
    'io_success_args_code',
    'io_success_call_code',
    'io_success_guard_code',
    'io_success_words_code',
    'io_success_jump_code',
    'io_success_epilogue_code',
    'io_success_heartbeat_code',
    'io_success_alloc_target',
    'io_success_heartbeat_target',
    'io_success_inputs',
    'io_success_complete_loaded',
    'io_success_safe_loaded',
    'io_success_witness_loaded',
}
sys.path.insert(0, sys.argv[3])
from kraken_elf_certificate import search_hints
elf_bytes = Path(sys.argv[2]).read_bytes()
hints, _ = search_hints(elf_bytes)
open_offset = hints['mochi_mmap_open']['placement'][0]
if elf_bytes[open_offset + 20] != 0xb8:
    expected |= {
        'class_block_count',
        'class_scalar_code',
        'class_heartbeat_code',
        'class_slot_is_registered',
        'class_slot_target',
        'class_heartbeat_target',
        'class_external_base',
        'class_block_inputs',
        'class_block_complete_loaded',
        'class_block_safe_loaded',
        'class_block_witness_loaded',
        'close_block_count',
        'close_args_code',
        'close_call_code',
        'close_native_target',
        'close_class_base',
        'close_block_inputs',
        'close_block_complete_loaded',
        'close_block_safe_loaded',
        'close_block_witness_loaded',
        'error_io_before',
        'error_io_count',
        'error_io_args_code',
        'error_io_call_code',
        'error_io_guard_code',
        'error_io_words_code',
        'error_io_epilogue_code',
        'error_io_heartbeat_code',
        'error_io_alloc_target',
        'error_io_heartbeat_target',
        'error_io_inputs',
        'error_io_complete_loaded',
        'error_io_safe_loaded',
        'error_io_witness_loaded',
        'decoder_block_count',
        'decoder_call_code',
        'decoder_move_code',
        'decoder_native_target',
        'decoder_io_target',
        'decoder_heartbeat_target',
        'decoder_block_runs',
        'decoder_block_complete_loaded',
        'decoder_block_safe_loaded',
        'decoder_block_witness_loaded',
        'open_error_count',
        'open_error_args_code',
        'open_error_jump_code',
        'open_error_decoder_target',
        'open_error_runs',
        'open_error_complete_loaded',
        'open_error_safe_loaded',
        'open_error_witness_loaded',
        'mmap_error_count',
        'mmap_error_args_code',
        'mmap_error_jump_code',
        'mmap_error_decoder_target',
        'mmap_error_runs',
        'mmap_error_complete_loaded',
        'mmap_error_safe_loaded',
        'mmap_error_witness_loaded',
        'no_memory_error_count',
        'no_memory_error_args_code',
        'no_memory_error_jump_code',
        'no_memory_error_decoder_target',
        'no_memory_error_runs',
        'no_memory_error_complete_loaded',
        'no_memory_error_safe_loaded',
        'no_memory_error_witness_loaded',
        'no_memory_close_count',
        'no_memory_close_args_code',
        'no_memory_close_call_code',
        'no_memory_close_native_target',
        'no_memory_close_route_base',
        'no_memory_cleanup_runs',
        'no_memory_cleanup_complete_loaded',
        'no_memory_cleanup_safe_loaded',
        'no_memory_cleanup_witness_loaded',
        'stat_cleanup_count',
        'stat_cleanup_query_code',
        'stat_cleanup_args_code',
        'stat_cleanup_save_code',
        'stat_cleanup_close_code',
        'stat_cleanup_prepared_code',
        'stat_cleanup_query_target',
        'stat_cleanup_close_target',
        'stat_cleanup_decoder_base',
        'stat_cleanup_runs',
        'stat_cleanup_complete_loaded',
        'stat_cleanup_safe_loaded',
        'stat_cleanup_witness_loaded',
        'free_error_call_count',
        'free_error_call_args_code',
        'free_error_call_call_code',
        'free_error_call_native_target',
        'free_error_call_route_base',
        'free_error_runs',
        'free_error_complete_loaded',
        'free_error_safe_loaded',
        'free_error_witness_loaded',
        'mmap_cleanup_count',
        'mmap_cleanup_query_code',
        'mmap_cleanup_args_code',
        'mmap_cleanup_save_code',
        'mmap_cleanup_close_code',
        'mmap_cleanup_query_target',
        'mmap_cleanup_close_target',
        'mmap_cleanup_free_base',
        'mmap_cleanup_runs',
        'mmap_cleanup_complete_loaded',
        'mmap_cleanup_safe_loaded',
        'mmap_cleanup_witness_loaded',
        'header_copy_counts',
        'header_copy_dispatch_code',
        'header_copy_qwords_code',
        'header_copy_dwords_code',
        'header_copy_tiny_code',
        'header_copy_qwords_base',
        'header_copy_dwords_base',
        'header_copy_tiny_base',
        'header_copy_dispatch_stop',
        'header_copy_qwords_stop',
        'header_copy_dwords_stop',
        'header_copy_tiny_stop',
        'header_copy_inputs',
        'header_copy_complete_loaded',
        'header_copy_safe_loaded',
        'header_copy_witness_loaded',
        'io_header_args_base',
        'io_header_heartbeat_base',
        'io_header_allocation_outside',
        'io_header_heartbeat_outside',
        'io_header_inputs',
        'io_header_complete_loaded',
        'io_header_safe_loaded',
        'io_header_witness_loaded',
        'close_header_copy_base',
        'close_header_inputs',
        'close_header_complete_loaded',
        'close_header_safe_loaded',
        'close_header_witness_loaded',
        'header_vex_inputs',
        'header_vex_complete_loaded',
        'header_vex_safe_loaded',
        'header_vex_witness_loaded',
        'header_prepare_count',
        'header_prepare_code',
        'header_prepare_copy_base',
        'header_prepare_inputs',
        'header_prepare_complete_loaded',
        'header_prepare_safe_loaded',
        'header_prepare_witness_loaded',
        'mmap_header_inputs',
        'mmap_header_complete_loaded',
        'mmap_header_safe_loaded',
        'mmap_header_witness_loaded',
        'error_header_inputs',
        'error_header_complete_loaded',
        'error_header_safe_loaded',
        'error_header_witness_loaded',
        'decoder_header_runs',
        'decoder_header_complete_loaded',
        'decoder_header_safe_loaded',
        'decoder_header_witness_loaded',
        'open_error_header_window',
        'open_error_header_runs',
        'open_error_header_complete_loaded',
        'open_error_header_safe_loaded',
        'open_error_header_witness_loaded',
        'mmap_error_header_window',
        'mmap_error_header_runs',
        'mmap_error_header_complete_loaded',
        'mmap_error_header_safe_loaded',
        'mmap_error_header_witness_loaded',
        'no_memory_error_header_window',
        'no_memory_error_header_runs',
        'no_memory_error_header_complete_loaded',
        'no_memory_error_header_safe_loaded',
        'no_memory_error_header_witness_loaded',
        'no_memory_cleanup_header_window',
        'no_memory_cleanup_header_runs',
        'no_memory_cleanup_header_complete_loaded',
        'no_memory_cleanup_header_safe_loaded',
        'no_memory_cleanup_header_witness_loaded',
        'free_error_header_window',
        'free_error_header_runs',
        'free_error_header_complete_loaded',
        'free_error_header_safe_loaded',
        'free_error_header_witness_loaded',
        'stat_cleanup_header_window',
        'stat_cleanup_header_runs',
        'stat_cleanup_header_complete_loaded',
        'stat_cleanup_header_safe_loaded',
        'stat_cleanup_header_witness_loaded',
        'stat_prepared_header_window',
        'mmap_cleanup_header_window',
        'mmap_cleanup_header_runs',
        'mmap_cleanup_header_complete_loaded',
        'mmap_cleanup_header_safe_loaded',
        'mmap_cleanup_header_witness_loaded',
        'mmap_phase_header_success_base',
        'mmap_phase_header_failure_base',
        'mmap_phase_header_complete_loaded',
        'mmap_phase_header_safe_loaded',
        'mmap_phase_header_witness_loaded',
        'map_init_block_header_window',
        'map_init_block_header_inputs',
        'map_init_block_header_complete_loaded',
        'map_init_block_header_safe_loaded',
        'map_init_block_header_witness_loaded',
        'stat_call_header_window',
        'stat_call_header_inputs',
        'stat_call_header_complete_loaded',
        'stat_call_header_safe_loaded',
        'stat_call_header_witness_loaded',
        'malloc_block_header_window',
        'malloc_block_header_inputs',
        'malloc_block_header_complete_loaded',
        'malloc_block_header_safe_loaded',
        'malloc_block_header_witness_loaded',
        'MmapHeaderPhaseResources.complete',
        'CloseHeaderPhaseResources.runs',
        'map_init_header_empty_base',
        'map_init_header_mapped_base',
        'map_init_header_phase_complete_loaded',
        'map_init_header_phase_safe_loaded',
        'map_init_header_phase_witness_loaded',
        'MapInitHeaderPhaseResources.complete',
        'NoMemoryHeaderPhaseResources.runs',
        'malloc_header_allocated_base',
        'malloc_header_failed_base',
        'malloc_header_phase_complete_loaded',
        'malloc_header_phase_safe_loaded',
        'malloc_header_phase_witness_loaded',
        'MallocHeaderPhaseResources.complete',
        'StatCleanupHeaderPhaseResources.runs',
        'fstat_header_succeeded_base',
        'fstat_header_failed_base',
        'fstat_header_phase_complete_loaded',
        'fstat_header_phase_safe_loaded',
        'fstat_header_phase_witness_loaded',
        'FstatHeaderPhaseResources.complete',
        'stat_prepare_header_window',
        'stat_prepare_header_complete_loaded',
        'stat_prepare_header_safe_loaded',
        'stat_prepare_header_witness_loaded',
        'fstat_prepared_call_base',
        'fstat_prepared_header_complete_loaded',
        'fstat_prepared_header_safe_loaded',
        'fstat_prepared_header_witness_loaded',
        'open_initial_header_window',
        'open_initial_header_complete_loaded',
        'open_initial_header_safe_loaded',
        'open_initial_header_witness_loaded',
        'open_loop_header_window',
        'open_loop_header_context',
        'open_retry_header_complete_loaded',
        'open_retry_header_safe_loaded',
        'open_retry_header_witness_loaded',
        'OpenErrorHeaderPhaseResources.runs',
        'open_header_error_target',
        'open_header_stat_base',
        'open_header_query_distinct',
        'open_header_decision_distinct',
        'open_header_entry_distinct',
        'open_header_return_inputs',
        'open_header_phase_complete_loaded',
        'open_header_phase_safe_loaded',
        'open_header_phase_witness_loaded',
        'post_once_header_complete_loaded',
        'post_once_header_safe_loaded',
        'post_once_header_witness_loaded',
        'prologue_header_window',
        'prologue_header_complete_loaded',
        'prologue_header_safe_loaded',
        'prologue_header_witness_loaded',
        'once_header_call_window',
        'initializer_header_window',
        'once_header_complete_loaded',
        'once_header_safe_loaded',
        'once_header_witness_loaded',
        'entry_header_complete_loaded',
        'entry_header_safe_loaded',
        'entry_header_witness_loaded',
        'PostOnceHeaderPhaseResources.complete',
        'PostOnceHeaderPhaseResources.safe',
        'constructor_header_post_once_base',
        'constructor_header_complete_loaded',
        'constructor_header_safe_loaded',
        'constructor_header_witness_loaded',
        'external_block_count',
        'external_args_code',
        'external_call_code',
        'external_guard_code',
        'external_wrap_code',
        'external_native_target',
        'external_io_base',
        'external_heartbeat_base',
        'external_block_inputs',
        'external_block_complete_loaded',
        'external_block_safe_loaded',
        'external_block_witness_loaded',
    }
expected = {'Mochi.Machine.Mmap.Elf.Artifact.' + name for name in expected}
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    raise SystemExit('whole-ELF audit did not report every required certificate')
for name, report in reports:
    used = {axiom.strip() for axiom in report.split(',') if axiom.strip()}
    if used - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'unapproved axioms in {name}: {used}')
print(f'Whole-ELF accessor certificate audit passed ({len(reports)} reports)')
PYELF
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" map_foreach "$out/foreach.bin" \
    --objdump-json "$out/foreach.json"
  nice "$lake" env lean --run CrossCheck.lean map_foreach "$out/foreach.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_u8 "$out/u8.bin" \
    --prefix --objdump-json "$out/u8.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_u8 "$out/u8.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_size "$out/size.bin" \
    --prefix --objdump-json "$out/size.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_size "$out/size.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_u64 "$out/u64.bin" \
    --prefix --objdump-json "$out/u64.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_u64 "$out/u64.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_u64 324 lean_big_uint64_to_nat \
    "$out/u64-tail.bin" "$out/u64-tail.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_u64_tail \
    "$out/u64-tail.json" "$out/u64-tail.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_eq "$out/eq-prefix.bin" \
    --prefix --objdump-json "$out/eq-prefix.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_eq_prefix "$out/eq-prefix.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_eq 211 memcmp \
    "$out/eq-call.bin" "$out/eq-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_eq_call \
    "$out/eq-call.json" "$out/eq-call.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_eq "$out/eq-suffix.bin" \
    --offset 216 --prefix --objdump-json "$out/eq-suffix.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_eq_suffix "$out/eq-suffix.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_eq "$out/eq-false.bin" \
    --offset 376 --prefix --objdump-json "$out/eq-false.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_eq_false "$out/eq-false.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_slice "$out/slice-entry.bin" \
    --prefix --objdump-json "$out/slice-entry.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_slice "$out/slice-entry.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_slice 55 slice \
    "$out/slice-tail.bin" "$out/slice-tail.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_slice_tail \
    "$out/slice-tail.json" "$out/slice-tail.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_model "$out/model-entry.bin" \
    --prefix --objdump-json "$out/model-entry.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_model "$out/model-entry.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_model 20 slice \
    "$out/model-tail.bin" "$out/model-tail.json"
  nice "$lake" env lean --run CrossCheck.lean mochi_mmap_model_tail \
    "$out/model-tail.json" "$out/model-tail.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-body-prefix.bin" \
    --prefix --objdump-json "$out/slice-body-prefix.json"
  nice "$lake" env lean --run CrossCheck.lean slice_body_prefix "$out/slice-body-prefix.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" slice 53 lean_alloc_object \
    "$out/slice-alloc-call.bin" "$out/slice-alloc-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean slice_alloc_call \
    "$out/slice-alloc-call.json" "$out/slice-alloc-call.bin"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" slice 201 memcpy \
    "$out/slice-memcpy-call.bin" "$out/slice-memcpy-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean slice_memcpy_call \
    "$out/slice-memcpy-call.json" "$out/slice-memcpy-call.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-payload-prefix.bin" \
    --offset 176 --prefix --objdump-json "$out/slice-payload-prefix.json"
  nice "$lake" env lean --run CrossCheck.lean slice_payload_prefix "$out/slice-payload-prefix.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-payload-reload.bin" \
    --offset 206 --prefix --objdump-json "$out/slice-payload-reload.json"
  nice "$lake" env lean --run CrossCheck.lean slice_payload_reload "$out/slice-payload-reload.json"
  for block in 'prefix 0' 'prepare 24' 'reload 41'; do
    read -r stem offset <<< "$block"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" map_finalize "$out/finalize-$stem.bin" \
      --offset "$offset" --prefix --objdump-json "$out/finalize-$stem.json"
    nice "$lake" env lean --run CrossCheck.lean "finalize_$stem" "$out/finalize-$stem.json"
  done
  for entry in 'prefix 0' 'return 34'; do
    read -r stem offset <<< "$entry"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" map_init "$out/init-$stem.bin" \
      --offset "$offset" --prefix --objdump-json "$out/init-$stem.json"
    nice "$lake" env lean --run CrossCheck.lean "init_$stem" "$out/init-$stem.json"
  done
  python3 "$repo/tools/check_elf_canary.py" "$elf" "$out/canary-load.bin" \
    "$out/canary-sub.bin" "$out" --small-epilogue "$out/open-epilogue-small.bin" \
    --large-epilogue "$out/open-epilogue-large.bin" --small-prologue "$out/open-prologue-small.bin" \
    --large-prologue "$out/open-prologue-large.bin" --small-result "$out/open-result-small.bin" \
    --large-result "$out/open-result-large.bin" --errno "$out/open-errno-template.bin"
  for kind in load sub; do
    nice "$lake" env lean --run CrossCheck.lean "open_canary_$kind" "$out/canary-$kind.json"
  done
  nice "$lake" env lean --run CrossCheck.lean open_errno "$out/open-errno.json" "$out/open-errno.bin"
  result_variant=$(< "$out/open-result.variant")
  nice "$lake" env lean --run CrossCheck.lean "open_result_$result_variant" "$out/open-result.json"
  epilogue_variant=$(< "$out/open-epilogue.variant")
  nice "$lake" env lean --run CrossCheck.lean "open_epilogue_$epilogue_variant" "$out/open-epilogue.json"
  prologue_variant=$(< "$out/open-prologue.variant")
  nice "$lake" env lean --run CrossCheck.lean "open_prologue_$prologue_variant" \
    "$out/open-prologue.json" "$out/open-prologue.bin"
  nice "$lake" env lean --run CrossCheck.lean init_rip_foreach "$out/open-init.json" "$out/open-init.bin"
  nice "$lake" env lean --run CrossCheck.lean init_rip_finalizer "$out/open-once.json" "$out/open-once.bin"
  if [[ "$prologue_variant" == large ]]; then
    tag_offset=102
    open_call_offset=75
    errno_call_offset=86
    stat_call_offset=175
    malloc_args_offset=188
    malloc_call_offset=193
    malloc_result_offset=198
    map_alloc_init_offset=210
    mmap_args_offset=231
    mmap_call_offset=252
    mmap_result_offset=257
    map_header_prepare_offset=267
    map_header_bulk_offset=568
    map_header_dispatch_offset=283
    map_header_four_offset=293
    map_header_nonzero_offset=303
    map_header_small_offset=696
    map_header_tiny_offset=625
    map_header_last_word_offset=575
    map_header_first_word_offset=606
    stat_result_offset=180
    io_result_ok_offset=424
    io_result_error_offset=501
    close_stat_args_offset=453
    close_mmap_args_offset=667
    close_malloc_args_offset=730
  else
    tag_offset=101
    open_call_offset=74
    errno_call_offset=85
    stat_call_offset=173
    malloc_args_offset=186
    malloc_call_offset=191
    malloc_result_offset=196
    map_alloc_init_offset=208
    mmap_args_offset=229
    mmap_call_offset=250
    mmap_result_offset=255
    map_header_prepare_offset=265
    map_header_bulk_offset=560
    map_header_dispatch_offset=281
    map_header_four_offset=291
    map_header_nonzero_offset=301
    map_header_small_offset=688
    map_header_tiny_offset=617
    map_header_last_word_offset=567
    map_header_first_word_offset=598
    stat_result_offset=178
    io_result_ok_offset=414
    io_result_error_offset=493
    close_stat_args_offset=445
    close_mmap_args_offset=659
    close_malloc_args_offset=722
  fi
  if [[ "$prologue_variant" == large ]]; then
    io_jump_offset=441
  else
    io_jump_offset=431
  fi
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/io-success-jump-$prologue_variant.bin" --offset "$io_jump_offset" --prefix --objdump-json "$out/io-success-jump.json"
  nice "$lake" env lean --run CrossCheck.lean "io_success_jump_$prologue_variant" "$out/io-success-jump.json"
  python3 - "$out" "$prologue_variant" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
original = (out / f'io-success-jump-{sys.argv[2]}.bin').read_bytes()
for index in range(len(original)):
    changed = bytearray(original)
    changed[index] ^= 1
    (out / f'io-success-jump-byte-{index}.bin').write_bytes(changed)
PYNEG
  for changed in "$out"/io-success-jump-byte-*.bin; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
        --offset "$io_jump_offset" --prefix > "$out/io-success-jump-negative.log" 2>&1; then
      echo 'changed IO-success jump byte was accepted' >&2
      exit 1
    fi
  done
  if [[ "$prologue_variant" == large ]]; then
    object_alloc_sites="external external external-alloc-guard-large external_alloc_guard_large 346 351 356
io io io-alloc-guard-large io_alloc_guard_large 405 410 415
error io error-alloc-guard error_alloc_guard 482 487 492"
    heartbeat_sites='341 400 477'
    error_object_move_offset=474
    decode_error_args_sites='463 685'
    decode_error_call_offset=469
    saved_errno_sites='455 669'
    error_free_args_offset=677
    error_free_call_offset=680
    error_route_sites="error-path error_path 560
no-memory-args no_memory_args 737
open-error-jump open_error_jump 563
mmap-error-jump mmap_error_jump 691
no-memory-error-jump no_memory_error_jump 745"
  else
    object_alloc_sites="external external external-alloc-guard-small external_alloc_guard_small 339 344 349
io io io-alloc-guard-small io_alloc_guard_small 395 400 405
error io error-alloc-guard error_alloc_guard 474 479 484"
    heartbeat_sites='334 390 469'
    error_object_move_offset=466
    decode_error_args_sites='455 677'
    decode_error_call_offset=461
    saved_errno_sites='447 661'
    error_free_args_offset=669
    error_free_call_offset=672
    error_route_sites="error-path error_path 552
no-memory-args no_memory_args 729
open-error-jump open_error_jump 555
mmap-error-jump mmap_error_jump 683
no-memory-error-jump no_memory_error_jump 737"
  fi
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/error-object-move.bin" --offset "$error_object_move_offset" --prefix --objdump-json "$out/error-object-move.json"
  nice "$lake" env lean --run CrossCheck.lean error_object_move "$out/error-object-move.json"
  python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
original = (out / 'error-object-move.bin').read_bytes()
for index in range(len(original)):
    changed = bytearray(original)
    changed[index] ^= 1
    (out / f'error-object-move-byte-{index}.bin').write_bytes(changed)
PYNEG
  for changed in "$out"/error-object-move-byte-*.bin; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
        --offset "$error_object_move_offset" --prefix > "$out/error-object-move-negative.log" 2>&1; then
      echo 'changed decoded-error publication byte was accepted' >&2
      exit 1
    fi
  done
  while read -r stem mode offset; do
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/$stem.bin" --offset "$offset" --prefix --objdump-json "$out/$stem.json"
    nice "$lake" env lean --run CrossCheck.lean "$mode" "$out/$stem.json"
    python3 - "$out" "$stem" <<'PYROUTE'
import sys
from pathlib import Path
out = Path(sys.argv[1])
stem = sys.argv[2]
original = (out / f'{stem}.bin').read_bytes()
for index in range(len(original)):
    changed = bytearray(original)
    changed[index] ^= 1
    (out / f'{stem}-byte-{index}.bin').write_bytes(changed)
PYROUTE
    for changed in "$out/$stem"-byte-*.bin; do
      if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
          --offset "$offset" --prefix > "$out/error-route-negative.log" 2>&1; then
        echo 'changed error route byte was accepted' >&2
        exit 1
      fi
    done
  done <<< "$error_route_sites"
  for offset in $saved_errno_sites; do
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/error-saved-errno.bin" --offset "$offset" --prefix --objdump-json "$out/error-saved-errno.json"
    nice "$lake" env lean --run CrossCheck.lean error_saved_errno "$out/error-saved-errno.json"
  done
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/error-free-args.bin" --offset "$error_free_args_offset" --prefix --objdump-json "$out/error-free-args.json"
  nice "$lake" env lean --run CrossCheck.lean error_free_args "$out/error-free-args.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$error_free_call_offset" free \
    "$out/error-free-call.bin" "$out/error-free-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean error_free_call "$out/error-free-call.json" "$out/error-free-call.bin"
  if python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$error_free_call_offset" close \
      "$out/wrong-error-free-call.bin" "$out/wrong-error-free-call.json" --call \
      > "$out/error-free-target-negative.log" 2>&1; then
    echo 'wrong constructor free target was accepted' >&2
    exit 1
  fi
  python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for stem in ['error-saved-errno', 'error-free-args']:
    original = (out / f'{stem}.bin').read_bytes()
    for index in range(len(original)):
        changed = bytearray(original)
        changed[index] ^= 1
        (out / f'{stem}-byte-{index}.bin').write_bytes(changed)
PYNEG
  for offset in $saved_errno_sites; do
    for changed in "$out"/error-saved-errno-byte-*.bin; do
      if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
          --offset "$offset" --prefix > "$out/error-saved-errno-negative.log" 2>&1; then
        echo 'changed saved errno instruction byte was accepted' >&2
        exit 1
      fi
    done
  done
  for changed in "$out"/error-free-args-byte-*.bin; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
        --offset "$error_free_args_offset" --prefix > "$out/error-free-args-negative.log" 2>&1; then
      echo 'changed constructor free argument byte was accepted' >&2
      exit 1
    fi
  done
  for offset in $decode_error_args_sites; do
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/decode-error-args.bin" --offset "$offset" --prefix --objdump-json "$out/decode-error-args.json"
    nice "$lake" env lean --run CrossCheck.lean decode_error_args "$out/decode-error-args.json"
  done
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$decode_error_call_offset" lean_decode_io_error \
    "$out/decode-error-call.bin" "$out/decode-error-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean decode_error_call "$out/decode-error-call.json" "$out/decode-error-call.bin"
  if python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$decode_error_call_offset" lean_inc_heartbeat \
      "$out/wrong-decode-error-call.bin" "$out/wrong-decode-error-call.json" --call \
      > "$out/decode-error-target-negative.log" 2>&1; then
    echo 'wrong error decoder target was accepted' >&2
    exit 1
  fi
  python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
original = (out / 'decode-error-args.bin').read_bytes()
for index in range(len(original)):
    changed = bytearray(original)
    changed[index] ^= 1
    (out / f'decode-error-args-byte-{index}.bin').write_bytes(changed)
PYNEG
  for offset in $decode_error_args_sites; do
    for changed in "$out"/decode-error-args-byte-*.bin; do
      if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
          --offset "$offset" --prefix > "$out/decode-error-args-negative.log" 2>&1; then
        echo 'changed error decoder argument byte was accepted' >&2
        exit 1
      fi
    done
  done
  for offset in $heartbeat_sites; do
    python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$offset" lean_inc_heartbeat \
      "$out/heartbeat-call.bin" "$out/heartbeat-call.json" --call
    nice "$lake" env lean --run CrossCheck.lean heartbeat_call "$out/heartbeat-call.json" "$out/heartbeat-call.bin"
    if python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$offset" mi_malloc_small \
        "$out/wrong-heartbeat-call.bin" "$out/wrong-heartbeat-call.json" --call \
        > "$out/heartbeat-target-negative.log" 2>&1; then
      echo 'heartbeat CALL to the wrong runtime was accepted' >&2
      exit 1
    fi
  done
  while read -r kind args_kind guard_stem guard_mode args_offset call_offset guard_offset; do
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/object-alloc-args-$args_kind.bin" --offset "$args_offset" --prefix --objdump-json "$out/object-args.json"
    nice "$lake" env lean --run CrossCheck.lean "object_alloc_args_$args_kind" "$out/object-args.json"
    python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$call_offset" mi_malloc_small \
      "$out/object-alloc-call.bin" "$out/object-alloc-call.json" --call
    nice "$lake" env lean --run CrossCheck.lean object_alloc_call "$out/object-alloc-call.json" "$out/object-alloc-call.bin"
    if python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$call_offset" lean_inc_heartbeat \
        "$out/wrong-object-call.bin" "$out/wrong-object-call.json" --call \
        > "$out/object-call-target-negative.log" 2>&1; then
      echo 'object allocation CALL to the wrong runtime was accepted' >&2
      exit 1
    fi
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/$guard_stem.bin" --offset "$guard_offset" --prefix --objdump-json "$out/object-guard.json"
    nice "$lake" env lean --run CrossCheck.lean "$guard_mode" "$out/object-guard.json"
    python3 - "$out" "$kind" "$args_kind" "$guard_stem" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
kind, args_kind, guard_stem = sys.argv[2:]
for category, name in [('args', f'object-alloc-args-{args_kind}'), ('guard', guard_stem)]:
    original = (out / f'{name}.bin').read_bytes()
    for index in range(len(original)):
        changed = bytearray(original)
        changed[index] ^= 1
        (out / f'object-{kind}-{category}-byte-{index}.bin').write_bytes(changed)
PYNEG
    for changed in "$out"/object-"$kind"-args-byte-*.bin; do
      if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
          --offset "$args_offset" --prefix > "$out/object-args-negative.log" 2>&1; then
        echo 'changed raw object allocation argument was accepted' >&2
        exit 1
      fi
    done
    for changed in "$out"/object-"$kind"-guard-byte-*.bin; do
      if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
          --offset "$guard_offset" --prefix > "$out/object-guard-negative.log" 2>&1; then
        echo 'changed raw object allocation guard was accepted' >&2
        exit 1
      fi
    done
  done <<< "$object_alloc_sites"
  if [[ "$prologue_variant" == large ]]; then
    class_kind=class-vector
    class_mode=class_vector_load
  else
    class_kind=class-load
    class_mode=class_scalar_load
  fi
  python3 "$repo/tools/check_elf_rip.py" "$elf" mochi_mmap_open 327 "$class_kind" map_class \
    "$out/class-load.bin" "$out/class-load.json"
  nice "$lake" env lean --run CrossCheck.lean "$class_mode" "$out/class-load.json" "$out/class-load.bin"
  if python3 "$repo/tools/check_elf_rip.py" "$elf" mochi_mmap_open 327 "$class_kind" map_once \
      "$out/wrong-class-load.bin" "$out/wrong-class-load.json" > "$out/class-target-negative.log" 2>&1; then
    echo 'class load to the wrong global was accepted' >&2
    exit 1
  fi
  if [[ "$prologue_variant" == large ]]; then
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/constructor-class-spill.bin" --offset 335 --prefix --objdump-json "$out/class-spill.json"
    nice "$lake" env lean --run CrossCheck.lean constructor_class_spill "$out/class-spill.json"
  fi
  python3 - "$out" "$elf" "$repo/tools" <<'PYNEG'
import struct
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[3])
from check_elf_symbol_bytes import symbol_range
out, binary = map(Path, sys.argv[1:3])
original = (out / 'class-load.bin').read_bytes()
for index in range(len(original)):
    changed = bytearray(original)
    changed[index] ^= 1
    (out / f'class-load-byte-{index}.bin').write_bytes(changed)
spill = (out / 'constructor-class-spill.bin').read_bytes()
for index in range(len(spill)):
    changed = bytearray(spill)
    changed[index] ^= 1
    (out / f'class-spill-byte-{index}.bin').write_bytes(changed)
elf = bytearray(binary.read_bytes())
address, _ = symbol_range(binary, 'mochi_mmap_open')
address += 327 + len(original) - 4
header = struct.unpack_from('<16sHHIQQQIHHHHHH', elf)
for index in range(header[10]):
    segment = struct.unpack_from('<IIQQQQQQ', elf, header[5] + index * header[9])
    kind, flags, offset, start, _, size, _, _ = segment
    if kind == 1 and flags & 3 == 1 and start <= address < start + size:
        elf[offset + address - start] ^= 1
        break
else:
    raise SystemExit('class instruction displacement outside executable file bytes')
(out / 'class-displacement-mutant.elf').write_bytes(elf)
PYNEG
  if python3 "$repo/tools/check_elf_rip.py" "$out/class-displacement-mutant.elf" mochi_mmap_open 327 \
      "$class_kind" map_class "$out/wrong-class-load.bin" "$out/wrong-class-load.json" \
      > "$out/class-displacement-negative.log" 2>&1; then
    echo 'changed class-load displacement was accepted' >&2
    exit 1
  fi
  for changed in "$out"/class-load-byte-*.bin; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
        --offset 327 --prefix > "$out/class-load-byte-negative.log" 2>&1; then
      echo 'changed class-load byte was accepted' >&2
      exit 1
    fi
  done
  if [[ "$prologue_variant" == large ]]; then
    for changed in "$out"/class-spill-byte-*.bin; do
      if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
          --offset 335 --prefix > "$out/class-spill-byte-negative.log" 2>&1; then
        echo 'changed class-spill byte was accepted' >&2
        exit 1
      fi
    done
  fi
  if [[ "$prologue_variant" == large ]]; then
    external_wrap_offset=368
    external_value_offset=379
    external_store_offset=389
    external_vector_blocks='external-map-move external_map_move 374
external-unpack external_unpack 392
external-legacy-store external_legacy_store 396'
  else
    external_wrap_offset=361
    external_value_offset=361
    external_store_offset=376
    external_vector_blocks='vector-movq external_class_move 371
external-vex-store external_vex_store 385'
  fi
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/external-wrap-$prologue_variant.bin" --offset "$external_wrap_offset" --prefix
  for invocation in "external-header-value external_header_value $external_value_offset" \
      "external-header-store external_header_store $external_store_offset"; do
    read -r stem mode offset <<< "$invocation"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$out/$stem.bin" \
      --offset "$offset" --prefix --objdump-json "$out/external-instruction.json"
    nice "$lake" env lean --run CrossCheck.lean "$mode" "$out/external-instruction.json"
  done
  while read -r stem mode offset; do
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$out/$stem.bin" \
      --offset "$offset" --prefix --objdump-json "$out/external-instruction.json"
    nice "$lake" env lean --run CrossCheck.lean "$mode" "$out/external-instruction.json"
  done <<< "$external_vector_blocks"
  python3 - "$out" "$prologue_variant" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
variant = sys.argv[2]
original = (out / f'external-wrap-{variant}.bin').read_bytes()
if variant == 'large':
    value, store, vector_base, vector_disp, map_reg, class_reg, lane = 11, 21, 30, 31, 10, 4, 27
else:
    value, store, vector_base, vector_disp, map_reg, class_reg, lane = 0, 15, 27, 28, 22, 14, 23
fields = [
    ('refcount', value+2, 1), ('size', value+6, 1), ('tag', value+9, 1),
    ('header-base', store+2, 1), ('header-source', store+2, 8),
    ('vector-base', vector_base, 1), ('vector-offset', vector_disp, 1),
    ('map-register', map_reg, 1), ('class-register', class_reg, 1), ('lane', lane, 1),
]
for name, offset, mask in fields:
    changed = bytearray(original)
    changed[offset] ^= mask
    (out / f'external-wrap-{name}.bin').write_bytes(changed)
PYNEG
  for field in refcount size tag header-base header-source vector-base vector-offset map-register class-register lane; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$out/external-wrap-$field.bin" \
        --offset "$external_wrap_offset" --prefix > "$out/external-wrap-mutant.log" 2>&1; then
      echo "changed external object $prologue_variant $field was accepted" >&2
      exit 1
    fi
  done
  if [[ "$prologue_variant" == large ]]; then
    constructor_vector_kind=load
    constructor_vector_offset=368
  else
    constructor_vector_kind=insert
    constructor_vector_offset=379
  fi
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/constructor-$constructor_vector_kind.bin" --offset "$constructor_vector_offset" \
    --prefix --objdump-json "$out/constructor-vector.json"
  nice "$lake" env lean --run CrossCheck.lean "constructor_$constructor_vector_kind" "$out/constructor-vector.json"
  python3 - "$out" "$constructor_vector_kind" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
kind = sys.argv[2]
original = (out / f'constructor-{kind}.bin').read_bytes()
fields = [(0, 1), (1, 1), (2, 8), (3, 1), (4, 8), (5, 1)]
for index, (offset, mask) in enumerate(fields):
    changed = bytearray(original)
    changed[offset] ^= mask
    (out / f'constructor-vector-{index}.bin').write_bytes(changed)
PYNEG
  for index in 0 1 2 3 4 5; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
        "$out/constructor-vector-$index.bin" --offset "$constructor_vector_offset" \
        --prefix > "$out/constructor-vector-mutant.log" 2>&1; then
      echo "changed constructor $constructor_vector_kind byte $index was accepted" >&2
      exit 1
    fi
  done
  for invocation in "ok $io_result_ok_offset" "error $io_result_error_offset"; do
    read -r kind offset <<< "$invocation"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/io-result-$kind.bin" --offset "$offset" --prefix --objdump-json "$out/io-result-$kind.json"
    nice "$lake" env lean --run CrossCheck.lean "io_result_$kind" "$out/io-result-$kind.json"
  done
  for invocation in 'success 320 2' "stat $close_stat_args_offset 5" \
      "mmap $close_mmap_args_offset 5" "malloc $close_malloc_args_offset 2"; do
    read -r stem args_offset distance <<< "$invocation"
    call_offset=$((args_offset + distance))
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$out/close-args.bin" \
      --offset "$args_offset" --prefix --objdump-json "$out/close-$stem-args.json"
    nice "$lake" env lean --run CrossCheck.lean close_args "$out/close-$stem-args.json"
    python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$call_offset" close \
      "$out/close-$stem-call.bin" "$out/close-$stem-call.json" --call
    nice "$lake" env lean --run CrossCheck.lean close_call "$out/close-$stem-call.json" "$out/close-$stem-call.bin"
  done
  for invocation in "map-header-dispatch map_header_dispatch $map_header_dispatch_offset" \
      "map-header-four map_header_four $map_header_four_offset" \
      "map-header-nonzero map_header_nonzero $map_header_nonzero_offset" \
      "map-header-small map_header_small $map_header_small_offset" \
      "map-header-tiny map_header_tiny $map_header_tiny_offset" \
      "open-initial open_initial 56" "map-header-bulk map_header_bulk $map_header_bulk_offset"; do
    read -r stem mode offset <<< "$invocation"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/$stem-$prologue_variant.bin" --offset "$offset" --prefix --objdump-json "$out/$stem.json"
    nice "$lake" env lean --run CrossCheck.lean "${mode}_$prologue_variant" "$out/$stem.json"
  done
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/open-args-$prologue_variant.bin" --offset 64 --prefix --objdump-json "$out/open-args.json"
  nice "$lake" env lean --run CrossCheck.lean "open_args_$prologue_variant" "$out/open-args.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/open-tag-$prologue_variant.bin" --offset "$tag_offset" --prefix --objdump-json "$out/open-tag.json"
  nice "$lake" env lean --run CrossCheck.lean "open_tag_$prologue_variant" "$out/open-tag.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/stat-prepare-$prologue_variant.bin" --offset 168 --prefix --objdump-json "$out/stat-prepare.json"
  nice "$lake" env lean --run CrossCheck.lean "stat_prepare_$prologue_variant" "$out/stat-prepare.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$stat_call_offset" fstat \
    "$out/stat-call.bin" "$out/stat-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean stat_call "$out/stat-call.json" "$out/stat-call.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/stat-result-$prologue_variant.bin" --offset "$stat_result_offset" --prefix --objdump-json "$out/stat-result.json"
  nice "$lake" env lean --run CrossCheck.lean "stat_result_$prologue_variant" "$out/stat-result.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/malloc-args.bin" --offset "$malloc_args_offset" --prefix --objdump-json "$out/malloc-args.json"
  nice "$lake" env lean --run CrossCheck.lean malloc_args "$out/malloc-args.json"
  for invocation in "malloc-result malloc_result $malloc_result_offset" \
      "map-alloc-init map_alloc_init $map_alloc_init_offset"; do
    read -r stem mode offset <<< "$invocation"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/$stem-$prologue_variant.bin" --offset "$offset" --prefix --objdump-json "$out/$stem.json"
    nice "$lake" env lean --run CrossCheck.lean "${mode}_$prologue_variant" "$out/$stem.json"
  done
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$malloc_call_offset" malloc \
    "$out/malloc-call.bin" "$out/malloc-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean malloc_call "$out/malloc-call.json" "$out/malloc-call.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/mmap-args.bin" --offset "$mmap_args_offset" --prefix --objdump-json "$out/mmap-args.json"
  nice "$lake" env lean --run CrossCheck.lean mmap_args "$out/mmap-args.json"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$mmap_call_offset" mmap \
    "$out/mmap-call.bin" "$out/mmap-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean mmap_call "$out/mmap-call.json" "$out/mmap-call.bin"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/mmap-result-$prologue_variant.bin" --offset "$mmap_result_offset" --prefix --objdump-json "$out/mmap-result.json"
  nice "$lake" env lean --run CrossCheck.lean "mmap_result_$prologue_variant" "$out/mmap-result.json"
  for invocation in "map-header-prepare map_header_prepare $map_header_prepare_offset" \
      "map-header-last-word map_header_last_word $map_header_last_word_offset" \
      "map-header-first-word map_header_first_word $map_header_first_word_offset"; do
    read -r stem mode offset <<< "$invocation"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
      "$out/$stem.bin" --offset "$offset" --prefix --objdump-json "$out/$stem.json"
    nice "$lake" env lean --run CrossCheck.lean "$mode" "$out/$stem.json"
  done
  for invocation in 'open_once_call 51 pthread_once' "open_call $open_call_offset open" \
      "open_errno_call $errno_call_offset __errno_location"; do
    read -r mode offset target <<< "$invocation"
    python3 "$repo/tools/check_elf_rel32.py" "$elf" mochi_mmap_open "$offset" "$target" \
      "$out/$mode.bin" "$out/$mode.json" --call
    nice "$lake" env lean --run CrossCheck.lean "$mode" "$out/$mode.json" "$out/$mode.bin"
  done
  python3 - "$out" "$prologue_variant" <<'PYOPEN'
import sys
from pathlib import Path
out = Path(sys.argv[1])
variant = sys.argv[2]
parts = [f'open-args-{variant}.bin', 'open_call.bin', f'open-result-{variant}.bin',
         'open_errno_call.bin', 'open-errno.bin', f'open-tag-{variant}.bin']
quoted = b''.join((out / part).read_bytes() for part in parts)
expected_length = 44 if variant == 'large' else 43
if len(quoted) != expected_length:
    raise SystemExit('complete quoted open loop length differs')
(out / 'open-loop.bin').write_bytes(quoted)
for index in range(len(quoted)):
    changed = bytearray(quoted)
    changed[index] ^= 1
    (out / f'open-loop-byte-{index}.bin').write_bytes(changed)
PYOPEN
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open \
    "$out/open-loop.bin" --offset 64 --prefix --objdump-json "$out/open-loop.json"
  nice "$lake" env lean --run CrossCheck.lean "open_loop_$prologue_variant" \
    "$out/open-loop.json" "$out/open-loop.bin"
  for changed in "$out"/open-loop-byte-*.bin; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" mochi_mmap_open "$changed" \
        --offset 64 --prefix > "$out/open-loop-negative.log" 2>&1; then
      echo 'changed complete open loop byte was accepted' >&2
      exit 1
    fi
  done
  for reference in 'foreach 8 map_foreach' 'finalizer 15 map_finalize' 'class 27 map_class'; do
    read -r kind offset target <<< "$reference"
    python3 "$repo/tools/check_elf_rip.py" "$elf" map_init "$offset" "$kind" "$target" \
      "$out/init-$kind-linked.bin" "$out/init-$kind.json"
    nice "$lake" env lean --run CrossCheck.lean "init_rip_$kind" \
      "$out/init-$kind.json" "$out/init-$kind-linked.bin"
  done
  python3 "$repo/tools/check_elf_rel32.py" "$elf" map_init 22 lean_register_external_class \
    "$out/init-register-call.bin" "$out/init-register-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean init_register_call \
    "$out/init-register-call.json" "$out/init-register-call.bin"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" map_finalize 36 munmap \
    "$out/finalize-munmap-call.bin" "$out/finalize-munmap-call.json" --call
  nice "$lake" env lean --run CrossCheck.lean finalize_munmap_call \
    "$out/finalize-munmap-call.json" "$out/finalize-munmap-call.bin"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" map_finalize 16 free \
    "$out/finalize-free-empty.bin" "$out/finalize-free-empty.json"
  nice "$lake" env lean --run CrossCheck.lean finalize_free_empty \
    "$out/finalize-free-empty.json" "$out/finalize-free-empty.bin"
  python3 "$repo/tools/check_elf_rel32.py" "$elf" map_finalize 50 free \
    "$out/finalize-free-nonempty.bin" "$out/finalize-free-nonempty.json"
  nice "$lake" env lean --run CrossCheck.lean finalize_free_nonempty \
    "$out/finalize-free-nonempty.json" "$out/finalize-free-nonempty.bin"
  for header in 'count count 63' 'pointer pointer 69' 'tag-value tag_value 76' 'tag-store tag_store 81'; do
    read -r stem mode offset <<< "$header"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/header-$stem.bin" \
      --offset "$offset" --prefix --objdump-json "$out/header-$stem.json"
    nice "$lake" env lean --run CrossCheck.lean "slice_header_$mode" "$out/header-$stem.json"
  done
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-copy-loop.bin" \
    --offset 128 --prefix --objdump-json "$out/slice-copy-loop.json"
  nice "$lake" env lean --run CrossCheck.lean slice_copy_loop "$out/slice-copy-loop.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-short-return.bin" \
    --offset 156 --prefix --objdump-json "$out/slice-short-return.json"
  nice "$lake" env lean --run CrossCheck.lean slice_short_return "$out/slice-short-return.json"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-payload-return.bin" \
    --offset 211 --prefix --objdump-json "$out/slice-payload-return.json"
  nice "$lake" env lean --run CrossCheck.lean slice_payload_return "$out/slice-payload-return.json"
  if python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/vector-movq.bin" \
      --offset 58 --prefix --objdump-json "$out/vector-movq.json" > "$out/vector-family.log" 2>&1; then
    cat "$out/vector-family.log"
    nice "$lake" env lean --run CrossCheck.lean slice_vmovq "$out/vector-movq.json"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-vex-setup.bin" \
      --offset 90 --prefix --objdump-json "$out/slice-vex-setup.json"
    nice "$lake" env lean --run CrossCheck.lean slice_vex_setup "$out/slice-vex-setup.json"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/vex-header.bin" \
      --offset 58 --prefix
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/vector-unpack.bin" \
      --offset 72 --prefix --objdump-json "$out/vector-unpack.json"
    nice "$lake" env lean --run CrossCheck.lean slice_vpunpcklqdq "$out/vector-unpack.json"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/vector-store.bin" \
      --offset 85 --prefix --objdump-json "$out/vector-store.json"
    nice "$lake" env lean --run CrossCheck.lean slice_vmovdqu "$out/vector-store.json"
  else
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/legacy-movq.bin" \
      --offset 58 --prefix --objdump-json "$out/legacy-movq.json"
    nice "$lake" env lean --run CrossCheck.lean slice_movq "$out/legacy-movq.json"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/slice-legacy-setup.bin" \
      --offset 89 --prefix --objdump-json "$out/slice-legacy-setup.json"
    nice "$lake" env lean --run CrossCheck.lean slice_legacy_setup "$out/slice-legacy-setup.json"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/legacy-header.bin" \
      --offset 58 --prefix
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/legacy-unpack.bin" \
      --offset 72 --prefix --objdump-json "$out/legacy-unpack.json"
    nice "$lake" env lean --run CrossCheck.lean slice_punpcklqdq "$out/legacy-unpack.json"
    python3 "$repo/tools/check_elf_symbol_bytes.py" "$elf" slice "$out/legacy-store.bin" \
      --offset 85 --prefix --objdump-json "$out/legacy-store.json"
    nice "$lake" env lean --run CrossCheck.lean slice_movups "$out/legacy-store.json"
  fi
}
check_elf "$out/mochi_mmap.so"
if (( $# == 1 )); then
  check_elf "$linked_elf"
fi
python3 - "$repo" "$out" <<'PY'
import struct
import sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]) / 'tools'))
from check_elf_symbol_bytes import symbol_range
out = Path(sys.argv[2])
image = (out / 'mochi_mmap.so').read_bytes()
header = struct.unpack_from('<16sHHIQQQIHHHHHH', image)
def mutate_reference(symbol, instruction_offset, output_name, field_offset=3):
    elf = bytearray(image)
    address, _ = symbol_range(out / 'mochi_mmap.so', symbol)
    address += instruction_offset
    for index in range(header[10]):
        segment = struct.unpack_from('<IIQQQQQQ', elf, header[5] + index * header[9])
        kind, _, offset, start, _, length, _, _ = segment
        if kind == 1 and start <= address < start + length:
            elf[offset + address - start + field_offset] ^= 1
            break
    else:
        raise SystemExit('RIP-relative instruction has no file-backed segment')
    (out / output_name).write_bytes(elf)
mutate_reference('map_init', 8, 'init-rip-mutant.so')
mutate_reference('mochi_mmap_open', 6, 'open-init-mutant.so')
mutate_reference('mochi_mmap_open', 44, 'open-once-mutant.so')
mutate_reference('mochi_mmap_open', 95, 'open-errno-mutant.so', 2)
mutate_reference('mochi_mmap_open', 51, 'open-once-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 74, 'open-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 85, 'open-errno-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 173, 'stat-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 191, 'malloc-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 250, 'mmap-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 322, 'close-success-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 450, 'close-stat-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 664, 'close-mmap-call-mutant.so', 1)
mutate_reference('mochi_mmap_open', 724, 'close-malloc-call-mutant.so', 1)
PY
if python3 "$repo/tools/check_elf_rip.py" "$out/mochi_mmap.so" map_init 8 foreach map_finalize \
    "$out/wrong-rip.bin" "$out/wrong-rip.json" > "$out/rip-target.log" 2>&1; then
  echo 'wrong RIP-relative callback target was accepted' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_rip.py" "$out/mochi_mmap.so" map_init 8 finalizer map_foreach \
    "$out/wrong-rip.bin" "$out/wrong-rip.json" > "$out/rip-register.log" 2>&1; then
  echo 'wrong RIP-relative destination register was accepted' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_rip.py" "$out/init-rip-mutant.so" map_init 8 foreach map_foreach \
    "$out/wrong-rip.bin" "$out/wrong-rip.json" > "$out/rip-displacement.log" 2>&1; then
  echo 'changed RIP-relative displacement was accepted' >&2
  exit 1
fi
python3 - "$out" <<'PY'
import json
import sys
from pathlib import Path
out = Path(sys.argv[1])
for family, register in [('vector', '%xmm1'), ('legacy', '%xmm0')]:
    if not (out / f'{family}-movq.json').exists():
        continue
    for stem, old, new in [('movq', register, '%xmm2'),
                           ('unpack', register, '%xmm2'),
                           ('store', '0x8', '0x9')]:
        rows = json.loads((out / f'{family}-{stem}.json').read_text())
        changed = rows[0]['text'].replace(old, new, 1)
        if changed == rows[0]['text']:
            raise SystemExit(f'vector operand mutation missed {family} {stem}')
        rows[0]['text'] = changed
        (out / f'{family}-{stem}-operand.json').write_text(json.dumps(rows))
        rows[0]['text'] = 'nop'
        (out / f'{family}-{stem}-mnemonic.json').write_text(json.dumps(rows))
PY
for vector in 'vector movq vmovq' 'vector unpack vpunpcklqdq' 'vector store vmovdqu' \
              'legacy movq movq' 'legacy unpack punpcklqdq' 'legacy store movups'; do
  read -r family stem mnemonic <<< "$vector"
  [[ -f "$out/$family-$stem.json" ]] || continue
  for field in operand mnemonic; do
    if nice "$lake" env lean --run CrossCheck.lean "slice_$mnemonic" \
        "$out/$family-$stem-$field.json" > "$out/$family-$stem-$field.log" 2>&1; then
      echo "changed $family vector $field was accepted for $stem" >&2
      exit 1
    fi
  done
done
for symbol in slice model; do
  python3 - "$out/$symbol-tail.bin" "$out/changed-$symbol-tail.bin" <<'PY'
import sys
from pathlib import Path
value = bytearray(Path(sys.argv[1]).read_bytes())
value[1] ^= 1
Path(sys.argv[2]).write_bytes(value)
PY
  if nice "$lake" env lean --run CrossCheck.lean "mochi_mmap_${symbol}_tail" \
      "$out/$symbol-tail.json" "$out/changed-$symbol-tail.bin" > "$out/$symbol-mutant.log" 2>&1; then
    echo "changed $symbol displacement was accepted" >&2
    exit 1
  fi
done
python3 - "$out/eq-call.bin" "$out/changed-call.bin" <<'PY'
import sys
from pathlib import Path
value = bytearray(Path(sys.argv[1]).read_bytes())
value[1] ^= 1
Path(sys.argv[2]).write_bytes(value)
PY
if nice "$lake" env lean --run CrossCheck.lean mochi_mmap_eq_call \
    "$out/eq-call.json" "$out/changed-call.bin" > "$out/call-mutant.log" 2>&1; then
  echo 'changed call displacement was accepted' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_rel32.py" "$out/mochi_mmap.so" mochi_mmap_eq 211 \
    mochi_mmap_u8 "$out/wrong-call.bin" "$out/wrong-call.json" --call > "$out/call-target.log" 2>&1; then
  echo 'wrong call target was accepted' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_rel32.py" "$out/mochi_mmap.so" mochi_mmap_eq 211 \
    memcmp "$out/wrong-opcode.bin" "$out/wrong-opcode.json" > "$out/call-opcode.log" 2>&1; then
  echo 'CALL accepted as an E9 jump' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" \
    mochi_mmap_eq "$out/eq-suffix.bin" --offset 215 --prefix > "$out/offset-mutant.log" 2>&1; then
  echo 'wrong symbol offset was accepted' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" \
    mochi_mmap_eq "$out/eq-suffix.bin" --offset -1 --prefix > "$out/offset-invalid.log" 2>&1; then
  echo 'negative symbol offset was accepted' >&2
  exit 1
fi
python3 - "$out/u64-tail.bin" "$out/changed-tail.bin" <<'PY'
import sys
from pathlib import Path
value = bytearray(Path(sys.argv[1]).read_bytes())
value[1] ^= 1
Path(sys.argv[2]).write_bytes(value)
PY
if nice "$lake" env lean --run CrossCheck.lean mochi_mmap_u64_tail \
    "$out/u64-tail.json" "$out/changed-tail.bin" > "$out/tail-mutant.log" 2>&1; then
  echo 'changed tail displacement was accepted' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_rel32.py" "$out/mochi_mmap.so" mochi_mmap_u64 324 \
    mochi_mmap_u8 "$out/wrong-target.bin" "$out/wrong-target.json" > "$out/target-mutant.log" 2>&1; then
  echo 'wrong runtime target was accepted' >&2
  exit 1
fi
python3 - "$out/u8.bin" "$out/changed.bin" <<'PY'
import sys
from pathlib import Path
value = bytearray(Path(sys.argv[1]).read_bytes())
value[0] ^= 1
Path(sys.argv[2]).write_bytes(value)
PY
if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" \
    mochi_mmap_u8 "$out/changed.bin" --prefix > "$out/mutant.log" 2>&1; then
  echo 'FAIL: a changed proof byte passed the gate' >&2
  exit 1
fi
python3 - "$out" <<'PY'
import json
import sys
from pathlib import Path
out = Path(sys.argv[1])
for kind in ['load', 'sub']:
    row, = json.loads((out / f'canary-{kind}.json').read_text())
    changes = {
        'segment': row['text'].replace('%fs:', '%gs:'),
        'offset': row['text'].replace('0x28', '0x30'),
        'register': row['text'].replace('%rbp', '%rbx').replace('%rdx', '%rbx'),
        'operation': row['text'].replace('mov', 'add').replace('sub', 'add'),
    }
    for field, text in changes.items():
        (out / f'canary-{kind}-{field}.json').write_text(json.dumps([dict(row, text=text)]) + '\n')
PY
for kind in load sub; do
  for field in segment offset register operation; do
    if nice "$lake" env lean --run CrossCheck.lean "open_canary_$kind" \
        "$out/canary-$kind-$field.json" > "$out/canary-mutant.log" 2>&1; then
      echo "changed canary $field was accepted" >&2
      exit 1
    fi
  done
done
python3 - "$out" <<'PY'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for field, offset in [('saved-canary', 4), ('stack-frame', 26), ('condition', 18)]:
    for variant in ['small', 'large']:
        changed = bytearray((out / f'open-epilogue-{variant}.bin').read_bytes())
        changed[offset] ^= 1
        (out / f'open-epilogue-{variant}-{field}.bin').write_bytes(changed)
PY
for field in saved-canary stack-frame condition; do
  if python3 "$repo/tools/check_elf_canary.py" "$out/mochi_mmap.so" \
      "$out/canary-load.bin" "$out/canary-sub.bin" "$out" \
      --small-epilogue "$out/open-epilogue-small-$field.bin" \
      --large-epilogue "$out/open-epilogue-large-$field.bin" \
      > "$out/epilogue-mutant.log" 2>&1; then
    echo "changed epilogue $field was accepted" >&2
    exit 1
  fi
done
for reference in init once; do
  if python3 "$repo/tools/check_elf_canary.py" "$out/open-$reference-mutant.so" \
      "$out/canary-load.bin" "$out/canary-sub.bin" "$out" \
      --small-prologue "$out/open-prologue-small.bin" --large-prologue "$out/open-prologue-large.bin" \
      > "$out/prologue-rip-mutant.log" 2>&1; then
    echo "changed constructor $reference displacement was accepted" >&2
    exit 1
  fi
done
if python3 "$repo/tools/check_elf_rip.py" "$out/mochi_mmap.so" mochi_mmap_open 44 once map_class \
    "$out/wrong-once.bin" "$out/wrong-once.json" > "$out/once-target-mutant.log" 2>&1; then
  echo 'wrong constructor once-control target was accepted' >&2
  exit 1
fi
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for field, offset in [('result-register', 1), ('result-width', 0), ('test-operand', 3),
                      ('condition', 4), ('target', 5)]:
    for variant in ['small', 'large']:
        changed = bytearray((out / f'open-result-{variant}.bin').read_bytes())
        changed[offset] ^= 1
        (out / f'open-result-{variant}-{field}.bin').write_bytes(changed)
PYNEG
for field in result-register result-width test-operand condition target; do
  if python3 "$repo/tools/check_elf_canary.py" "$out/mochi_mmap.so" \
      "$out/canary-load.bin" "$out/canary-sub.bin" "$out" \
      --small-result "$out/open-result-small-$field.bin" \
      --large-result "$out/open-result-large-$field.bin" \
      > "$out/open-result-mutant.log" 2>&1; then
    echo "changed open-result $field was accepted" >&2
    exit 1
  fi
done
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for field, offset in [('destination', 1), ('width', 0), ('errno-value', 4), ('condition', 6)]:
    changed = bytearray((out / 'open-errno-template.bin').read_bytes())
    changed[offset] ^= 1
    (out / f'open-errno-{field}.bin').write_bytes(changed)
PYNEG
for field in destination width errno-value condition; do
  if python3 "$repo/tools/check_elf_canary.py" "$out/mochi_mmap.so" \
      "$out/canary-load.bin" "$out/canary-sub.bin" "$out" --errno "$out/open-errno-$field.bin" \
      > "$out/open-errno-mutant.log" 2>&1; then
    echo "changed errno $field was accepted" >&2
    exit 1
  fi
done
if python3 "$repo/tools/check_elf_canary.py" "$out/open-errno-mutant.so" \
    "$out/canary-load.bin" "$out/canary-sub.bin" "$out" --errno "$out/open-errno-template.bin" \
    > "$out/open-errno-target-mutant.log" 2>&1; then
  echo 'changed errno branch displacement was accepted' >&2
  exit 1
fi
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for stem, fields in [('args', [('flags', 3), ('path', 7), ('varargs', -1)]),
                     ('tag', [('tag-offset', 2), ('tag-value', 3), ('condition', 4), ('target', 5)])]:
    for field, offset in fields:
        changed = bytearray((out / f'open-{stem}-small.bin').read_bytes())
        changed[offset] ^= 1
        (out / f'open-{stem}-{field}.bin').write_bytes(changed)
PYNEG
for field in flags path varargs; do
  if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" mochi_mmap_open \
      "$out/open-args-$field.bin" --offset 64 --prefix > "$out/open-args-mutant.log" 2>&1; then
    echo "changed open argument $field was accepted" >&2
    exit 1
  fi
done
for field in tag-offset tag-value condition target; do
  if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" mochi_mmap_open \
      "$out/open-tag-$field.bin" --offset 101 --prefix > "$out/open-tag-mutant.log" 2>&1; then
    echo "changed string-tag $field was accepted" >&2
    exit 1
  fi
done
for invocation in 'open-once-call 51 pthread_once' 'open-call 74 open' 'open-errno-call 85 __errno_location'; do
  read -r stem offset target <<< "$invocation"
  if python3 "$repo/tools/check_elf_rel32.py" "$out/$stem-mutant.so" mochi_mmap_open "$offset" "$target" \
      "$out/rejected-call.bin" "$out/rejected-call.json" --call > "$out/open-call-mutant.log" 2>&1; then
    echo "changed $stem displacement was accepted" >&2
    exit 1
  fi
done
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for field, offset in [('buffer-register', 2), ('descriptor-register', 4)]:
    changed = bytearray((out / 'stat-prepare-small.bin').read_bytes())
    changed[offset] ^= 1
    (out / f'stat-prepare-{field}.bin').write_bytes(changed)
PYNEG
for field in buffer-register descriptor-register; do
  if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" mochi_mmap_open \
      "$out/stat-prepare-$field.bin" --offset 168 --prefix > "$out/stat-prepare-mutant.log" 2>&1; then
    echo "changed stat preparation $field was accepted" >&2
    exit 1
  fi
done
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for field, offset in [('result-register', 1), ('width', 0), ('condition', 3), ('target', 4)]:
    changed = bytearray((out / 'stat-result-small.bin').read_bytes())
    changed[offset] ^= 1
    (out / f'stat-result-{field}.bin').write_bytes(changed)
PYNEG
for field in result-register width condition target; do
  if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" mochi_mmap_open \
      "$out/stat-result-$field.bin" --offset 178 --prefix > "$out/stat-result-mutant.log" 2>&1; then
    echo "changed stat result $field was accepted" >&2
    exit 1
  fi
done
if python3 "$repo/tools/check_elf_rel32.py" "$out/stat-call-mutant.so" mochi_mmap_open 173 fstat \
    "$out/rejected-stat-call.bin" "$out/rejected-stat-call.json" --call > "$out/stat-call-mutant.log" 2>&1; then
  echo 'changed fstat CALL displacement was accepted' >&2
  exit 1
fi
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
fields = {
    'map-header-dispatch-small': [('count-register', 2), ('threshold', 3), ('condition', 5), ('target', 6)],
    'map-header-four-small': [('count-register', 2), ('bit', 3), ('condition', 5), ('target', 6)],
    'map-header-nonzero-small': [('count-register', 2), ('condition', 4), ('target', 5)],
    'map-header-small-small': [('first-source', 1), ('count-register', 4), ('first-destination', 7),
        ('last-index', 12), ('last-source-offset', 13), ('last-destination', 16),
        ('last-destination-offset', 18), ('exit-target', 20)],
    'map-header-tiny-small': [('byte-width', 1), ('byte-source', 2), ('byte-destination', 5),
        ('count-bit', 10), ('condition', 12), ('branch-target', 13), ('count-register', 19),
        ('halfword-width', 22), ('last-index', 24), ('last-source-offset', 25),
        ('last-destination', 29), ('last-destination-offset', 31), ('exit-target', 33)],
    'open-initial-small': [('string-register', 2), ('string-offset', 3), ('entry-jump', 5)],
    'map-header-bulk-small': [('count-register', 2), ('last-index', 10), ('last-offset', 11),
        ('eight-limit', 20), ('eight-condition', 22), ('eight-target', 23),
        ('alignment-mask', 30), ('counter-register', 32), ('stride', 37),
        ('first-index', 41), ('first-offset', 46), ('finish-register', 49),
        ('loop-condition', 50), ('loop-target', 51), ('exit-target', 53)],
    'map-header-prepare': [('header-limit', 1), ('pointer-store', 7), ('condition', 14), ('clamp-register', 15)],
    'map-header-last-word': [('source-index', 3), ('source-offset', 4), ('destination-register', 7), ('destination-offset', 9)],
    'map-header-first-word': [('source-register', 2), ('source-index', 3), ('destination-register', 6), ('destination-offset', 8)],
    'mmap-args': [('offset-register', 2), ('address-register', 4), ('descriptor-register', 7),
                  ('flags', 9), ('protection', 14), ('length-register', 20)],
    'mmap-result-small': [('width', 0), ('register', 2), ('failed-value', 3), ('condition', 5), ('target', 6)],
    'malloc-args': [('size', 1), ('register', 0)],
    'malloc-result-small': [('saved-pointer', 2), ('width', 3), ('condition', 7), ('target', 8)],
    'map-alloc-init-small': [('stat-offset', 4), ('pointer-store', 7), ('size-store', 14),
                            ('condition', 19), ('target', 20)],
}
for stem, changes in fields.items():
    original = (out / f'{stem}.bin').read_bytes()
    for field, offset in changes:
        changed = bytearray(original)
        changed[offset] ^= 1
        (out / f'{stem}-{field}.bin').write_bytes(changed)
PYNEG
for invocation in 'map-header-dispatch-small 281 count-register threshold condition target' \
    'map-header-four-small 291 count-register bit condition target' \
    'map-header-nonzero-small 301 count-register condition target' \
    'map-header-small-small 688 first-source count-register first-destination last-index last-source-offset last-destination last-destination-offset exit-target' \
    'map-header-tiny-small 617 byte-width byte-source byte-destination count-bit condition branch-target count-register halfword-width last-index last-source-offset last-destination last-destination-offset exit-target' \
    'open-initial-small 56 string-register string-offset entry-jump' \
    'map-header-bulk-small 560 count-register last-index last-offset eight-limit eight-condition eight-target alignment-mask counter-register stride first-index first-offset finish-register loop-condition loop-target exit-target' \
    'map-header-prepare 265 header-limit pointer-store condition clamp-register' \
    'map-header-last-word 567 source-index source-offset destination-register destination-offset' \
    'map-header-first-word 598 source-register source-index destination-register destination-offset' \
    'mmap-args 229 offset-register address-register descriptor-register flags protection length-register' \
    'mmap-result-small 255 width register failed-value condition target' \
    'malloc-args 186 size register' \
    'malloc-result-small 196 saved-pointer width condition target' \
    'map-alloc-init-small 208 stat-offset pointer-store size-store condition target'; do
  read -r -a mutation <<< "$invocation"
  stem=${mutation[0]}
  offset=${mutation[1]}
  for field in "${mutation[@]:2}"; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" mochi_mmap_open \
        "$out/$stem-$field.bin" --offset "$offset" --prefix > "$out/malloc-mutant.log" 2>&1; then
      echo "changed $stem $field was accepted" >&2
      exit 1
    fi
  done
done
if python3 "$repo/tools/check_elf_rel32.py" "$out/malloc-call-mutant.so" mochi_mmap_open 191 malloc \
    "$out/rejected-malloc-call.bin" "$out/rejected-malloc-call.json" --call > "$out/malloc-call-mutant.log" 2>&1; then
  echo 'changed malloc CALL displacement was accepted' >&2
  exit 1
fi
if python3 "$repo/tools/check_elf_rel32.py" "$out/mmap-call-mutant.so" mochi_mmap_open 250 mmap \
    "$out/rejected-mmap-call.bin" "$out/rejected-mmap-call.json" --call > "$out/mmap-call-mutant.log" 2>&1; then
  echo 'changed mmap CALL displacement was accepted' >&2
  exit 1
fi
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
original = (out / 'close-args.bin').read_bytes()
for field, offset, mask in [('width', 0, 1), ('destination', 1, 1), ('source', 1, 8)]:
    changed = bytearray(original)
    changed[offset] ^= mask
    (out / f'close-args-{field}.bin').write_bytes(changed)
PYNEG
for field in width destination source; do
  if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" mochi_mmap_open \
      "$out/close-args-$field.bin" --offset 320 --prefix > "$out/close-mutant.log" 2>&1; then
    echo "changed close argument $field was accepted" >&2
    exit 1
  fi
done
for invocation in 'success 322' 'stat 450' 'mmap 664' 'malloc 724'; do
  read -r stem offset <<< "$invocation"
  if python3 "$repo/tools/check_elf_rel32.py" "$out/close-$stem-call-mutant.so" mochi_mmap_open "$offset" close \
      "$out/rejected-close.bin" "$out/rejected-close.json" --call > "$out/close-call-mutant.log" 2>&1; then
    echo "changed $stem close CALL displacement was accepted" >&2
    exit 1
  fi
done
if python3 "$repo/tools/check_elf_rel32.py" "$out/mochi_mmap.so" mochi_mmap_open 322 free \
    "$out/rejected-close.bin" "$out/rejected-close.json" --call > "$out/close-target-mutant.log" 2>&1; then
  echo 'wrong close CALL target was accepted' >&2
  exit 1
fi
python3 - "$out" <<'PYNEG'
import sys
from pathlib import Path
out = Path(sys.argv[1])
for kind in ['ok', 'error']:
    original = (out / f'io-result-{kind}.bin').read_bytes()
    for field, offset, mask in [
        ('refcount', 2, 1), ('object-count', 8, 1), ('tag', 9, 1),
        ('payload-register', 12, 8), ('payload-offset', 13, 1),
        ('header-register', 16, 8), ('header-width', 14, 8),
    ]:
        changed = bytearray(original)
        changed[offset] ^= mask
        (out / f'io-result-{kind}-{field}.bin').write_bytes(changed)
PYNEG
for invocation in 'ok 414' 'error 493'; do
  read -r kind offset <<< "$invocation"
  for field in refcount object-count tag payload-register payload-offset header-register header-width; do
    if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mochi_mmap.so" mochi_mmap_open \
        "$out/io-result-$kind-$field.bin" --offset "$offset" --prefix > "$out/io-result-mutant.log" 2>&1; then
      echo "changed IO $kind $field was accepted" >&2
      exit 1
    fi
  done
done
bash "$PWD/check_mread.sh"
echo 'Lean proofs, axiom audit, ELF bytes, objdump ASTs, and mutation checks passed'
