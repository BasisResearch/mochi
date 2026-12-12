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

nice "$lake" build MochiMmap Kraken.X64.Parser.Basic > "$out/build.log" 2>&1 || {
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
    --large-prologue "$out/open-prologue-large.bin"
  for kind in load sub; do
    nice "$lake" env lean --run CrossCheck.lean "open_canary_$kind" "$out/canary-$kind.json"
  done
  epilogue_variant=$(< "$out/open-epilogue.variant")
  nice "$lake" env lean --run CrossCheck.lean "open_epilogue_$epilogue_variant" "$out/open-epilogue.json"
  prologue_variant=$(< "$out/open-prologue.variant")
  nice "$lake" env lean --run CrossCheck.lean "open_prologue_$prologue_variant" \
    "$out/open-prologue.json" "$out/open-prologue.bin"
  nice "$lake" env lean --run CrossCheck.lean init_rip_foreach "$out/open-init.json" "$out/open-init.bin"
  nice "$lake" env lean --run CrossCheck.lean init_rip_finalizer "$out/open-once.json" "$out/open-once.bin"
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
def mutate_reference(symbol, instruction_offset, output_name):
    elf = bytearray(image)
    address, _ = symbol_range(out / 'mochi_mmap.so', symbol)
    address += instruction_offset
    for index in range(header[10]):
        segment = struct.unpack_from('<IIQQQQQQ', elf, header[5] + index * header[9])
        kind, _, offset, start, _, length, _, _ = segment
        if kind == 1 and start <= address < start + length:
            elf[offset + address - start + 3] ^= 1
            break
    else:
        raise SystemExit('RIP-relative instruction has no file-backed segment')
    (out / output_name).write_bytes(elf)
mutate_reference('map_init', 8, 'init-rip-mutant.so')
mutate_reference('mochi_mmap_open', 6, 'open-init-mutant.so')
mutate_reference('mochi_mmap_open', 44, 'open-once-mutant.so')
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
echo 'Lean proofs, axiom audit, ELF bytes, objdump ASTs, and mutation checks passed'
