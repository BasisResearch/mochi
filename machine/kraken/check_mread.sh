#!/usr/bin/env bash
set -euo pipefail
invocation_dir=$PWD
cd "$(dirname "$0")"
if (( $# > 1 )); then
  echo 'usage: machine/kraken/check_mread.sh [READER_ELF]' >&2
  exit 2
fi
repo=$(cd ../.. && pwd)
lake=${KRAKEN_LAKE:-lake}
cc=${CC:-cc}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
export PYTHONDONTWRITEBYTECODE=1
if (( LEAN_NUM_THREADS > 8 )); then
  echo 'LEAN_NUM_THREADS must be at most 8' >&2
  exit 2
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/mochi-kraken-mread.XXXXXX")
trap 'rm -rf -- "$out"' EXIT

nice "$lake" build MochiMmap MochiMread Kraken.X64.Parser.Basic > "$out/build.log" 2>&1 || {
  cat "$out/build.log"
  exit 1
}
nice "$lake" env lean AxiomsMread.lean > "$out/axioms.log" 2>&1
cat "$out/axioms.log"
nice "$lake" env lean --run DumpBytes.lean "$out"
if (( $# == 1 )); then
  source_elf=$1
  [[ $source_elf == /* ]] || source_elf="$invocation_dir/$source_elf"
  cp -- "$source_elf" "$out/mread.elf"
else
  nice "$cc" -O2 -DMREAD_NOLIBC -nostdlib -static -fno-builtin \
    -fno-stack-protector -o "$out/mread.elf" "$repo/tools/mread/mread.c"
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread.elf" "$out/ReaderCertificate.lean"
nice "$lake" env lean "$out/ReaderCertificate.lean" > "$out/elf.log" 2>&1 || {
  cat "$out/elf.log"
  exit 1
}
python3 - "$out" "$repo/tools" <<'PY'
import re
import sys
from pathlib import Path

out = Path(sys.argv[1])
sys.path.insert(0, sys.argv[2])
from kraken_mread_certificate import REPORTS

generic = {
    'read_word_fetch_load', 'read_word_fetch_return', 'read_word_returns',
    'ofBytes_leNat', 'rdU64_bound', 'read_word_refines',
    'MappedBuffer.frame', 'MappedBuffer.read_word',
    'cell_part_fetch_0', 'cell_part_fetch_4', 'cell_part_fetch_8',
    'cell_part_fetch_32', 'cell_part_fetch_34', 'cell_part_short_returns',
    'reader_cell_eq', 'reader_cell_short', 'cell_part_short_refines',
    'read_word_frame_returns',
    'cell_part_fetch_10', 'cell_part_fetch_18', 'cell_part_fetch_22',
    'cell_part_fetch_25', 'cell_part_fetch_27', 'cell_part_fetch_30', 'cell_index_address',
    'cell_position_no_wrap', 'cell_size_sub_no_wrap', 'cell_part_forward_guard',
    'reader_cell_past_end', 'reader_cell_in_bounds',
    'cell_part_long_bad_returns', 'cell_part_long_good_returns',
    'cell_part_long_good_frame_returns', 'cell_part_valid_returns',
    'MappedBuffer.load_word', 'cell_part_valid_refines', 'cell_part_past_returns',
    'cell_part_past_refines', 'cell_part_refines',
    'reader_memcpy_fetch_0', 'reader_memcpy_fetch_4', 'reader_memcpy_fetch_7',
    'reader_memcpy_fetch_9', 'reader_memcpy_fetch_11', 'reader_memcpy_fetch_16',
    'reader_memcpy_fetch_20', 'reader_memcpy_fetch_23', 'reader_memcpy_fetch_27',
    'reader_memcpy_fetch_30', 'reader_memcpy_fetch_32', 'reader_memcpy_fetch_35',
    'reader_memcpy_empty_returns', 'reader_memcpy_iteration', 'reader_memcpy_loop',
    'reader_memcpy_nonempty_returns', 'reader_memcpy_returns',
}
fill_generic = {
    'fill_vector_store_eq', 'clear_upper_register', 'clear_upper_low',
    'clear_upper_high', 'clear_upper_high_bank', 'fill_move_dword_byte',
    'replicate_byte_chunk', 'fill_broadcast_byte', 'fill_move_decodes',
    'fill_broadcast_decodes', 'fill_store_rdi_decodes', 'fill_store_rdx_decodes',
    'fill_store_previous_decodes', 'fill_clear_decodes', 'fill_move_reject_length',
    'fill_broadcast_reject_reserved', 'fill_store_reject_register', 'fill_clear_reject_reserved',
    'step_fill_scalar', 'step_fill_vector', 'fill_fetchAux_of_bytes',
    'fill_fetch_of_loaded_at', 'reader_memset_vector_fetch_33', 'reader_memset_vector_fetch_44',
    'reader_memset_vector_fetch_61', 'reader_memset_vector_fetch_80', 'reader_memset_vector_fetch_88',
    'reader_memset_vector_fetch_103', 'reader_memset_vector_fetch_202', 'decode_fill_scalar_existing',
    'step_fill_using_existing', 'step_fill_using_scalar', 'fill_not_decodes',
    'fill_not_reject_reserved', 'reader_memset_scalar_fetch_0', 'reader_memset_scalar_fetch_4',
    'reader_memset_scalar_fetch_7', 'reader_memset_scalar_fetch_16', 'reader_memset_scalar_fetch_20',
    'reader_memset_scalar_fetch_30', 'reader_memset_scalar_fetch_37', 'reader_memset_scalar_fetch_40',
    'reader_memset_scalar_fetch_49', 'reader_memset_scalar_fetch_53', 'reader_memset_scalar_fetch_57',
    'reader_memset_scalar_fetch_65', 'reader_memset_scalar_fetch_70', 'reader_memset_scalar_fetch_84',
    'reader_memset_scalar_fetch_93', 'reader_memset_scalar_fetch_98', 'reader_memset_scalar_fetch_106',
    'reader_memset_scalar_fetch_109', 'reader_memset_scalar_fetch_113', 'reader_memset_scalar_fetch_117',
    'reader_memset_scalar_fetch_120', 'reader_memset_scalar_fetch_123', 'reader_memset_scalar_fetch_128',
    'reader_memset_scalar_fetch_133', 'reader_memset_scalar_fetch_137', 'reader_memset_scalar_fetch_141',
    'reader_memset_scalar_fetch_146', 'reader_memset_scalar_fetch_154', 'reader_memset_scalar_fetch_165',
    'reader_memset_scalar_fetch_176', 'reader_memset_scalar_fetch_180', 'reader_memset_scalar_fetch_185',
    'reader_memset_scalar_fetch_189', 'reader_memset_scalar_fetch_194', 'reader_memset_scalar_fetch_197',
    'reader_memset_scalar_fetch_198', 'reader_memset_scalar_fetch_10', 'reader_memset_scalar_fetch_24',
    'reader_memset_scalar_fetch_55', 'reader_memset_scalar_fetch_68', 'reader_memset_scalar_fetch_96',
    'reader_memset_scalar_fetch_101', 'reader_memset_scalar_fetch_126', 'reader_memset_scalar_fetch_131',
    'reader_memset_scalar_fetch_144', 'reader_memset_scalar_fetch_192', 'reader_memset_scalar_fetch_200',
    'reader_memset_scalar_fetch_205', 'fill_scalar_at', 'fill_tail_iteration',
    'fill_pair_load', 'fill_vector_at', 'fill_vector_iteration',
    'repeated_byte_value', 'ofBytes_nat_cast', 'repeated_byte_word',
    'repeated_byte_encoding', 'repeated_byte_store', 'repeated_byte_load',
    'fill_vector_pair_load', 'writable_word_of_bytes', 'fill_vector_window_load',
    'fill_tail_loop', 'fill_vector_loop', 'fill_nonempty_entry_with_decrement',
    'fill_nonempty_entry', 'fill_empty_runs', 'fill_short_prefix',
    'fill_return', 'fill_tail_first', 'fill_align_shift',
    'fill_align_value', 'fill_tail_remaining', 'fill_tail_parity',
    'fill_ymm0_set', 'fill_move_low_byte', 'fill_block_parity',
    'fill_and_one_value', 'fill_and_one_zero', 'fill_tail_parity_dispatch',
    'fill_tail_extra', 'fill_tail_nops', 'runsWith_fill_vector_step',
    'fill_vector_prefix', 'fill_leading_block', 'fill_vector_finish',
    'fill_byte_window_load', 'fill_tail_even', 'fill_tail_after_first',
    'fill_tail_all', 'fill_leading_window_load', 'fill_vector_all',
    'fill_return_owned', 'fill_tail_return', 'fill_long_return',
    'fill_nonempty_runs', 'reader_memset_runs',
}
generic.update(fill_generic)
reader_generic = {
    'rows_fetch_size', 'rows_fetch_width', 'rows_fetch_compare',
    'rows_fetch_short_branch', 'rows_fetch_short_zero', 'rows_fetch_short_return',
    'reader_rows_short', 'rows_short_spec', 'reader_rows_short_refines',
    'divide64_decodes', 'divide64_reject_group', 'divide64_reject_width',
    'divide64_reject_memory', 'divide64_low_dividend', 'divide64_quotient_value',
    'divide64_remainder_value', 'step_rows_scalar', 'step_rows_divide',
    'divide64_fetchAux_of_bytes', 'divide64_fetch_of_loaded_at', 'rows_fetch_divide',
    'fetchAuxWith_read_congr', 'rows_scalar_divide_rejected', 'ReaderScalarExecutor.rows',
    'ReaderScalarExecutor.reader', 'runsWith_reader_scalar_step', 'runsWith_rows_scalar_step',
    'rows_word_continue', 'rows_fetch_payload', 'rows_fetch_header_offset',
    'rows_fetch_capacity_shift', 'rows_fetch_capacity_subtract', 'rows_capacity_value',
    'rows_fetch_count_compare', 'rows_fetch_count_branch', 'rows_fetch_high_zero',
    'rows_fetch_quotient_return', 'rows_fetch_call', 'rows_valid_spec',
    'rows_fetch_damage_call', 'rows_damaged_spec', 'rows_prepare_long_exec',
    'rows_divide_continue_exec', 'rows_count_success_exec', 'rows_word_continue_encoded_exec',
    'rows_call_continue_exec', 'reader_rows_long_exec', 'reader_rows_short_runs_exec',
    'reader_rows_refines_exec', 'rows_count_damaged_exec', 'rows_damage_call_continue_exec',
    'rows_header_continue_exec', 'rows_bad_header_continue_exec', 'rows_bad_header_called_exec',
    'rows_prepare_long', 'rows_divide_continue', 'rows_count_success',
    'rows_word_continue_encoded', 'rows_call_continue', 'reader_rows_long',
    'reader_rows_short_runs', 'reader_rows_refines', 'rows_count_damaged',
    'rows_damage_call_continue', 'rows_header_continue', 'rows_bad_header_continue',
    'rows_bad_header_called', 'reader_rows_reader_refines', 'reader_memcpy_scalar_fetch_0',
    'reader_memcpy_scalar_fetch_4', 'reader_memcpy_scalar_fetch_9', 'reader_memcpy_scalar_fetch_11',
    'reader_memcpy_scalar_fetch_16', 'reader_memcpy_scalar_fetch_20', 'reader_memcpy_scalar_fetch_23',
    'reader_memcpy_scalar_fetch_27', 'reader_memcpy_scalar_fetch_32', 'reader_memcpy_scalar_fetch_35',
    'reader_memcpy_scalar_fetch_7', 'reader_memcpy_scalar_fetch_30', 'reader_memcpy_empty_exec',
    'reader_memcpy_iteration_exec', 'reader_memcpy_loop_exec', 'reader_memcpy_nonempty_exec',
    'reader_memcpy_runs_exec', 'scalar_reject_c4', 'scalar_reject_c5',
    'divide_reject_c4', 'divide_reject_c5', 'scalar_fetch_reject_head',
    'divide_fetch_reject_head', 'scalar_fetch_reject_vex', 'divide_fetch_reject_vex',
    'stepReader_vex', 'runsWith_engine_refinement', 'stepReader_extends_rows',
    'stepReader_extends_fill', 'reader_memset_reader_runs',
}
generic.update(reader_generic)
generic.update({'reader_word_frame_exec', 'reader_word_refines_exec', 'reader_word_returns_exec'})
generic.update({
    'reader_cell_scalar_fetch_0',
    'reader_cell_scalar_fetch_4',
    'reader_cell_scalar_fetch_32',
    'reader_cell_scalar_fetch_34',
    'reader_cell_scalar_fetch_8',
    'reader_cell_scalar_fetch_10',
    'reader_cell_scalar_fetch_18',
    'reader_cell_scalar_fetch_22',
    'reader_cell_scalar_fetch_25',
    'reader_cell_scalar_fetch_27',
    'reader_cell_scalar_fetch_30',
    'cell_part_short_returns_exec',
    'cell_part_short_refines_exec',
    'cell_part_long_bad_returns_exec',
    'cell_part_long_good_returns_exec',
    'cell_part_long_good_frame_returns_exec',
    'cell_part_valid_returns_exec',
    'cell_part_valid_refines_exec',
    'cell_part_past_returns_exec',
    'cell_part_past_refines_exec',
    'cell_part_refines_exec',
    'need_count_fetch_0',
    'need_count_fetch_4',
    'need_count_fetch_8',
    'need_count_fetch_10',
    'need_count_fetch_13',
    'need_count_fetch_18',
    'need_count_fetch_22',
    'need_count_fetch_26',
    'need_count_fetch_31',
    'need_count_fetch_34',
    'need_count_fetch_36',
    'need_count_fetch_37',
    'need_count_prepare_exec',
    'need_count_call_exec',
    'need_count_header_exec',
    'need_count_damaged_exec',
    'need_count_damage_call_exec',
    'need_count_bad_header_exec',
    'need_count_bad_called_exec',
    'need_count_short_exec',
    'need_count_success_exec',
    'need_count_long_exec',
    'need_count_refines_exec',
})
generic.update({
    'parser_scalar_existing',
    'parser_extra_multiply',
    'parser_extra_byte_sign_extend',
    'parser_extra_word_sign_extend',
    'parser_instruction_count',
    'decimal_magic_quotient',
    'decimal_next_bound',
    'decimal_guard_iff',
    'decimal_machine_high_shift',
    'parser_ascii_guard',
    'parser_ascii_msb',
    'parser_ascii_signed_byte',
    'parser_digit_complement',
    'parser_ascii_subtract',
    'parser_ascii_digit_signed',
    'parser_fetch_multiply',
    'parser_fetch_quotient_shift',
    'parser_fetch_at_0',
    'parser_fetch_at_3',
    'parser_fetch_at_6',
    'parser_fetch_at_8',
    'parser_fetch_at_12',
    'parser_fetch_at_24',
    'parser_fetch_at_32',
    'parser_fetch_at_35',
    'parser_fetch_at_38',
    'parser_fetch_at_41',
    'parser_fetch_at_44',
    'parser_fetch_at_47',
    'parser_fetch_at_57',
    'parser_fetch_at_62',
    'parser_fetch_at_66',
    'parser_fetch_at_70',
    'parser_fetch_at_74',
    'parser_fetch_at_77',
    'parser_fetch_at_81',
    'parser_fetch_at_84',
    'parser_fetch_at_89',
    'parser_fetch_at_91',
    'parser_fetch_at_92',
    'parser_fetch_at_95',
    'parser_fetch_at_100',
    'parser_fetch_at_10',
    'parser_fetch_at_22',
    'parser_fetch_at_60',
    'parser_fetch_at_79',
    'parser_fetch_at_87',
    'parser_multiply_continue',
    'parser_multiply_shift',
    'parser_digit_prepare',
    'parser_digit_limit',
    'parser_zero_returns',
    'parser_zero_frame_returns',
    'parser_limit_reject',
    'parser_times_five_address',
    'parser_digit_sum_address',
    'parser_decimal_word',
    'parser_next_byte',
    'parser_limit_continue',
    'parser_digit_accept',
    'parser_store_return',
    'parser_character_prepare',
    'parser_character_compare',
    'parser_wrapped_ascii',
    'parser_character_branch',
    'parser_nonempty_entry',
    'parser_frame_trans',
    'parser_fold_le',
    'parser_low_byte',
    'parser_tail_boundary',
    'parser_digits_loop',
    'reader_parse_digits',
    'parser_digit_reject',
    'parser_nonzero_boundary',
    'parser_failure_loop',
    'decimalParse_some',
    'reader_parse_failure',
    'reader_parse_complete',
})
generic = {'Mochi.Machine.Mread.' + name for name in generic}
generic.add('Mochi.Compat.string_trim_eq')
artifact = {'Mochi.Machine.Mread.Artifact.' + name for name in REPORTS}
line_generic = {
    'reader_line_instruction_count',
    'reader_line_fetch_0',
    'reader_line_fetch_3',
    'reader_line_fetch_6',
    'reader_line_fetch_9',
    'reader_line_fetch_11',
    'reader_line_fetch_18',
    'reader_line_fetch_23',
    'reader_line_fetch_30',
    'reader_line_fetch_34',
    'reader_line_fetch_36',
    'reader_line_fetch_40',
    'reader_line_fetch_43',
    'reader_line_fetch_45',
    'reader_line_fetch_52',
    'reader_line_fetch_57',
    'reader_line_fetch_59',
    'reader_line_fetch_64',
    'reader_line_fetch_69',
    'reader_line_fetch_71',
    'reader_line_fetch_81',
    'reader_line_fetch_84',
    'reader_line_fetch_86',
    'reader_line_fetch_89',
    'reader_line_fetch_93',
    'reader_line_fetch_103',
    'reader_line_fetch_106',
    'reader_line_fetch_108',
    'reader_line_fetch_110',
    'reader_line_fetch_113',
    'reader_line_fetch_116',
    'reader_line_fetch_118',
    'reader_line_fetch_119',
    'reader_line_fetch_128',
    'reader_line_fetch_135',
    'reader_line_fetch_139',
    'reader_line_fetch_141',
    'reader_line_fetch_149',
    'reader_line_fetch_153',
    'reader_line_fetch_156',
    'reader_line_fetch_158',
    'reader_line_fetch_161',
    'reader_line_fetch_168',
    'reader_line_fetch_173',
    'reader_line_fetch_175',
    'reader_line_fetch_176',
    'reader_line_fetch_184',
    'reader_line_fetch_189',
    'reader_line_compare_exec',
    'reader_line_compare_return_exec',
    'reader_line_store_end_exec',
    'reader_line_store_start_exec',
    'reader_line_store_zero_exec',
    'reader_line_call_52_exec',
    'reader_line_call_168_exec',
    'reader_line_call_189_exec',
    'reader_line_global_23_exec',
    'reader_line_global_45_exec',
    'reader_line_global_128_exec',
    'reader_line_global_161_exec',
    'reader_line_finish_exec',
    'reader_line_entry_exec',
    'reader_line_end_short_exec',
    'reader_line_end_capacity_exec',
    'reader_line_valid_spec',
    'reader_line_damaged_spec',
    'reader_line_zero_offset_exec',
    'reader_line_end_zero_exec',
    'reader_line_word_offset_exec',
    'reader_line_jump_57_exec',
    'reader_line_jump_173_exec',
    'reader_line_jump_184_exec',
    'reader_line_end_index_address',
    'reader_line_start_index_address',
    'reader_line_end_index_exec',
    'reader_line_start_index_exec',
    'reader_line_scaled_address',
    'reader_line_end_offset_exec',
    'reader_line_start_short_exec',
    'reader_line_start_capacity_exec',
    'reader_line_end_index_nat',
    'reader_line_start_index_nat',
    'reader_line_caller_bound',
    'reader_line_word_52_exec',
    'reader_line_word_168_exec',
    'reader_line_end_read_exec',
    'reader_line_start_read_exec',
    'reader_line_return_of_word',
    'reader_line_read_memory_frame',
    'reader_line_end_finish_exec',
    'reader_line_cell_bound',
    'reader_line_cell_read_value',
    'reader_line_end_prepare_exec',
    'reader_line_zero_exec',
    'reader_line_zero_refines_exec',
    'reader_line_start_entry_exec',
    'reader_line_spill_readable',
    'reader_line_nonzero_exec',
    'reader_line_nonzero_refines_exec',
    'reader_line_refines_exec',
}
generic.update("Mochi.Machine.Mread." + name for name in line_generic)
syscall_generic = {
    'Mochi.Machine.Mread.Syscall.decode_exact',
    'Mochi.Machine.Mread.Syscall.decode_consumption',
    'Mochi.Machine.Mread.Syscall.fetch_exact',
    'Mochi.Machine.Mread.Syscall.fetch_missing_first',
    'Mochi.Machine.Mread.Syscall.fetch_missing_second',
    'Mochi.Machine.Mread.Syscall.fetch_current',
    'Mochi.Machine.Mread.Syscall.entry_saves',
    'Mochi.Machine.Mread.Syscall.entry_frame',
    'Mochi.Machine.Mread.Syscall.entry_register_frame',
    'Mochi.Machine.Mread.Syscall.fetch_sound',
    'Mochi.Machine.Mread.Syscall.saved_rf_clear',
    'Mochi.Machine.Mread.Syscall.saved_projection',
    'Mochi.Machine.Mread.Syscall.saved_when_rf_clear',
    'Mochi.Machine.Mread.Syscall.next_nonwrapping',
    'Mochi.Machine.Mread.Syscall.flush_syscall_fetch_43',
    'Mochi.Machine.Mread.Syscall.flush_syscall_fetch_65',
    'Mochi.Machine.Mread.Syscall.return_range',
    'Mochi.Machine.Mread.Syscall.finish_values',
    'Mochi.Machine.Mread.Syscall.finish_register_frame',
    'Mochi.Machine.Mread.Syscall.return_frame',
    'Mochi.Machine.Mread.Syscall.return_signed',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_0',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_7',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_10',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_12',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_19',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_24',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_26',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_32',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_35',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_38',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_40',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_45',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_48',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_50',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_52',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_57',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_62',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_67',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_69',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_72',
    'Mochi.Machine.Mread.Syscall.flush_scalar_fetch_83',
    'Mochi.Machine.Mread.Syscall.flush_entry_exec',
    'Mochi.Machine.Mread.Syscall.flush_pointer_exec',
    'Mochi.Machine.Mread.Syscall.flush_write_prepare_exec',
    'Mochi.Machine.Mread.Syscall.flush_exit_prepare_exec',
    'Mochi.Machine.Mread.Syscall.flush_clear_exec',
    'Mochi.Machine.Mread.Syscall.flush_return_exec',
    'Mochi.Machine.Mread.Syscall.flush_finish_exec',
    'Mochi.Machine.Mread.Syscall.flush_empty_exec',
    'Mochi.Machine.Mread.Syscall.flags_for_status_projection',
    'Mochi.Machine.Mread.Syscall.flags_for_status_rf_clear',
    'Mochi.Machine.Mread.Syscall.syscall_input_admitted',
    'Mochi.Machine.Mread.Syscall.emit_stdout_spec',
    'Mochi.Machine.Mread.Syscall.emit_stderr_frame',
    'Mochi.Machine.Mread.Syscall.linux_output_return_frame',
    'Mochi.Machine.Mread.Syscall.linux_output_exit',
    'Mochi.Machine.Mread.Syscall.linux_output_number',
    'Mochi.Machine.Mread.Syscall.linux_output_write_available',
    'Mochi.Machine.Mread.Syscall.linux_output_exit_available',
    'Mochi.Machine.Mread.Syscall.flush_response_exec',
    'Mochi.Machine.Mread.Syscall.flush_retry_exec',
    'Mochi.Machine.Mread.Syscall.kernel_cpu_scalar',
    'Mochi.Machine.Mread.Syscall.kernel_cpu_divide',
    'Mochi.Machine.Mread.Syscall.kernel_scalar_executor',
    'Mochi.Machine.Mread.Syscall.kernel_cpu_pure',
    'Mochi.Machine.Mread.Syscall.kernel_cpu_syscall',
    'Mochi.Machine.Mread.Syscall.divide64_fetch_read_congr',
    'Mochi.Machine.Mread.Syscall.flush_scalar_rejected_43',
    'Mochi.Machine.Mread.Syscall.flush_divide_rejected_43',
    'Mochi.Machine.Mread.Syscall.kernel_cpu_flush_43',
    'Mochi.Machine.Mread.Syscall.flush_scalar_rejected_65',
    'Mochi.Machine.Mread.Syscall.flush_divide_rejected_65',
    'Mochi.Machine.Mread.Syscall.kernel_cpu_flush_65',
    'Mochi.Machine.Mread.Syscall.output_machine_halted',
    'Mochi.Machine.Mread.Syscall.runsWith_output_world',
    'Mochi.Machine.Mread.Syscall.flush_empty_world',
    'Mochi.Machine.Mread.Syscall.output_admission',
    'Mochi.Machine.Mread.Syscall.output_write_step',
    'Mochi.Machine.Mread.Syscall.output_exit_three_step',
    'Mochi.Machine.Mread.Syscall.relative_pc_ne',
    'Mochi.Machine.Mread.Syscall.flush_exit_world',
    'Mochi.Machine.Mread.Syscall.flush_number_exec',
    'Mochi.Machine.Mread.Syscall.flush_remaining_progress',
    'Mochi.Machine.Mread.Syscall.flush_pointer_advance',
    'Mochi.Machine.Mread.Syscall.bytesAt_unique',
    'Mochi.Machine.Mread.Syscall.flush_chunk_prefix',
    'Mochi.Machine.Mread.Syscall.flush_trace_append',
    'Mochi.Machine.Mread.Syscall.flush_bad_response_world',
    'Mochi.Machine.Mread.Syscall.emit_empty',
    'Mochi.Machine.Mread.Syscall.linux_output_good_reply',
    'Mochi.Machine.Mread.Syscall.linux_output_bad_reply',
    'Mochi.Machine.Mread.Syscall.output_machine_witness',
    'Mochi.Machine.Mread.Syscall.output_eventually_witness',
    'Mochi.Machine.Mread.Syscall.flush_partial_response_exec',
    'Mochi.Machine.Mread.Syscall.flush_final_response_exec',
    'Mochi.Machine.Mread.Syscall.flush_nonempty_entry_exec',
    'Mochi.Machine.Mread.Syscall.syscall_word_frame',
    'Mochi.Machine.Mread.Syscall.flush_return_frame',
    'Mochi.Machine.Mread.Syscall.FlushLoop.code',
    'Mochi.Machine.Mread.Syscall.FlushResources.failure',
    'Mochi.Machine.Mread.Syscall.FlushResources.finish',
    'Mochi.Machine.Mread.Syscall.flush_loop_world',
    'Mochi.Machine.Mread.Syscall.flush_complete_world',
    'Mochi.Machine.Mread.Syscall.flush_complete_witness',
    'Mochi.Machine.Mread.Syscall.flush_complete_safe',
    'Mochi.Machine.Mread.Syscall.flush_put_spec',
    'Mochi.Machine.Mread.Syscall.flush_result_refines',
}
generic.update(syscall_generic)
generic.update({
    'Mochi.Machine.Mread.Syscall.syscall_scalar_decode_none',
    'Mochi.Machine.Mread.Syscall.syscall_divide_decode_none',
    'Mochi.Machine.Mread.Syscall.syscall_scalar_aux_none',
    'Mochi.Machine.Mread.Syscall.syscall_divide_aux_none',
    'Mochi.Machine.Mread.Syscall.syscall_scalar_fetch_none',
    'Mochi.Machine.Mread.Syscall.syscall_divide_fetch_none',
    'Mochi.Machine.Mread.Syscall.kernel_cpu_current_syscall',
    'Mochi.Machine.Mread.Syscall.output_write_step_at',
    'Mochi.Machine.Mread.Syscall.output_exit_step_at',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_0',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_7',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_10',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_17',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_19',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_23',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_30',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_34',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_41',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_42',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_48',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_55',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_60',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_63',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_64',
    'Mochi.Machine.Mread.Syscall.put_char_syscall_67',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_69',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_72',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_74',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_77',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_80',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_82',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_87',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_91',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_98',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_99',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_101',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_106',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_111',
    'Mochi.Machine.Mread.Syscall.put_char_syscall_114',
    'Mochi.Machine.Mread.Syscall.put_char_fetch_116',
    'Mochi.Machine.Mread.Syscall.put_char_entry_exec',
    'Mochi.Machine.Mread.Syscall.put_char_increment_exec',
    'Mochi.Machine.Mread.Syscall.put_char_pointer_exec',
    'Mochi.Machine.Mread.Syscall.put_char_store_exec',
    'Mochi.Machine.Mread.Syscall.put_char_count_exec',
    'Mochi.Machine.Mread.Syscall.put_char_return_exec',
    'Mochi.Machine.Mread.Syscall.put_char_short_tail_exec',
    'Mochi.Machine.Mread.Syscall.put_char_argument_byte',
    'Mochi.Machine.Mread.Syscall.put_char_short_exec',
    'Mochi.Machine.Mread.Syscall.put_char_counter_disjoint',
    'Mochi.Machine.Mread.Syscall.put_char_prefix_byte',
    'Mochi.Machine.Mread.Syscall.put_char_last_byte',
    'Mochi.Machine.Mread.Syscall.put_char_count_word',
    'Mochi.Machine.Mread.Syscall.put_char_append_bytes',
    'Mochi.Machine.Mread.Syscall.put_char_append_array',
    'Mochi.Machine.Mread.Syscall.put_char_return_frame',
    'Mochi.Machine.Mread.Syscall.put_char_buffered_spec',
    'Mochi.Machine.Mread.Syscall.put_char_short_world',
    'Mochi.Machine.Mread.Syscall.put_char_response_exec',
    'Mochi.Machine.Mread.Syscall.put_char_retry_exec',
    'Mochi.Machine.Mread.Syscall.put_char_number_exec',
    'Mochi.Machine.Mread.Syscall.put_char_full_write_prepare_exec',
    'Mochi.Machine.Mread.Syscall.put_char_full_pointer_exec',
    'Mochi.Machine.Mread.Syscall.put_char_exit_prepare_exec',
    'Mochi.Machine.Mread.Syscall.put_char_syscall_fetch_67',
    'Mochi.Machine.Mread.Syscall.put_char_syscall_fetch_114',
    'Mochi.Machine.Mread.Syscall.put_char_exit_world',
    'Mochi.Machine.Mread.Syscall.put_char_bad_response_world',
    'Mochi.Machine.Mread.Syscall.put_char_full_finish_exec',
    'Mochi.Machine.Mread.Syscall.put_char_partial_response_exec',
    'Mochi.Machine.Mread.Syscall.put_char_final_response_exec',
    'Mochi.Machine.Mread.Syscall.PutCharFullResources.failure',
    'Mochi.Machine.Mread.Syscall.PutCharFullResources.finish',
    'Mochi.Machine.Mread.Syscall.put_char_loop_world',
    'Mochi.Machine.Mread.Syscall.put_char_full_entry_exec',
    'Mochi.Machine.Mread.Syscall.put_char_full_world',
    'Mochi.Machine.Mread.Syscall.put_char_complete_world',
    'Mochi.Machine.Mread.Syscall.put_char_complete_safe',
    'Mochi.Machine.Mread.Syscall.put_char_complete_witness',
    'Mochi.Machine.Mread.Syscall.put_char_result_refines',
    'Mochi.Machine.Mread.Syscall.put_char_result_frame',
})
generic.update({
    'Mochi.Machine.Mread.Syscall.scalar_fallback_cpu_refines',
    'Mochi.Machine.Mread.Syscall.scalar_fallback_runs',
    'Mochi.Machine.Mread.Syscall.scalar_fallback_world_refines',
    'Mochi.Machine.Mread.Syscall.scalar_output_step_refines',
    'Mochi.Machine.Mread.Syscall.scalar_output_eventually',
    'Mochi.Machine.Mread.string_scalar_existing',
    'Mochi.Machine.Mread.string_test_r9',
    'Mochi.Machine.Mread.put_string_fetch_0',
    'Mochi.Machine.Mread.put_string_fetch_4',
    'Mochi.Machine.Mread.put_string_fetch_7',
    'Mochi.Machine.Mread.put_string_fetch_10',
    'Mochi.Machine.Mread.put_string_fetch_12',
    'Mochi.Machine.Mread.put_string_fetch_19',
    'Mochi.Machine.Mread.put_string_fetch_26',
    'Mochi.Machine.Mread.put_string_fetch_31',
    'Mochi.Machine.Mread.put_string_fetch_33',
    'Mochi.Machine.Mread.put_string_fetch_37',
    'Mochi.Machine.Mread.put_string_fetch_48',
    'Mochi.Machine.Mread.put_string_fetch_51',
    'Mochi.Machine.Mread.put_string_fetch_55',
    'Mochi.Machine.Mread.put_string_fetch_59',
    'Mochi.Machine.Mread.put_string_fetch_63',
    'Mochi.Machine.Mread.put_string_fetch_67',
    'Mochi.Machine.Mread.put_string_fetch_74',
    'Mochi.Machine.Mread.put_string_fetch_77',
    'Mochi.Machine.Mread.put_string_fetch_79',
    'Mochi.Machine.Mread.put_string_fetch_86',
    'Mochi.Machine.Mread.put_string_fetch_88',
    'Mochi.Machine.Mread.put_string_fetch_95',
    'Mochi.Machine.Mread.put_string_fetch_96',
    'Mochi.Machine.Mread.put_string_syscall_fetch_99',
    'Mochi.Machine.Mread.put_string_fetch_101',
    'Mochi.Machine.Mread.put_string_fetch_104',
    'Mochi.Machine.Mread.put_string_fetch_106',
    'Mochi.Machine.Mread.put_string_fetch_109',
    'Mochi.Machine.Mread.put_string_fetch_112',
    'Mochi.Machine.Mread.put_string_fetch_114',
    'Mochi.Machine.Mread.put_string_fetch_116',
    'Mochi.Machine.Mread.put_string_fetch_121',
    'Mochi.Machine.Mread.put_string_fetch_123',
    'Mochi.Machine.Mread.put_string_fetch_128',
    'Mochi.Machine.Mread.put_string_fetch_129',
    'Mochi.Machine.Mread.put_string_fetch_131',
    'Mochi.Machine.Mread.put_string_fetch_136',
    'Mochi.Machine.Mread.put_string_fetch_141',
    'Mochi.Machine.Mread.put_string_syscall_fetch_144',
    'Mochi.Machine.Mread.put_string_fetch_146',
    'Mochi.Machine.Mread.put_string_scalar_rejected_7',
    'Mochi.Machine.Mread.put_string_divide_rejected_7',
    'Mochi.Machine.Mread.put_string_fallback_test_7',
    'Mochi.Machine.Mread.put_string_scalar_rejected_74',
    'Mochi.Machine.Mread.put_string_divide_rejected_74',
    'Mochi.Machine.Mread.put_string_fallback_test_74',
    'Mochi.Machine.Mread.Syscall.scalar_fallback_decoded_step',
    'Mochi.Machine.Mread.Syscall.scalar_output_flush_complete',
    'Mochi.Machine.Mread.Syscall.scalar_output_put_char_complete',
    'Mochi.Machine.Mread.put_string_test_exec',
    'Mochi.Machine.Mread.put_string_entry_exec',
    'Mochi.Machine.Mread.put_string_empty_exec',
    'Mochi.Machine.Mread.Syscall.runsWith_scalar_output_world',
    'Mochi.Machine.Mread.put_string_empty_world',
    'Mochi.Machine.Mread.put_string_nonempty_prefix_exec',
    'Mochi.Machine.Mread.put_string_prepare_exec',
    'Mochi.Machine.Mread.Syscall.scalar_fallback_cpu_scalar',
    'Mochi.Machine.Mread.Syscall.scalar_fallback_cpu_divide',
    'Mochi.Machine.Mread.Syscall.scalar_fallback_executor',
    'Mochi.Machine.Mread.put_string_nonempty_entry_exec',
    'Mochi.Machine.Mread.put_string_capacity_exec',
    'Mochi.Machine.Mread.put_string_advance_exec',
    'Mochi.Machine.Mread.put_string_store_exec',
    'Mochi.Machine.Mread.put_string_next_exec',
    'Mochi.Machine.Mread.put_string_count_exec',
    'Mochi.Machine.Mread.put_string_tail_branch_exec',
    'Mochi.Machine.Mread.put_string_return_exec',
    'Mochi.Machine.Mread.put_string_write_pointer_exec',
    'Mochi.Machine.Mread.put_string_write_number_exec',
    'Mochi.Machine.Mread.put_string_exit_prepare_exec',
    'Mochi.Machine.Mread.put_string_buffer_address',
    'Mochi.Machine.Mread.put_string_count_address',
    'Mochi.Machine.Mread.put_string_memory_eq',
    'Mochi.Machine.Mread.put_string_counter_disjoint',
    'Mochi.Machine.Mread.put_string_count_word',
    'Mochi.Machine.Mread.put_string_append_array',
    'Mochi.Machine.Mread.put_string_memory_frame',
    'Mochi.Machine.Mread.put_string_commit_exec',
    'Mochi.Machine.Mread.put_string_insert_exec',
    'Mochi.Machine.Mread.put_string_response_exec',
    'Mochi.Machine.Mread.put_string_retry_exec',
    'Mochi.Machine.Mread.put_string_number_exec',
    'Mochi.Machine.Mread.string_cpu_eq',
    'Mochi.Machine.Mread.string_machine_eq',
    'Mochi.Machine.Mread.string_scalar_executor',
    'Mochi.Machine.Mread.string_output_step',
    'Mochi.Machine.Mread.string_cpu_block_world',
    'Mochi.Machine.Mread.put_string_exit_world',
    'Mochi.Machine.Mread.put_string_bad_response_world',
    'Mochi.Machine.Mmap.runsWith_stop',
    'Mochi.Machine.Mread.put_string_reset_exec',
    'Mochi.Machine.Mread.put_string_source_advance_exec',
    'Mochi.Machine.Mread.put_string_flushed_insert_exec',
    'Mochi.Machine.Mread.put_string_partial_response_exec',
    'Mochi.Machine.Mread.put_string_final_response_exec',
    'Mochi.Machine.Mread.put_string_pointer_state_exec',
    'Mochi.Machine.Mread.put_string_full_write_prepare_exec',
    'Mochi.Machine.Mread.put_string_pointer_block',
    'Mochi.Machine.Mread.put_string_number_block',
    'Mochi.Machine.Mread.put_string_pointer_world',
    'Mochi.Machine.Mread.put_string_write_prepare_world',
    'Mochi.Machine.Mread.StringFlushResources.failure',
    'Mochi.Machine.Mread.StringFlushResources.finish',
    'Mochi.Machine.Mread.put_string_write_loop_world',
    'Mochi.Machine.Mread.put_string_full_buffer_world',
    'Mochi.Machine.Mread.put_string_buffer_mapped',
    'Mochi.Machine.Mread.put_string_mapped_slot',
    'Mochi.Machine.Mread.put_string_insert_world',
    'Mochi.Machine.Mread.put_string_flushed_insert_world',
    'Mochi.Machine.Mread.put_string_tail_world',
    'Mochi.Machine.Mread.put_string_return_world',
    'Mochi.Machine.Mread.StringFrame.refl',
    'Mochi.Machine.Mread.StringFrame.readOnly',
    'Mochi.Machine.Mread.StringFrame.inserted',
    'Mochi.Machine.Mread.put_string_source_head',
    'Mochi.Machine.Mread.put_string_source_tail',
    'Mochi.Machine.Mread.put_string_source_tail_owned',
    'Mochi.Machine.Mread.put_string_source_next',
    'Mochi.Machine.Mread.StringPending.readOnly',
    'Mochi.Machine.Mread.StringPending.inserted',
    'Mochi.Machine.Mread.put_string_capacity_world',
    'Mochi.Machine.Mread.StringResources.currentCode',
    'Mochi.Machine.Mread.StringResources.currentReturn',
    'Mochi.Machine.Mread.StringFrame.returned',
    'Mochi.Machine.Mread.put_string_pending_return_world',
    'Mochi.Machine.Mread.put_string_inserted_input',
    'Mochi.Machine.Mread.StringLoopInput.readOnly',
    'Mochi.Machine.Mread.put_string_capacity_input_world',
    'Mochi.Machine.Mread.put_string_tail_input_world',
    'Mochi.Machine.Mread.put_string_push_equation',
    'Mochi.Machine.Mread.put_string_failure_prefix',
    'Mochi.Machine.Mread.put_string_short_byte_world',
    'Mochi.Machine.Mread.StringFlushResources.failureReady',
    'Mochi.Machine.Mread.StringFlushResources.finishReady',
    'Mochi.Machine.Mread.StringFlushReady.original',
    'Mochi.Machine.Mread.put_string_write_loop_ready_world',
    'Mochi.Machine.Mread.put_string_full_buffer_ready_world',
    'Mochi.Machine.Mread.put_string_full_byte_world',
    'Mochi.Machine.Mread.put_string_byte_world',
    'Mochi.Machine.Mread.put_string_tail_loop_world',
    'Mochi.Machine.Mread.put_string_guard_loop_world',
    'Mochi.Machine.Mread.put_string_world',
    'Mochi.Machine.Mread.string_machine_witness',
    'Mochi.Machine.Mread.string_eventually_witness',
    'Mochi.Machine.Mread.put_string_complete_safe',
    'Mochi.Machine.Mread.put_string_complete_witness',
    'Mochi.Machine.Mread.put_string_result_refines',
    'Mochi.Machine.Mread.put_string_result_frame',
    'Mochi.Machine.Mread.put_string_result_refines_string',
})
generic.update({
    'Mochi.Machine.Mread.number_string_existing',
    'Mochi.Machine.Mread.number_push_rbx',
    'Mochi.Machine.Mread.number_pop_rbx',
    'Mochi.Machine.Mread.number_multiply_r9',
    'Mochi.Machine.Mread.put_number_fetch_0',
    'Mochi.Machine.Mread.put_number_fetch_10',
    'Mochi.Machine.Mread.put_number_fetch_11',
    'Mochi.Machine.Mread.put_number_fetch_13',
    'Mochi.Machine.Mread.put_number_fetch_18',
    'Mochi.Machine.Mread.put_number_fetch_25',
    'Mochi.Machine.Mread.put_number_fetch_36',
    'Mochi.Machine.Mread.put_number_fetch_47',
    'Mochi.Machine.Mread.put_number_fetch_58',
    'Mochi.Machine.Mread.put_number_fetch_69',
    'Mochi.Machine.Mread.put_number_fetch_80',
    'Mochi.Machine.Mread.put_number_fetch_83',
    'Mochi.Machine.Mread.put_number_fetch_87',
    'Mochi.Machine.Mread.put_number_fetch_90',
    'Mochi.Machine.Mread.put_number_fetch_93',
    'Mochi.Machine.Mread.put_number_fetch_97',
    'Mochi.Machine.Mread.put_number_fetch_101',
    'Mochi.Machine.Mread.put_number_fetch_104',
    'Mochi.Machine.Mread.put_number_fetch_107',
    'Mochi.Machine.Mread.put_number_fetch_109',
    'Mochi.Machine.Mread.put_number_fetch_112',
    'Mochi.Machine.Mread.put_number_fetch_115',
    'Mochi.Machine.Mread.put_number_fetch_119',
    'Mochi.Machine.Mread.put_number_fetch_122',
    'Mochi.Machine.Mread.put_number_fetch_125',
    'Mochi.Machine.Mread.put_number_fetch_129',
    'Mochi.Machine.Mread.put_number_fetch_131',
    'Mochi.Machine.Mread.put_number_fetch_138',
    'Mochi.Machine.Mread.put_number_fetch_143',
    'Mochi.Machine.Mread.put_number_fetch_148',
    'Mochi.Machine.Mread.put_number_fetch_155',
    'Mochi.Machine.Mread.put_number_fetch_159',
    'Mochi.Machine.Mread.put_number_fetch_166',
    'Mochi.Machine.Mread.put_number_fetch_168',
    'Mochi.Machine.Mread.put_number_fetch_171',
    'Mochi.Machine.Mread.put_number_fetch_175',
    'Mochi.Machine.Mread.put_number_fetch_179',
    'Mochi.Machine.Mread.put_number_fetch_183',
    'Mochi.Machine.Mread.put_number_fetch_190',
    'Mochi.Machine.Mread.put_number_fetch_193',
    'Mochi.Machine.Mread.put_number_fetch_195',
    'Mochi.Machine.Mread.put_number_fetch_196',
    'Mochi.Machine.Mread.put_number_fetch_197',
    'Mochi.Machine.Mread.put_number_fetch_200',
    'Mochi.Machine.Mread.put_number_fetch_207',
    'Mochi.Machine.Mread.put_number_fetch_212',
    'Mochi.Machine.Mread.put_number_fetch_213',
    'Mochi.Machine.Mread.put_number_fetch_224',
    'Mochi.Machine.Mread.put_number_syscall_227',
    'Mochi.Machine.Mread.put_number_fetch_229',
    'Mochi.Machine.Mread.put_number_fetch_232',
    'Mochi.Machine.Mread.put_number_fetch_234',
    'Mochi.Machine.Mread.put_number_fetch_237',
    'Mochi.Machine.Mread.put_number_fetch_240',
    'Mochi.Machine.Mread.put_number_fetch_242',
    'Mochi.Machine.Mread.put_number_fetch_244',
    'Mochi.Machine.Mread.put_number_fetch_249',
    'Mochi.Machine.Mread.put_number_fetch_251',
    'Mochi.Machine.Mread.put_number_fetch_253',
    'Mochi.Machine.Mread.put_number_fetch_258',
    'Mochi.Machine.Mread.put_number_fetch_263',
    'Mochi.Machine.Mread.put_number_syscall_266',
    'Mochi.Machine.Mread.put_number_fetch_268',
    'Mochi.Machine.Mread.put_number_scalar_rejected',
    'Mochi.Machine.Mread.put_number_divide_rejected',
    'Mochi.Machine.Mread.put_number_fallback',
    'Mochi.Machine.Mread.number_remainder_word',
    'Mochi.Machine.Mread.number_digits_bound',
    'Mochi.Machine.Mread.number_quotient_progress',
    'Mochi.Machine.Mread.number_ascii_digit_utf8',
    'Mochi.Machine.Mread.number_small_repr',
    'Mochi.Machine.Mread.number_large_repr',
    'Mochi.Machine.Mread.put_number_original_fetch_0',
    'Mochi.Machine.Mread.put_number_original_fetch_11',
    'Mochi.Machine.Mread.put_number_original_fetch_13',
    'Mochi.Machine.Mread.put_number_original_fetch_18',
    'Mochi.Machine.Mread.put_number_original_fetch_25',
    'Mochi.Machine.Mread.put_number_original_fetch_36',
    'Mochi.Machine.Mread.put_number_original_fetch_47',
    'Mochi.Machine.Mread.put_number_original_fetch_58',
    'Mochi.Machine.Mread.put_number_original_fetch_69',
    'Mochi.Machine.Mread.put_number_original_fetch_80',
    'Mochi.Machine.Mread.put_number_original_fetch_83',
    'Mochi.Machine.Mread.put_number_original_fetch_90',
    'Mochi.Machine.Mread.put_number_original_fetch_93',
    'Mochi.Machine.Mread.put_number_original_fetch_97',
    'Mochi.Machine.Mread.put_number_original_fetch_101',
    'Mochi.Machine.Mread.put_number_original_fetch_104',
    'Mochi.Machine.Mread.put_number_original_fetch_107',
    'Mochi.Machine.Mread.put_number_original_fetch_109',
    'Mochi.Machine.Mread.put_number_original_fetch_112',
    'Mochi.Machine.Mread.put_number_original_fetch_115',
    'Mochi.Machine.Mread.put_number_original_fetch_119',
    'Mochi.Machine.Mread.put_number_original_fetch_122',
    'Mochi.Machine.Mread.put_number_original_fetch_125',
    'Mochi.Machine.Mread.put_number_original_fetch_129',
    'Mochi.Machine.Mread.put_number_original_fetch_131',
    'Mochi.Machine.Mread.put_number_original_fetch_138',
    'Mochi.Machine.Mread.put_number_original_fetch_143',
    'Mochi.Machine.Mread.put_number_original_fetch_148',
    'Mochi.Machine.Mread.put_number_original_fetch_155',
    'Mochi.Machine.Mread.put_number_original_fetch_159',
    'Mochi.Machine.Mread.put_number_original_fetch_166',
    'Mochi.Machine.Mread.put_number_original_fetch_168',
    'Mochi.Machine.Mread.put_number_original_fetch_171',
    'Mochi.Machine.Mread.put_number_original_fetch_175',
    'Mochi.Machine.Mread.put_number_original_fetch_179',
    'Mochi.Machine.Mread.put_number_original_fetch_183',
    'Mochi.Machine.Mread.put_number_original_fetch_190',
    'Mochi.Machine.Mread.put_number_original_fetch_193',
    'Mochi.Machine.Mread.put_number_original_fetch_196',
    'Mochi.Machine.Mread.put_number_original_fetch_197',
    'Mochi.Machine.Mread.put_number_original_fetch_200',
    'Mochi.Machine.Mread.put_number_original_fetch_207',
    'Mochi.Machine.Mread.put_number_original_fetch_212',
    'Mochi.Machine.Mread.put_number_original_fetch_213',
    'Mochi.Machine.Mread.put_number_original_fetch_224',
    'Mochi.Machine.Mread.put_number_original_fetch_229',
    'Mochi.Machine.Mread.put_number_original_fetch_232',
    'Mochi.Machine.Mread.put_number_original_fetch_234',
    'Mochi.Machine.Mread.put_number_original_fetch_237',
    'Mochi.Machine.Mread.put_number_original_fetch_240',
    'Mochi.Machine.Mread.put_number_original_fetch_242',
    'Mochi.Machine.Mread.put_number_original_fetch_244',
    'Mochi.Machine.Mread.put_number_original_fetch_249',
    'Mochi.Machine.Mread.put_number_original_fetch_251',
    'Mochi.Machine.Mread.put_number_original_fetch_253',
    'Mochi.Machine.Mread.put_number_original_fetch_258',
    'Mochi.Machine.Mread.put_number_original_fetch_263',
    'Mochi.Machine.Mread.put_number_original_fetch_268',
    'Mochi.Machine.Mread.number_scalar_executor',
    'Mochi.Machine.Mread.put_number_extra_exec',
    'Mochi.Machine.Mread.number_output_step',
    'Mochi.Machine.Mread.number_cpu_block_world',
    'Mochi.Machine.Mread.put_number_multiply_exec',
    'Mochi.Machine.Mread.put_number_quotient_exec',
    'Mochi.Machine.Mread.number_times_five_address',
    'Mochi.Machine.Mread.put_number_times_five_exec',
    'Mochi.Machine.Mread.put_number_double_sub_exec',
    'Mochi.Machine.Mread.number_double_five',
    'Mochi.Machine.Mread.number_remainder_nat',
    'Mochi.Machine.Mread.number_ascii_word',
    'Mochi.Machine.Mread.number_ascii_byte_lift',
    'Mochi.Machine.Mread.put_number_digit_values_exec',
    'Mochi.Machine.Mread.number_repr_size',
    'Mochi.Machine.Mread.number_native_repr_size',
    'Mochi.Machine.Mread.put_number_digit_prefix_exec',
    'Mochi.Machine.Mread.put_number_remainder_exec',
    'Mochi.Machine.Mread.number_counter_move',
    'Mochi.Machine.Mread.number_counter_increment',
    'Mochi.Machine.Mread.number_native_remainder_bits',
    'Mochi.Machine.Mread.put_number_digit_compute_exec',
    'Mochi.Machine.Mread.put_number_digit_store_exec',
    'Mochi.Machine.Mread.put_number_digit_tail_exec',
    'Mochi.Machine.Mread.number_digit_stored_byte',
    'Mochi.Machine.Mread.number_digit_memory_frame',
    'Mochi.Machine.Mread.number_digit_append',
    'Mochi.Machine.Mread.number_digit_scratch_mapped',
    'Mochi.Machine.Mread.number_ascii_low_byte',
    'Mochi.Machine.Mread.put_number_digit_insert_exec',
    'Mochi.Machine.Mread.put_number_digit_exec',
    'Mochi.Machine.Mread.number_repr_positive',
    'Mochi.Machine.Mread.number_small_reverse',
    'Mochi.Machine.Mread.number_large_reverse',
    'Mochi.Machine.Mread.number_large_size',
    'Mochi.Machine.Mread.put_number_digit_world',
    'Mochi.Machine.Mread.NumberDigitStep.callerFrame',
    'Mochi.Machine.Mread.NumberGenInput.short',
    'Mochi.Machine.Mread.NumberGenInput.valueBound',
    'Mochi.Machine.Mread.NumberGenResources.currentCode',
    'Mochi.Machine.Mread.NumberGenInput.appendedBytes',
    'Mochi.Machine.Mread.NumberGenInput.nextCount',
    'Mochi.Machine.Mread.NumberGenInput.next',
    'Mochi.Machine.Mread.put_number_generate_world',
    'Mochi.Machine.Mread.put_number_nops_exec',
    'Mochi.Machine.Mread.put_number_prepare_exec',
    'Mochi.Machine.Mread.put_number_save_exec',
    'Mochi.Machine.Mread.put_number_response_exec',
    'Mochi.Machine.Mread.put_number_retry_exec',
    'Mochi.Machine.Mread.put_number_number_exec',
    'Mochi.Machine.Mread.put_number_reset_exec',
    'Mochi.Machine.Mread.put_number_partial_response_exec',
    'Mochi.Machine.Mread.put_number_final_response_exec',
    'Mochi.Machine.Mread.put_number_exit_prepare_exec',
    'Mochi.Machine.Mread.put_number_entry_exec',
    'Mochi.Machine.Mread.put_number_count_load_exec',
    'Mochi.Machine.Mread.put_number_source_pointer_exec',
    'Mochi.Machine.Mread.put_number_sentinel_exec',
    'Mochi.Machine.Mread.put_number_buffer_pointer_raw_exec',
    'Mochi.Machine.Mread.put_number_buffer_pointer_exec',
    'Mochi.Machine.Mread.put_number_buffer_address',
    'Mochi.Machine.Mread.put_number_count_address',
    'Mochi.Machine.Mread.put_number_memory_eq',
    'Mochi.Machine.Mread.put_number_counter_disjoint',
    'Mochi.Machine.Mread.put_number_count_word',
    'Mochi.Machine.Mread.put_number_append_array',
    'Mochi.Machine.Mread.put_number_memory_frame',
    'Mochi.Machine.Mread.number_reverse_source',
    'Mochi.Machine.Mread.number_reverse_head',
    'Mochi.Machine.Mread.number_reverse_tail',
    'Mochi.Machine.Mread.number_reverse_frame',
    'Mochi.Machine.Mread.number_reverse_tail_owned',
    'Mochi.Machine.Mread.put_number_advance_exec',
    'Mochi.Machine.Mread.put_number_store_exec',
    'Mochi.Machine.Mread.put_number_source_byte_exec',
    'Mochi.Machine.Mread.put_number_count_exec',
    'Mochi.Machine.Mread.put_number_capacity_exec',
    'Mochi.Machine.Mread.put_number_output_tail_exec',
    'Mochi.Machine.Mread.put_number_source_advance_exec',
    'Mochi.Machine.Mread.put_number_exit_world',
    'Mochi.Machine.Mread.put_number_bad_response_world',
    'Mochi.Machine.Mread.put_number_write_pointer_exec',
    'Mochi.Machine.Mread.put_number_pointer_state_exec',
    'Mochi.Machine.Mread.put_number_full_write_prepare_exec',
    'Mochi.Machine.Mread.NumberFlushResources.failure',
    'Mochi.Machine.Mread.NumberFlushResources.finish',
    'Mochi.Machine.Mread.put_number_write_loop_world',
    'Mochi.Machine.Mread.put_number_commit_exec',
    'Mochi.Machine.Mread.put_number_insert_exec',
    'Mochi.Machine.Mread.put_number_flushed_insert_exec',
    'Mochi.Machine.Mread.put_number_insert_world',
    'Mochi.Machine.Mread.put_number_flushed_insert_world',
    'Mochi.Machine.Mread.put_number_buffer_mapped',
    'Mochi.Machine.Mread.put_number_mapped_slot',
    'Mochi.Machine.Mread.NumberBufferCore.readOnly',
    'Mochi.Machine.Mread.NumberBufferInput.readOnly',
    'Mochi.Machine.Mread.NumberOutputResources.currentCode',
    'Mochi.Machine.Mread.NumberInserted.callerFrame',
    'Mochi.Machine.Mread.NumberBufferCore.inserted',
    'Mochi.Machine.Mread.put_number_output_setup_exec',
    'Mochi.Machine.Mread.NumberBufferInput.loaded',
    'Mochi.Machine.Mread.NumberBufferInput.sameRegisters',
    'Mochi.Machine.Mread.put_number_loaded_world',
    'Mochi.Machine.Mread.put_number_capacity_input_world',
    'Mochi.Machine.Mread.put_number_short_byte_world',
    'Mochi.Machine.Mread.put_number_write_prepare_world',
    'Mochi.Machine.Mread.put_number_full_buffer_world',
    'Mochi.Machine.Mread.put_number_full_byte_world',
    'Mochi.Machine.Mread.put_number_byte_world',
    'Mochi.Machine.Mread.NumberBufferCore.empty_iff',
    'Mochi.Machine.Mread.put_number_buffer_tail_world',
    'Mochi.Machine.Mread.put_number_output_tail_loop_world',
    'Mochi.Machine.Mread.put_number_output_loop_world',
    'Mochi.Machine.Mread.put_number_return_tail_exec',
    'Mochi.Machine.Mread.put_number_entry_world',
    'Mochi.Machine.Mread.NumberEntered.callerMemory',
    'Mochi.Machine.Mread.NumberEntered.scratchMapped',
    'Mochi.Machine.Mread.NumberEntered.bufferByte',
    'Mochi.Machine.Mread.NumberEntered.bufferMapped',
    'Mochi.Machine.Mread.NumberEntered.bufferBytes',
    'Mochi.Machine.Mread.NumberEntered.countWord',
    'Mochi.Machine.Mread.NumberEntered.savedWord',
    'Mochi.Machine.Mread.NumberEntered.generationResources',
    'Mochi.Machine.Mread.NumberEntered.generationInput',
    'Mochi.Machine.Mread.NumberGenerated.callerMemory',
    'Mochi.Machine.Mread.NumberGenerated.bufferByte',
    'Mochi.Machine.Mread.NumberGenerated.bufferMapped',
    'Mochi.Machine.Mread.NumberGenerated.bufferBytes',
    'Mochi.Machine.Mread.NumberGenerated.countWord',
    'Mochi.Machine.Mread.NumberGenerated.savedWord',
    'Mochi.Machine.Mread.NumberGenerated.returnWord',
    'Mochi.Machine.Mread.number_indexed_scratch',
    'Mochi.Machine.Mread.number_sentinel_successor',
    'Mochi.Machine.Mread.number_reverse_address',
    'Mochi.Machine.Mread.number_pending_word',
    'Mochi.Machine.Mread.NumberGenerated.scratchBase',
    'Mochi.Machine.Mread.put_number_output_start_world',
    'Mochi.Machine.Mread.NumberOutputStarted.sourcePointer',
    'Mochi.Machine.Mread.NumberOutputStarted.sourcePosition',
    'Mochi.Machine.Mread.NumberOutputStarted.sourceOwned',
    'Mochi.Machine.Mread.NumberOutputStarted.outputResources',
    'Mochi.Machine.Mread.NumberOutputStarted.outputInput',
    'Mochi.Machine.Mread.NumberBufferInput.originalStack',
    'Mochi.Machine.Mread.NumberBufferInput.callerMemory',
    'Mochi.Machine.Mread.NumberBufferInput.savedWord',
    'Mochi.Machine.Mread.NumberBufferInput.returnWord',
    'Mochi.Machine.Mread.put_number_return_frame',
    'Mochi.Machine.Mread.put_number_return_world',
    'Mochi.Machine.Mread.NumberOutputReady.finish',
    'Mochi.Machine.Mread.put_number_world',
    'Mochi.Machine.Mread.number_machine_witness',
    'Mochi.Machine.Mread.number_eventually_witness',
    'Mochi.Machine.Mread.put_number_complete_safe',
    'Mochi.Machine.Mread.put_number_complete_witness',
    'Mochi.Machine.Mread.put_number_result_refines',
    'Mochi.Machine.Mread.put_number_result_frame',
})
generic.update({
    'Mochi.Machine.Mread.span_reset_decodes',
    'Mochi.Machine.Mread.span_reset_reject_width',
    'Mochi.Machine.Mread.span_reset_reject_register',
    'Mochi.Machine.Mread.span_reset_reject_group',
    'Mochi.Machine.Mread.span_reset_reject_bit',
    'Mochi.Machine.Mread.span_reset_word_value',
    'Mochi.Machine.Mread.span_reset_effect',
    'Mochi.Machine.Mread.span_fetch_0',
    'Mochi.Machine.Mread.span_fetch_3',
    'Mochi.Machine.Mread.span_fetch_10',
    'Mochi.Machine.Mread.span_fetch_13',
    'Mochi.Machine.Mread.span_fetch_16',
    'Mochi.Machine.Mread.span_fetch_20',
    'Mochi.Machine.Mread.span_fetch_26',
    'Mochi.Machine.Mread.span_fetch_30',
    'Mochi.Machine.Mread.span_fetch_34',
    'Mochi.Machine.Mread.span_fetch_40',
    'Mochi.Machine.Mread.span_fetch_47',
    'Mochi.Machine.Mread.span_fetch_52',
    'Mochi.Machine.Mread.span_fetch_56',
    'Mochi.Machine.Mread.span_fetch_60',
    'Mochi.Machine.Mread.span_fetch_65',
    'Mochi.Machine.Mread.span_fetch_68',
    'Mochi.Machine.Mread.span_fetch_70',
    'Mochi.Machine.Mread.span_fetch_80',
    'Mochi.Machine.Mread.span_fetch_83',
    'Mochi.Machine.Mread.span_fetch_86',
    'Mochi.Machine.Mread.span_fetch_89',
    'Mochi.Machine.Mread.span_fetch_91',
    'Mochi.Machine.Mread.span_fetch_94',
    'Mochi.Machine.Mread.span_fetch_96',
    'Mochi.Machine.Mread.span_fetch_104',
    'Mochi.Machine.Mread.span_fetch_107',
    'Mochi.Machine.Mread.span_fetch_109',
    'Mochi.Machine.Mread.span_fetch_114',
    'Mochi.Machine.Mread.span_fetch_117',
    'Mochi.Machine.Mread.span_fetch_124',
    'Mochi.Machine.Mread.span_fetch_128',
    'Mochi.Machine.Mread.span_fetch_130',
    'Mochi.Machine.Mread.span_fetch_138',
    'Mochi.Machine.Mread.span_fetch_142',
    'Mochi.Machine.Mread.span_fetch_145',
    'Mochi.Machine.Mread.span_fetch_147',
    'Mochi.Machine.Mread.span_fetch_152',
    'Mochi.Machine.Mread.span_fetch_155',
    'Mochi.Machine.Mread.span_fetch_164',
    'Mochi.Machine.Mread.span_fetch_167',
    'Mochi.Machine.Mread.span_fetch_168',
    'Mochi.Machine.Mread.span_fetch_176',
    'Mochi.Machine.Mread.span_fetch_178',
    'Mochi.Machine.Mread.span_fetch_180',
    'Mochi.Machine.Mread.span_fetch_183',
    'Mochi.Machine.Mread.span_fetch_184',
    'Mochi.Machine.Mread.span_scalar_executor',
    'Mochi.Machine.Mread.span_reset_fetch',
    'Mochi.Machine.Mread.span_reset_scalar_rejected',
    'Mochi.Machine.Mread.span_reset_divide_rejected',
    'Mochi.Machine.Mread.span_reset_cpu',
    'Mochi.Machine.Mread.span_reset_exec',
    'Mochi.Machine.Mread.span_output_step',
    'Mochi.Machine.Mread.span_cpu_block_world',
    'Mochi.Machine.Mread.span_row_word_value',
    'Mochi.Machine.Mread.span_high_word_value',
    'Mochi.Machine.Mread.span_high_quotient_bound',
    'Mochi.Machine.Mread.span_high_bool',
    'Mochi.Machine.Mread.span_cell_windows',
    'Mochi.Machine.Mread.span_cell_addresses',
    'Mochi.Machine.Mread.span_escape_valid_spec',
    'Mochi.Machine.Mread.span_escape_count_error_spec',
    'Mochi.Machine.Mread.span_escape_row_error_spec',
    'Mochi.Machine.Mread.span_global_3_exec',
    'Mochi.Machine.Mread.span_global_40_exec',
    'Mochi.Machine.Mread.span_global_117_exec',
    'Mochi.Machine.Mread.span_entry_exec',
    'Mochi.Machine.Mread.span_small_16_exec',
    'Mochi.Machine.Mread.span_small_30_exec',
    'Mochi.Machine.Mread.span_remaining_26_exec',
    'Mochi.Machine.Mread.span_count_65_exec',
    'Mochi.Machine.Mread.span_count_86_exec',
    'Mochi.Machine.Mread.span_call_60_exec',
    'Mochi.Machine.Mread.span_call_109_exec',
    'Mochi.Machine.Mread.span_call_147_exec',
    'Mochi.Machine.Mread.span_call_184_exec',
    'Mochi.Machine.Mread.span_word_60_exec',
    'Mochi.Machine.Mread.span_word_109_exec',
    'Mochi.Machine.Mread.span_word_147_exec',
    'Mochi.Machine.Mread.span_header_args_exec',
    'Mochi.Machine.Mread.span_row_args_exec',
    'Mochi.Machine.Mread.span_store_114_exec',
    'Mochi.Machine.Mread.span_store_164_exec',
    'Mochi.Machine.Mread.span_store_180_exec',
    'Mochi.Machine.Mread.span_return_167_exec',
    'Mochi.Machine.Mread.span_return_183_exec',
    'Mochi.Machine.Mread.span_flag_shift_exec',
    'Mochi.Machine.Mread.span_reset_value_exec',
    'Mochi.Machine.Mread.span_flag_values_exec',
    'Mochi.Machine.Mread.span_first_offset_exec',
    'Mochi.Machine.Mread.span_first_guard_exec',
    'Mochi.Machine.Mread.span_small_124_exec',
    'Mochi.Machine.Mread.span_last_scaled_address',
    'Mochi.Machine.Mread.span_last_offset_exec',
    'Mochi.Machine.Mread.span_header_exec',
    'Mochi.Machine.Mread.span_finish_exec',
    'Mochi.Machine.Mread.span_first_read_exec',
    'Mochi.Machine.Mread.span_second_read_exec',
    'Mochi.Machine.Mread.span_cells_exec',
    'Mochi.Machine.Mread.span_return_of_word',
    'Mochi.Machine.Mread.span_valid_exec',
    'Mochi.Machine.Mread.span_high_native_bool',
    'Mochi.Machine.Mread.span_refines_exec',
    'Mochi.Machine.Mread.span_refines_safe',
    'Mochi.Machine.Mread.span_refines_witness',
})
generic.update({
    'Mochi.Machine.Mread.error_number_existing',
    'Mochi.Machine.Mread.error_status_sign_extend',
    'Mochi.Machine.Mread.die3_fetch_0',
    'Mochi.Machine.Mread.die3_fetch_2',
    'Mochi.Machine.Mread.die3_fetch_5',
    'Mochi.Machine.Mread.die3_fetch_8',
    'Mochi.Machine.Mread.die3_fetch_9',
    'Mochi.Machine.Mread.die3_fetch_11',
    'Mochi.Machine.Mread.die3_fetch_12',
    'Mochi.Machine.Mread.die3_fetch_15',
    'Mochi.Machine.Mread.die3_fetch_20',
    'Mochi.Machine.Mread.die3_fetch_23',
    'Mochi.Machine.Mread.die3_fetch_28',
    'Mochi.Machine.Mread.die3_fetch_31',
    'Mochi.Machine.Mread.die3_fetch_33',
    'Mochi.Machine.Mread.die3_fetch_36',
    'Mochi.Machine.Mread.die3_fetch_41',
    'Mochi.Machine.Mread.die3_fetch_44',
    'Mochi.Machine.Mread.die3_fetch_46',
    'Mochi.Machine.Mread.die3_fetch_49',
    'Mochi.Machine.Mread.die3_fetch_54',
    'Mochi.Machine.Mread.die3_fetch_59',
    'Mochi.Machine.Mread.die3_fetch_64',
    'Mochi.Machine.Mread.die3_fetch_71',
    'Mochi.Machine.Mread.die3_fetch_74',
    'Mochi.Machine.Mread.die3_fetch_76',
    'Mochi.Machine.Mread.die3_fetch_83',
    'Mochi.Machine.Mread.die3_fetch_88',
    'Mochi.Machine.Mread.die3_fetch_90',
    'Mochi.Machine.Mread.die3_fetch_96',
    'Mochi.Machine.Mread.die3_fetch_99',
    'Mochi.Machine.Mread.die3_fetch_102',
    'Mochi.Machine.Mread.die3_fetch_104',
    'Mochi.Machine.Mread.die3_fetch_109',
    'Mochi.Machine.Mread.die3_fetch_111',
    'Mochi.Machine.Mread.die3_fetch_114',
    'Mochi.Machine.Mread.die3_fetch_116',
    'Mochi.Machine.Mread.die3_fetch_118',
    'Mochi.Machine.Mread.die3_fetch_123',
    'Mochi.Machine.Mread.die3_fetch_128',
    'Mochi.Machine.Mread.die3_fetch_131',
    'Mochi.Machine.Mread.die3_fetch_133',
    'Mochi.Machine.Mread.die3_fetch_135',
    'Mochi.Machine.Mread.die3_fetch_137',
    'Mochi.Machine.Mread.die3_fetch_140',
    'Mochi.Machine.Mread.die3_fetch_145',
    'Mochi.Machine.Mread.die3_fetch_148',
    'Mochi.Machine.Mread.die3_fetch_150',
    'Mochi.Machine.Mread.die_fetch_0',
    'Mochi.Machine.Mread.die_fetch_2',
    'Mochi.Machine.Mread.die_fetch_4',
    'Mochi.Machine.Mread.damaged_fetch_0',
    'Mochi.Machine.Mread.damaged_fetch_5',
    'Mochi.Machine.Mread.damaged_fetch_7',
    'Mochi.Machine.Mread.damaged_fetch_14',
    'Mochi.Machine.Mread.die3_scalar_fetch_2',
    'Mochi.Machine.Mread.die3_scalar_fetch_5',
    'Mochi.Machine.Mread.die3_scalar_fetch_9',
    'Mochi.Machine.Mread.die3_scalar_fetch_12',
    'Mochi.Machine.Mread.die3_scalar_fetch_15',
    'Mochi.Machine.Mread.die3_scalar_fetch_20',
    'Mochi.Machine.Mread.die3_scalar_fetch_23',
    'Mochi.Machine.Mread.die3_scalar_fetch_28',
    'Mochi.Machine.Mread.die3_scalar_fetch_31',
    'Mochi.Machine.Mread.die3_scalar_fetch_33',
    'Mochi.Machine.Mread.die3_scalar_fetch_36',
    'Mochi.Machine.Mread.die3_scalar_fetch_41',
    'Mochi.Machine.Mread.die3_scalar_fetch_44',
    'Mochi.Machine.Mread.die3_scalar_fetch_46',
    'Mochi.Machine.Mread.die3_scalar_fetch_49',
    'Mochi.Machine.Mread.die3_scalar_fetch_54',
    'Mochi.Machine.Mread.die3_scalar_fetch_59',
    'Mochi.Machine.Mread.die3_scalar_fetch_64',
    'Mochi.Machine.Mread.die3_scalar_fetch_71',
    'Mochi.Machine.Mread.die3_scalar_fetch_74',
    'Mochi.Machine.Mread.die3_scalar_fetch_76',
    'Mochi.Machine.Mread.die3_scalar_fetch_83',
    'Mochi.Machine.Mread.die3_scalar_fetch_88',
    'Mochi.Machine.Mread.die3_scalar_fetch_90',
    'Mochi.Machine.Mread.die3_scalar_fetch_96',
    'Mochi.Machine.Mread.die3_scalar_fetch_99',
    'Mochi.Machine.Mread.die3_scalar_fetch_102',
    'Mochi.Machine.Mread.die3_scalar_fetch_104',
    'Mochi.Machine.Mread.die3_scalar_fetch_111',
    'Mochi.Machine.Mread.die3_scalar_fetch_114',
    'Mochi.Machine.Mread.die3_scalar_fetch_116',
    'Mochi.Machine.Mread.die3_scalar_fetch_118',
    'Mochi.Machine.Mread.die3_scalar_fetch_123',
    'Mochi.Machine.Mread.die3_scalar_fetch_128',
    'Mochi.Machine.Mread.die3_scalar_fetch_133',
    'Mochi.Machine.Mread.die3_scalar_fetch_135',
    'Mochi.Machine.Mread.die3_scalar_fetch_140',
    'Mochi.Machine.Mread.die3_scalar_fetch_145',
    'Mochi.Machine.Mread.die3_scalar_fetch_150',
    'Mochi.Machine.Mread.die_scalar_fetch_0',
    'Mochi.Machine.Mread.die_scalar_fetch_2',
    'Mochi.Machine.Mread.die_scalar_fetch_4',
    'Mochi.Machine.Mread.damaged_scalar_fetch_0',
    'Mochi.Machine.Mread.damaged_scalar_fetch_5',
    'Mochi.Machine.Mread.damaged_scalar_fetch_7',
    'Mochi.Machine.Mread.damaged_scalar_fetch_14',
    'Mochi.Machine.Mread.die3_call_15_exec',
    'Mochi.Machine.Mread.die3_call_23_exec',
    'Mochi.Machine.Mread.die3_call_36_exec',
    'Mochi.Machine.Mread.die3_call_49_exec',
    'Mochi.Machine.Mread.die3_call_59_exec',
    'Mochi.Machine.Mread.die_call_4_exec',
    'Mochi.Machine.Mread.damaged_call_14_exec',
    'Mochi.Machine.Mread.damaged_prepare_exec',
    'Mochi.Machine.Mread.die_prepare_exec',
    'Mochi.Machine.Mread.Syscall.unsupported_kernel_eq',
    'Mochi.Machine.Mread.Syscall.unsupported_cpu_refines',
    'Mochi.Machine.Mread.Syscall.unsupported_runs',
    'Mochi.Machine.Mread.Syscall.unsupported_world_refines',
    'Mochi.Machine.Mread.error_string_step',
    'Mochi.Machine.Mread.error_string_eventually',
    'Mochi.Machine.Mread.error_output_step',
    'Mochi.Machine.Mread.error_output_eventually',
    'Mochi.Machine.Mread.error_scalar_executor',
    'Mochi.Machine.Mread.error_cpu_block_world',
    'Mochi.Machine.Mread.error_string_short_byte_world',
    'Mochi.Machine.Mread.error_string_byte_world',
    'Mochi.Machine.Mread.error_string_tail_loop_world',
    'Mochi.Machine.Mread.error_string_guard_loop_world',
    'Mochi.Machine.Mread.error_string_pending_return_world',
    'Mochi.Machine.Mread.error_string_ready_return_world',
    'Mochi.Machine.Mread.error_string_small_world',
    'Mochi.Machine.Mread.die3_extra_scalar_rejected',
    'Mochi.Machine.Mread.die3_extra_divide_rejected',
    'Mochi.Machine.Mread.die3_extra_string_rejected',
    'Mochi.Machine.Mread.die3_extra_fallback',
    'Mochi.Machine.Mread.error_diagnostic_spec',
    'Mochi.Machine.Mread.error_diagnostic_length',
    'Mochi.Machine.Mread.error_diagnostic_nonzero',
    'Mochi.Machine.Mread.error_diagnostic_line_fits',
    'Mochi.Machine.Mread.error_damaged_spec',
    'Mochi.Machine.Mread.die3_extra_exec',
    'Mochi.Machine.Mread.die3_status_exec',
    'Mochi.Machine.Mread.die3_write_number_exec',
    'Mochi.Machine.Mread.die3_failure_prepare_exec',
    'Mochi.Machine.Mread.die3_normal_prepare_exec',
    'Mochi.Machine.Mread.die3_response_exec',
    'Mochi.Machine.Mread.die3_retry_exec',
    'Mochi.Machine.Mread.die3_failure_exit_world',
    'Mochi.Machine.Mread.die3_failed_write_world',
    'Mochi.Machine.Mread.die3_normal_exit_world',
    'Mochi.Machine.Mread.die3_positive_advance_exec',
    'Mochi.Machine.Mread.die3_exit_status_frame',
    'Mochi.Machine.Mread.die3_exit_status_four',
    'Mochi.Machine.Mread.ErrorWriteResources.failure',
    'Mochi.Machine.Mread.ErrorWriteResources.finish',
    'Mochi.Machine.Mread.die3_partial_advance_exec',
    'Mochi.Machine.Mread.error_write_loop_world',
    'Mochi.Machine.Mread.die3_count_load_exec',
    'Mochi.Machine.Mread.die3_output_prepare_exec',
    'Mochi.Machine.Mread.error_write_nonempty_world',
    'Mochi.Machine.Mread.error_machine_witness',
    'Mochi.Machine.Mread.error_eventually_witness',
    'Mochi.Machine.Mread.error_write_nonempty_safe',
    'Mochi.Machine.Mread.error_write_nonempty_witness',
    'Mochi.Machine.Mread.flush_return_r8_exec',
    'Mochi.Machine.Mread.flush_finish_r8_exec',
    'Mochi.Machine.Mread.flush_empty_r8_exec',
    'Mochi.Machine.Mread.flush_final_response_r8_exec',
    'Mochi.Machine.Mread.FlushR8Result.refines',
    'Mochi.Machine.Mread.flush_r8_failure_world',
    'Mochi.Machine.Mread.flush_r8_finish_world',
    'Mochi.Machine.Mread.flush_r8_loop_world',
    'Mochi.Machine.Mread.flush_r8_complete_world',
    'Mochi.Machine.Mread.flush_r8_error_world',
    'Mochi.Machine.Mread.die3_push_r12_exec',
    'Mochi.Machine.Mread.die3_push_rbp_exec',
    'Mochi.Machine.Mread.die3_push_rbx_exec',
    'Mochi.Machine.Mread.die3_message_moves_exec',
    'Mochi.Machine.Mread.die3_save_status_exec',
    'Mochi.Machine.Mread.die3_save_third_exec',
    'Mochi.Machine.Mread.error_stack_window',
    'Mochi.Machine.Mread.error_stack_slots_ne',
    'Mochi.Machine.Mread.error_stack_load_frame',
    'Mochi.Machine.Mread.error_push_lower_load',
    'Mochi.Machine.Mread.die3_prologue_registers',
    'Mochi.Machine.Mread.die3_prologue_vectors',
    'Mochi.Machine.Mread.error_prologue_stack_addresses',
    'Mochi.Machine.Mread.die3_prologue_exec',
    'Mochi.Machine.Mread.die3_prologue_memory',
    'Mochi.Machine.Mread.die3_prologue_memory_frame',
    'Mochi.Machine.Mread.die3_prologue_call_slot',
    'Mochi.Machine.Mread.error_call_return_word',
    'Mochi.Machine.Mread.die3_flush_resources',
    'Mochi.Machine.Mread.die3_flush_call_world',
    'Mochi.Machine.Mread.die3_flush_call_safe',
    'Mochi.Machine.Mread.die3_flush_call_witness',
    'Mochi.Machine.Mread.die3_prologue_call_address',
    'Mochi.Machine.Mread.die3_prologue_flush_inputs',
    'Mochi.Machine.Mread.FlushR8Result.frame',
    'Mochi.Machine.Mread.die3_entry_flush_world',
    'Mochi.Machine.Mread.die3_first_message_exec',
    'Mochi.Machine.Mread.die3_fixed_suffix_exec',
    'Mochi.Machine.Mread.die3_string_resources',
    'Mochi.Machine.Mread.die3_string_pending',
    'Mochi.Machine.Mread.die3_string_call_world',
    'Mochi.Machine.Mread.die3_byte_call_world',
    'Mochi.Machine.Mread.ErrorStringMappedResult.refines',
    'Mochi.Machine.Mread.error_string_pending_return_mapped_world',
    'Mochi.Machine.Mread.error_string_ready_return_mapped_world',
    'Mochi.Machine.Mread.error_string_small_mapped_world',
    'Mochi.Machine.Mread.die3_string_call_mapped_world',
    'Mochi.Machine.Mread.error_call_return_frame',
    'Mochi.Machine.Mread.error_call_return_slot',
    'Mochi.Machine.Mread.ErrorByteInputs.readOnly',
    'Mochi.Machine.Mread.die3_fixed_suffix_world',
    'Mochi.Machine.Mread.die3_suffix_write_world',
    'Mochi.Machine.Mread.die3_string_byte_inputs',
    'Mochi.Machine.Mread.error_text_write_result',
    'Mochi.Machine.Mread.die3_string_write_world',
    'Mochi.Machine.Mread.die3_flush_string_inputs',
    'Mochi.Machine.Mread.error_fixed_text_result',
    'Mochi.Machine.Mread.die3_fixed_world',
    'Mochi.Machine.Mread.die3_prologue_fixed_inputs',
    'Mochi.Machine.Mread.die3_initial_fixed_world',
    'Mochi.Machine.Mread.die3_initial_fixed_safe',
    'Mochi.Machine.Mread.die3_initial_fixed_witness',
    'Mochi.Machine.Mread.damaged_die3_arguments',
    'Mochi.Machine.Mread.damaged_die3_vectors',
    'Mochi.Machine.Mread.damaged_entry_exec',
    'Mochi.Machine.Mread.ErrorInitialFixedInputs.congr',
    'Mochi.Machine.Mread.damaged_complete_world',
    'Mochi.Machine.Mread.damaged_requested_status',
    'Mochi.Machine.Mread.damaged_fixed_result',
    'Mochi.Machine.Mread.damaged_world',
    'Mochi.Machine.Mread.damaged_safe',
    'Mochi.Machine.Mread.damaged_witness',
    'Mochi.Machine.Mread.damaged_native_spec',
    'Mochi.Machine.Mread.error_readonly_loaded',
    'Mochi.Machine.Mread.error_readonly_loads',
})
generic.update({
    'Mochi.Machine.Mread.error_initial_stack_frame',
    'Mochi.Machine.Mread.damaged_die3_memory',
    'Mochi.Machine.Mread.damaged_die3_memory_frame',
    'Mochi.Machine.Mread.ErrorInitialFixedInputs.memoryFrame',
    'Mochi.Machine.Mread.damaged_initial_resources',
    'Mochi.Machine.Mread.damaged_initial_world',
    'Mochi.Machine.Mread.damaged_initial_safe',
    'Mochi.Machine.Mread.damaged_initial_witness',
    'Mochi.Machine.Mread.damaged_initial_stack_frame',
    'Mochi.Machine.Mread.DamagedInitialResources.memoryFrame',
    'Mochi.Machine.Mread.need_count_damage_outside',
    'Mochi.Machine.Mread.need_count_damage_helper_outside',
    'Mochi.Machine.Mread.need_count_damage_world',
    'Mochi.Machine.Mread.need_count_damage_safe',
    'Mochi.Machine.Mread.need_count_damage_witness',
    'Mochi.Machine.Mread.NeedCountDamageInputs.spec',
    'Mochi.Machine.Mread.need_count_damage_refines_world',
    'Mochi.Machine.Mread.need_count_damage_native_spec',
    'Mochi.Machine.Mread.rows_damage_outside',
    'Mochi.Machine.Mread.rows_damage_helper_outside',
    'Mochi.Machine.Mread.rows_damage_world',
    'Mochi.Machine.Mread.rows_damage_safe',
    'Mochi.Machine.Mread.rows_damage_witness',
    'Mochi.Machine.Mread.RowsDamageInputs.spec',
    'Mochi.Machine.Mread.rows_damage_refines_world',
    'Mochi.Machine.Mread.rows_damage_native_spec',
    'Mochi.Machine.Mread.rows_world_bad_inputs',
    'Mochi.Machine.Mread.rows_complete_world',
    'Mochi.Machine.Mread.rows_complete_safe',
    'Mochi.Machine.Mread.rows_complete_witness',
    'Mochi.Machine.Mread.need_count_world_bad_inputs',
    'Mochi.Machine.Mread.need_count_complete_world',
    'Mochi.Machine.Mread.need_count_complete_safe',
    'Mochi.Machine.Mread.need_count_complete_witness',
    'Mochi.Machine.Mread.ErrorInitialFixedInputs.argumentFrame',
    'Mochi.Machine.Mread.DamagedInitialResources.stackFrame',
    'Mochi.Machine.Mread.span_error_scalar_executor',
    'Mochi.Machine.Mread.span_error_step',
    'Mochi.Machine.Mread.span_error_eventually',
    'Mochi.Machine.Mread.span_error_cpu_block_world',
    'Mochi.Machine.Mread.span_error_string_rejected',
    'Mochi.Machine.Mread.span_error_extra_rejected',
    'Mochi.Machine.Mread.span_error_reset_cpu',
    'Mochi.Machine.Mread.span_error_reset_exec',
    'Mochi.Machine.Mread.span_error_reset_value_exec',
    'Mochi.Machine.Mread.span_error_flag_values_exec',
    'Mochi.Machine.Mread.span_error_finish_exec',
    'Mochi.Machine.Mread.span_error_valid_exec',
    'Mochi.Machine.Mread.span_error_refines_exec',
    'Mochi.Machine.Mread.span_error_refines_safe',
    'Mochi.Machine.Mread.span_error_refines_witness',
    'Mochi.Machine.Mread.span_error_small_exec',
    'Mochi.Machine.Mread.span_error_middle_exec',
    'Mochi.Machine.Mread.span_error_short_exec',
    'Mochi.Machine.Mread.span_error_damage_call_exec',
    'Mochi.Machine.Mread.span_error_damage_outside',
    'Mochi.Machine.Mread.span_error_machine_witness',
    'Mochi.Machine.Mread.span_error_eventually_witness',
    'Mochi.Machine.Mread.span_short_damage_world',
    'Mochi.Machine.Mread.span_short_damage_safe',
    'Mochi.Machine.Mread.span_short_damage_witness',
    'Mochi.Machine.Mread.SpanShortDamageInputs.spec',
    'Mochi.Machine.Mread.span_short_damage_refines_world',
    'Mochi.Machine.Mread.span_error_header_read_exec',
    'Mochi.Machine.Mread.span_error_bad_header_exec',
    'Mochi.Machine.Mread.span_error_damage_helper_outside',
    'Mochi.Machine.Mread.span_long_damage_world',
    'Mochi.Machine.Mread.span_long_damage_safe',
    'Mochi.Machine.Mread.span_long_damage_witness',
    'Mochi.Machine.Mread.SpanLongDamageInputs.spec',
    'Mochi.Machine.Mread.span_long_damage_refines_world',
    'Mochi.Machine.Mread.span_world_short_inputs',
    'Mochi.Machine.Mread.span_world_long_bad_inputs',
    'Mochi.Machine.Mread.span_complete_world',
    'Mochi.Machine.Mread.span_complete_safe',
    'Mochi.Machine.Mread.span_complete_witness',
})
generic.update({
    'Mochi.Machine.Mread.line_error_end_read_exec',
    'Mochi.Machine.Mread.line_error_nonzero_checkpoint_exec',
    'Mochi.Machine.Mread.line_error_mapped_checkpoint_exec',
    'Mochi.Machine.Mread.line_error_damage_outside',
    'Mochi.Machine.Mread.line_error_damage_helper_outside',
    'Mochi.Machine.Mread.line_damage_world',
    'Mochi.Machine.Mread.line_damage_safe',
    'Mochi.Machine.Mread.line_damage_witness',
    'Mochi.Machine.Mread.line_complete_world',
    'Mochi.Machine.Mread.line_complete_safe',
    'Mochi.Machine.Mread.line_complete_witness',
    'Mochi.Machine.Mread.line_guarded_row_bound',
    'Mochi.Machine.Mread.put_slice_fetch_0',
    'Mochi.Machine.Mread.put_slice_fetch_2',
    'Mochi.Machine.Mread.put_slice_fetch_4',
    'Mochi.Machine.Mread.put_slice_fetch_5',
    'Mochi.Machine.Mread.put_slice_fetch_6',
    'Mochi.Machine.Mread.put_slice_fetch_9',
    'Mochi.Machine.Mread.put_slice_fetch_15',
    'Mochi.Machine.Mread.put_slice_fetch_18',
    'Mochi.Machine.Mread.put_slice_fetch_21',
    'Mochi.Machine.Mread.put_slice_fetch_24',
    'Mochi.Machine.Mread.put_slice_fetch_832',
    'Mochi.Machine.Mread.put_slice_extra_scalar_rejected',
    'Mochi.Machine.Mread.put_slice_extra_divide_rejected',
    'Mochi.Machine.Mread.put_slice_extra_string_rejected',
    'Mochi.Machine.Mread.put_slice_extra_fallback',
    'Mochi.Machine.Mread.put_slice_push_exec',
    'Mochi.Machine.Mread.put_slice_scalar_fetch_6',
    'Mochi.Machine.Mread.put_slice_scalar_fetch_9',
    'Mochi.Machine.Mread.put_slice_scalar_fetch_15',
    'Mochi.Machine.Mread.put_slice_scalar_fetch_18',
    'Mochi.Machine.Mread.put_slice_scalar_fetch_21',
    'Mochi.Machine.Mread.put_slice_scalar_fetch_24',
    'Mochi.Machine.Mread.put_slice_scalar_fetch_832',
    'Mochi.Machine.Mread.put_slice_size_guard_exec',
    'Mochi.Machine.Mread.put_slice_offset_guard_exec',
    'Mochi.Machine.Mread.put_slice_remainder_exec',
    'Mochi.Machine.Mread.put_slice_bad_guards_exec',
    'Mochi.Machine.Mread.put_slice_prologue_registers',
    'Mochi.Machine.Mread.put_slice_prologue_vectors',
    'Mochi.Machine.Mread.put_slice_push_lower_relative',
    'Mochi.Machine.Mread.put_slice_prologue_frame',
    'Mochi.Machine.Mread.put_slice_push_stack_words',
    'Mochi.Machine.Mread.put_slice_prologue_stack_words',
    'Mochi.Machine.Mread.put_slice_prologue_exec',
    'Mochi.Machine.Mread.put_slice_call_832_exec',
    'Mochi.Machine.Mread.put_slice_damage_outside',
    'Mochi.Machine.Mread.put_slice_damage_world',
    'Mochi.Machine.Mread.put_slice_damage_safe',
    'Mochi.Machine.Mread.put_slice_damage_witness',
    'Mochi.Machine.Mread.PutSliceDamageInputs.spec',
    'Mochi.Machine.Mread.put_slice_damage_refines_world',
    'Mochi.Machine.Mread.put_slice_damage_native_spec',
    'Mochi.Machine.Mread.put_slice_zero_fetch_30',
    'Mochi.Machine.Mread.put_slice_zero_fetch_34',
    'Mochi.Machine.Mread.put_slice_zero_fetch_41',
    'Mochi.Machine.Mread.put_slice_zero_fetch_128',
    'Mochi.Machine.Mread.put_slice_zero_fetch_135',
    'Mochi.Machine.Mread.put_slice_zero_fetch_138',
    'Mochi.Machine.Mread.put_slice_zero_fetch_145',
    'Mochi.Machine.Mread.put_slice_zero_fetch_151',
    'Mochi.Machine.Mread.put_slice_zero_fetch_235',
    'Mochi.Machine.Mread.put_slice_zero_fetch_242',
    'Mochi.Machine.Mread.put_slice_zero_fetch_248',
    'Mochi.Machine.Mread.put_slice_zero_fetch_251',
    'Mochi.Machine.Mread.put_slice_zero_fetch_631',
    'Mochi.Machine.Mread.put_slice_zero_fetch_632',
    'Mochi.Machine.Mread.put_slice_zero_fetch_633',
    'Mochi.Machine.Mread.put_slice_zero_fetch_635',
    'Mochi.Machine.Mread.put_slice_zero_fetch_637',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_30',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_34',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_41',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_128',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_135',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_138',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_145',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_151',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_235',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_242',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_248',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_251',
    'Mochi.Machine.Mread.put_slice_zero_scalar_fetch_637',
    'Mochi.Machine.Mread.put_slice_zero_guard_exec',
    'Mochi.Machine.Mread.put_slice_zero_extra_scalar_rejected',
    'Mochi.Machine.Mread.put_slice_zero_extra_divide_rejected',
    'Mochi.Machine.Mread.put_slice_zero_extra_string_rejected',
    'Mochi.Machine.Mread.put_slice_zero_extra_fallback',
    'Mochi.Machine.Mread.put_slice_zero_pop_exec',
    'Mochi.Machine.Mread.put_slice_counter_load_exec',
    'Mochi.Machine.Mread.put_slice_counter_store_exec',
    'Mochi.Machine.Mread.put_slice_counter_code_disjoint',
    'Mochi.Machine.Mread.put_slice_zero_length_exec',
    'Mochi.Machine.Mread.put_slice_counter_guard_exec',
    'Mochi.Machine.Mread.put_slice_zero_add_exec',
    'Mochi.Machine.Mread.put_slice_zero_tick_exec',
    'Mochi.Machine.Mread.put_slice_push_upper_slot',
    'Mochi.Machine.Mread.put_slice_prologue_saved_words',
    'Mochi.Machine.Mread.put_slice_zero_epilogue_exec',
    'Mochi.Machine.Mread.put_slice_zero_pointer_exec',
    'Mochi.Machine.Mread.put_slice_zero_spec',
    'Mochi.Machine.Mread.put_slice_store_loaded_word',
    'Mochi.Machine.Mread.put_slice_small_counter_int',
    'Mochi.Machine.Mread.put_slice_zero_counter_memory',
    'Mochi.Machine.Mread.put_slice_zero_prologue_exec',
    'Mochi.Machine.Mread.put_slice_zero_complete_exec',
    'Mochi.Machine.Mread.put_slice_zero_caller_frame',
    'Mochi.Machine.Mread.put_slice_zero_refines_exec',
    'Mochi.Machine.Mread.put_slice_zero_world',
    'Mochi.Machine.Mread.put_slice_zero_safe',
    'Mochi.Machine.Mread.put_slice_zero_witness',
})
generic.update({
    'Mochi.Machine.Mread.put_slice_small_fetch_257',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_257',
    'Mochi.Machine.Mread.put_slice_small_fetch_264',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_264',
    'Mochi.Machine.Mread.put_slice_small_fetch_271',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_271',
    'Mochi.Machine.Mread.put_slice_small_fetch_278',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_278',
    'Mochi.Machine.Mread.put_slice_small_fetch_280',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_280',
    'Mochi.Machine.Mread.put_slice_small_fetch_285',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_285',
    'Mochi.Machine.Mread.put_slice_small_fetch_292',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_292',
    'Mochi.Machine.Mread.put_slice_small_fetch_295',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_295',
    'Mochi.Machine.Mread.put_slice_small_fetch_298',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_298',
    'Mochi.Machine.Mread.put_slice_small_fetch_302',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_302',
    'Mochi.Machine.Mread.put_slice_small_fetch_304',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_304',
    'Mochi.Machine.Mread.put_slice_small_fetch_306',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_306',
    'Mochi.Machine.Mread.put_slice_small_fetch_310',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_310',
    'Mochi.Machine.Mread.put_slice_small_fetch_320',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_320',
    'Mochi.Machine.Mread.put_slice_small_fetch_325',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_325',
    'Mochi.Machine.Mread.put_slice_small_fetch_329',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_329',
    'Mochi.Machine.Mread.put_slice_small_fetch_333',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_333',
    'Mochi.Machine.Mread.put_slice_small_fetch_336',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_336',
    'Mochi.Machine.Mread.put_slice_small_fetch_338',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_338',
    'Mochi.Machine.Mread.put_slice_small_fetch_341',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_341',
    'Mochi.Machine.Mread.put_slice_small_fetch_348',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_348',
    'Mochi.Machine.Mread.put_slice_small_fetch_351',
    'Mochi.Machine.Mread.put_slice_small_scalar_fetch_351',
    'Mochi.Machine.Mread.put_slice_small_iteration',
    'Mochi.Machine.Mread.put_slice_small_loop',
    'Mochi.Machine.Mread.put_slice_good_guards_exec',
    'Mochi.Machine.Mread.put_slice_small_pointer_exec',
    'Mochi.Machine.Mread.put_slice_counter_add_exec',
    'Mochi.Machine.Mread.put_slice_tick_exec',
    'Mochi.Machine.Mread.put_slice_small_length_exec',
    'Mochi.Machine.Mread.put_slice_small_buffer_entry_exec',
    'Mochi.Machine.Mread.put_slice_small_chunk_word',
    'Mochi.Machine.Mread.put_slice_small_chunk_exec',
    'Mochi.Machine.Mread.put_slice_small_copy_entry_exec',
    'Mochi.Machine.Mread.put_slice_small_count_add_exec',
    'Mochi.Machine.Mread.put_slice_small_count_store_exec',
    'Mochi.Machine.Mread.put_slice_count_code_disjoint',
    'Mochi.Machine.Mread.put_slice_small_finish_exec',
    'Mochi.Machine.Mread.put_slice_small_count_complete_exec',
    'Mochi.Machine.Mread.put_slice_good_spec',
    'Mochi.Machine.Mread.put_slice_small_body_exec',
    'Mochi.Machine.Mread.put_slice_small_entry_exec',
    'Mochi.Machine.Mread.put_slice_extract_list',
    'Mochi.Machine.Mread.put_slice_extract_size',
    'Mochi.Machine.Mread.put_slice_source_bytes',
    'Mochi.Machine.Mread.put_slice_source_load',
    'Mochi.Machine.Mread.put_slice_bytes_of_loads',
    'Mochi.Machine.Mread.put_slice_buffer_append',
    'Mochi.Machine.Mread.put_slice_count_buffer_disjoint',
    'Mochi.Machine.Mread.put_slice_count_store_buffer',
    'Mochi.Machine.Mread.put_slice_saved_stack_pointer',
    'Mochi.Machine.Mread.put_slice_saved_native_byte',
    'Mochi.Machine.Mread.put_slice_saved_ne_owned',
    'Mochi.Machine.Mread.PutSliceSmallInputs.pre_separate',
    'Mochi.Machine.Mread.PutSliceSmallInputs.counter_sum',
    'Mochi.Machine.Mread.PutSliceSmallInputs.pending_word',
    'Mochi.Machine.Mread.put_slice_counter_buffer_disjoint',
    'Mochi.Machine.Mread.put_slice_small_counter_frame',
    'Mochi.Machine.Mread.PutSliceSmallInputs.entry_exec',
    'Mochi.Machine.Mread.PutSliceSmallEntered.original_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.saved_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.buffer_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.source_owned',
    'Mochi.Machine.Mread.PutSliceSmallEntered.source_bytes',
    'Mochi.Machine.Mread.PutSliceSmallEntered.pending_count',
    'Mochi.Machine.Mread.PutSliceSmallEntered.pending_bytes',
    'Mochi.Machine.Mread.PutSliceSmallEntered.destination_disjoint',
    'Mochi.Machine.Mread.PutSliceSmallEntered.writable_destination',
    'Mochi.Machine.Mread.PutSliceSmallEntered.copy_disjoint',
    'Mochi.Machine.Mread.PutSliceSmallEntered.body_exec',
    'Mochi.Machine.Mread.PutSliceSmallCopy.original_frame',
    'Mochi.Machine.Mread.PutSliceSmallCopy.saved_frame',
    'Mochi.Machine.Mread.PutSliceSmallCopy.caller_frame',
    'Mochi.Machine.Mread.PutSliceSmallCopy.return_value',
    'Mochi.Machine.Mread.PutSliceSmallCopy.pending_count',
    'Mochi.Machine.Mread.PutSliceSmallCopy.counter_word',
    'Mochi.Machine.Mread.PutSliceSmallCopy.buffer_bytes',
    'Mochi.Machine.Mread.PutSliceSmallCopy.buffered',
    'Mochi.Machine.Mread.PutSliceSmallBuffered.restored_frame',
    'Mochi.Machine.Mread.PutSliceSmallBuffered.epilogue_exec',
    'Mochi.Machine.Mread.PutSliceSmallCopy.current_code',
    'Mochi.Machine.Mread.put_slice_small_complete_world',
    'Mochi.Machine.Mread.put_slice_small_complete_safe',
    'Mochi.Machine.Mread.put_slice_small_complete_witness',
    'Mochi.Machine.Mread.put_slice_small_refines_world',
    'Mochi.Machine.Mread.put_slice_small_refines_safe',
    'Mochi.Machine.Mread.put_slice_small_refines_witness',
})
generic.update({
    'Mochi.Machine.Mread.put_slice_flush_fetch_357',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_357',
    'Mochi.Machine.Mread.put_slice_flush_fetch_360',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_360',
    'Mochi.Machine.Mread.put_slice_flush_fetch_367',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_367',
    'Mochi.Machine.Mread.put_slice_flush_fetch_369',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_369',
    'Mochi.Machine.Mread.put_slice_flush_fetch_374',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_374',
    'Mochi.Machine.Mread.put_slice_flush_fetch_377',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_377',
    'Mochi.Machine.Mread.put_slice_flush_fetch_380',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_380',
    'Mochi.Machine.Mread.put_slice_flush_fetch_384',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_384',
    'Mochi.Machine.Mread.put_slice_flush_fetch_392',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_392',
    'Mochi.Machine.Mread.put_slice_flush_fetch_399',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_399',
    'Mochi.Machine.Mread.put_slice_flush_fetch_404',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_404',
    'Mochi.Machine.Mread.put_slice_flush_fetch_409',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_409',
    'Mochi.Machine.Mread.put_slice_flush_fetch_416',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_416',
    'Mochi.Machine.Mread.put_slice_flush_fetch_421',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_421',
    'Mochi.Machine.Mread.put_slice_flush_fetch_424',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_424',
    'Mochi.Machine.Mread.put_slice_flush_fetch_430',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_430',
    'Mochi.Machine.Mread.put_slice_flush_fetch_433',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_433',
    'Mochi.Machine.Mread.put_slice_flush_fetch_436',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_436',
    'Mochi.Machine.Mread.put_slice_flush_fetch_438',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_438',
    'Mochi.Machine.Mread.put_slice_flush_fetch_443',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_443',
    'Mochi.Machine.Mread.put_slice_flush_fetch_446',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_446',
    'Mochi.Machine.Mread.put_slice_flush_fetch_450',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_450',
    'Mochi.Machine.Mread.put_slice_flush_fetch_736',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_736',
    'Mochi.Machine.Mread.put_slice_flush_fetch_738',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_738',
    'Mochi.Machine.Mread.put_slice_flush_fetch_743',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_743',
    'Mochi.Machine.Mread.put_slice_flush_fetch_748',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_748',
    'Mochi.Machine.Mread.put_slice_flush_fetch_753',
    'Mochi.Machine.Mread.put_slice_flush_scalar_fetch_753',
    'Mochi.Machine.Mread.put_slice_flush_syscall_fetch_419',
    'Mochi.Machine.Mread.put_slice_flush_syscall_fetch_751',
    'Mochi.Machine.Mread.put_slice_buffer_dispatch_exec',
    'Mochi.Machine.Mread.put_slice_remainder_dispatch_exec',
    'Mochi.Machine.Mread.put_slice_chunk_word',
    'Mochi.Machine.Mread.put_slice_chunk_exec',
    'Mochi.Machine.Mread.put_slice_count_dispatch_exec',
    'Mochi.Machine.Mread.put_slice_source_dispatch_exec',
    'Mochi.Machine.Mread.put_slice_flush_pointer_exec',
    'Mochi.Machine.Mread.put_slice_flush_prepare_exec',
    'Mochi.Machine.Mread.put_slice_flush_response_exec',
    'Mochi.Machine.Mread.put_slice_flush_retry_exec',
    'Mochi.Machine.Mread.put_slice_flush_number_exec',
    'Mochi.Machine.Mread.put_slice_flush_exit_prepare_exec',
    'Mochi.Machine.Mread.put_slice_flush_tail_exec',
    'Mochi.Machine.Mread.put_slice_copy_chunk_exec',
    'Mochi.Machine.Mread.put_slice_flush_partial_response_exec',
    'Mochi.Machine.Mread.put_slice_flush_final_response_exec',
    'Mochi.Machine.Mread.put_slice_flush_exit_world',
    'Mochi.Machine.Mread.put_slice_flush_bad_response_world',
    'Mochi.Machine.Mread.put_slice_inline_failure_world',
    'Mochi.Machine.Mread.put_slice_inline_finish_world',
    'Mochi.Machine.Mread.put_slice_inline_loop_world',
    'Mochi.Machine.Mread.put_slice_inline_complete_world',
    'Mochi.Machine.Mread.put_slice_inline_complete_safe',
    'Mochi.Machine.Mread.put_slice_inline_complete_witness',
    'Mochi.Machine.Mread.put_slice_copy_bytes_exec',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.pre_separate',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.counter_sum',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.pending_word',
    'Mochi.Machine.Mread.put_slice_buffered_counter_frame',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.entry_exec',
    'Mochi.Machine.Mread.PutSliceSmallEntered.buffered_original_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.buffered_saved_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.buffered_buffer_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.buffered_source_owned',
    'Mochi.Machine.Mread.PutSliceSmallEntered.buffered_source_bytes',
    'Mochi.Machine.Mread.put_slice_full_buffer_entry_exec',
    'Mochi.Machine.Mread.put_slice_saved_restored_frame',
    'Mochi.Machine.Mread.put_slice_saved_return_exec',
    'Mochi.Machine.Mread.put_slice_full_before_flush_world',
    'Mochi.Machine.Mread.PutSliceFullStart.pending_bytes',
    'Mochi.Machine.Mread.PutSliceFullStart.inline_resources',
    'Mochi.Machine.Mread.put_slice_flushed_copy_exec',
    'Mochi.Machine.Mread.put_slice_full_after_flush_exec',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.source_bytes',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.source_owned',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.selected_size',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.original_frame',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.saved_frame',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.counter_word',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.count_word',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.buffer_writable',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.caller_frame',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.copy_disjoint',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.return_count_disjoint',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.return_owned_subset',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.return_count_separate',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.tail_inputs',
    'Mochi.Machine.Mread.PutSliceFullCopyReady.complete_exec',
    'Mochi.Machine.Mread.put_slice_full_buffer_complete_world',
    'Mochi.Machine.Mread.put_slice_full_buffer_complete_safe',
    'Mochi.Machine.Mread.put_slice_full_buffer_complete_witness',
    'Mochi.Machine.Mread.full_buffer_slice_refines_old',
    'Mochi.Machine.Mread.put_slice_capacity_nat',
    'Mochi.Machine.Mread.put_slice_filled_count',
    'Mochi.Machine.Mread.put_slice_filling_remainder',
    'Mochi.Machine.Mread.put_slice_filling_finish_exec',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.filling_disjoint',
    'Mochi.Machine.Mread.put_slice_filling_prefix_frame',
    'Mochi.Machine.Mread.put_slice_split_bytes',
    'Mochi.Machine.Mread.put_slice_filled_payload_size',
    'Mochi.Machine.Mread.BufferedSliceTailInputs.complete_exec',
    'Mochi.Machine.Mread.put_slice_filling_body_exec',
    'Mochi.Machine.Mread.put_slice_partial_before_copy_world',
    'Mochi.Machine.Mread.PutSlicePartialStart.original_frame',
    'Mochi.Machine.Mread.PutSlicePartialStart.source_bytes',
    'Mochi.Machine.Mread.PutSlicePartialStart.source_owned',
    'Mochi.Machine.Mread.PutSlicePartialStart.pending_bytes',
    'Mochi.Machine.Mread.PutSlicePartialStart.filling_exec',
    'Mochi.Machine.Mread.PutSliceFirstFilled.stable_frame',
    'Mochi.Machine.Mread.PutSliceFirstFilled.original_frame',
    'Mochi.Machine.Mread.PutSliceFirstFilled.saved_frame',
    'Mochi.Machine.Mread.PutSliceFirstFilled.code',
    'Mochi.Machine.Mread.PutSliceFirstFilled.count_word',
    'Mochi.Machine.Mread.PutSliceFirstFilled.counter_word',
    'Mochi.Machine.Mread.PutSliceFirstFilled.caller_frame',
    'Mochi.Machine.Mread.PutSliceFirstFilled.remaining_length',
    'Mochi.Machine.Mread.PutSliceFirstFilled.buffer_bytes',
    'Mochi.Machine.Mread.PutSliceFirstFilled.inline_resources',
    'Mochi.Machine.Mread.PutSlicePartialStart.source_count_disjoint',
    'Mochi.Machine.Mread.PutSliceFirstFilled.source_bytes',
    'Mochi.Machine.Mread.PutSliceFirstFilled.remaining_source_bytes',
    'Mochi.Machine.Mread.PutSliceFirstFilled.remaining_size',
    'Mochi.Machine.Mread.PutSliceFirstFilled.remaining_source_owned',
    'Mochi.Machine.Mread.BufferedSliceTailInputs.transfer',
    'Mochi.Machine.Mread.put_slice_flushed_tail_exec',
    'Mochi.Machine.Mread.put_slice_filling_before_flush_world',
    'Mochi.Machine.Mread.put_slice_flush_copy_world',
    'Mochi.Machine.Mread.put_slice_flush_copy_safe',
    'Mochi.Machine.Mread.put_slice_flush_copy_witness',
    'Mochi.Machine.Mread.flush_copy_slice_refines_old',
    'Mochi.Machine.Mread.PutSliceFirstFilled.tail_inputs',
    'Mochi.Machine.Mread.put_slice_filling_complete_world',
    'Mochi.Machine.Mread.put_slice_filling_complete_safe',
    'Mochi.Machine.Mread.put_slice_filling_complete_witness',
    'Mochi.Machine.Mread.filling_slice_refines_old',
    'Mochi.Machine.Mread.PutSliceBufferedInputs.fitting_inputs',
    'Mochi.Machine.Mread.flush_copy_bounded_result',
    'Mochi.Machine.Mread.put_slice_fitting_action_world',
    'Mochi.Machine.Mread.put_slice_bounded_complete_world',
    'Mochi.Machine.Mread.put_slice_bounded_complete_safe',
    'Mochi.Machine.Mread.put_slice_bounded_complete_witness',
})
generic.update({
    'Mochi.Machine.Mread.put_slice_cleared_code',
    'Mochi.Machine.Mread.put_slice_cleared_count',
    'Mochi.Machine.Mread.PutSliceLargeInputs.counter_sum',
    'Mochi.Machine.Mread.PutSliceLargeInputs.pending_word',
    'Mochi.Machine.Mread.put_slice_large_clear_count_exec',
    'Mochi.Machine.Mread.put_slice_large_clear_start_exec',
    'Mochi.Machine.Mread.put_slice_large_direct_prepare_exec',
    'Mochi.Machine.Mread.put_slice_large_direct_retry_exec',
    'Mochi.Machine.Mread.put_slice_large_return_jump_exec',
    'Mochi.Machine.Mread.put_slice_large_direct_partial_response_exec',
    'Mochi.Machine.Mread.put_slice_large_direct_final_response_exec',
    'Mochi.Machine.Mread.PutSliceLargeInputs.entry_exec',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_original_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_saved_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_buffer_frame',
    'Mochi.Machine.Mread.PutSliceLargeInputs.body_entry_exec',
    'Mochi.Machine.Mread.put_slice_large_direct_exit_prepare_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_exit_prepare_exec',
    'Mochi.Machine.Mread.put_slice_large_fetch_664',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_664',
    'Mochi.Machine.Mread.put_slice_large_fetch_671',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_671',
    'Mochi.Machine.Mread.put_slice_large_fetch_678',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_678',
    'Mochi.Machine.Mread.put_slice_large_fetch_683',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_683',
    'Mochi.Machine.Mread.put_slice_large_fetch_686',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_686',
    'Mochi.Machine.Mread.put_slice_large_fetch_688',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_688',
    'Mochi.Machine.Mread.put_slice_large_fetch_696',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_696',
    'Mochi.Machine.Mread.put_slice_large_fetch_699',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_699',
    'Mochi.Machine.Mread.put_slice_large_fetch_702',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_702',
    'Mochi.Machine.Mread.put_slice_large_fetch_704',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_704',
    'Mochi.Machine.Mread.put_slice_large_fetch_707',
    'Mochi.Machine.Mread.put_slice_large_fetch_709',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_709',
    'Mochi.Machine.Mread.put_slice_large_fetch_712',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_712',
    'Mochi.Machine.Mread.put_slice_large_fetch_714',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_714',
    'Mochi.Machine.Mread.put_slice_large_fetch_716',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_716',
    'Mochi.Machine.Mread.put_slice_large_fetch_721',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_721',
    'Mochi.Machine.Mread.put_slice_large_fetch_726',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_726',
    'Mochi.Machine.Mread.put_slice_large_fetch_729',
    'Mochi.Machine.Mread.put_slice_large_fetch_731',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_731',
    'Mochi.Machine.Mread.put_slice_large_fetch_760',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_760',
    'Mochi.Machine.Mread.put_slice_large_fetch_771',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_771',
    'Mochi.Machine.Mread.put_slice_large_fetch_776',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_776',
    'Mochi.Machine.Mread.put_slice_large_fetch_784',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_784',
    'Mochi.Machine.Mread.put_slice_large_fetch_787',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_787',
    'Mochi.Machine.Mread.put_slice_large_fetch_790',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_790',
    'Mochi.Machine.Mread.put_slice_large_fetch_793',
    'Mochi.Machine.Mread.put_slice_large_fetch_795',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_795',
    'Mochi.Machine.Mread.put_slice_large_fetch_798',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_798',
    'Mochi.Machine.Mread.put_slice_large_fetch_800',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_800',
    'Mochi.Machine.Mread.put_slice_large_fetch_803',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_803',
    'Mochi.Machine.Mread.put_slice_large_fetch_806',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_806',
    'Mochi.Machine.Mread.put_slice_large_fetch_808',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_808',
    'Mochi.Machine.Mread.put_slice_large_fetch_813',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_813',
    'Mochi.Machine.Mread.put_slice_large_fetch_815',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_815',
    'Mochi.Machine.Mread.put_slice_large_fetch_820',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_820',
    'Mochi.Machine.Mread.put_slice_large_fetch_825',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_825',
    'Mochi.Machine.Mread.put_slice_large_fetch_828',
    'Mochi.Machine.Mread.put_slice_large_fetch_830',
    'Mochi.Machine.Mread.put_slice_large_scalar_fetch_830',
    'Mochi.Machine.Mread.PutSliceLargeInputs.pre_separate',
    'Mochi.Machine.Mread.put_slice_large_length_exec',
    'Mochi.Machine.Mread.put_slice_large_counter_frame',
    'Mochi.Machine.Mread.put_slice_large_pending_entry_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_number_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_load_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_pointer_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_guard_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_response_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_partial_response_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_final_response_exec',
    'Mochi.Machine.Mread.put_slice_large_direct_response_exec',
    'Mochi.Machine.Mread.put_slice_large_pending_retry_exec',
    'Mochi.Machine.Mread.put_slice_large_return_frame',
    'Mochi.Machine.Mread.put_slice_large_return_exec',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_cleared_original_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_cleared_saved_frame',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_cleared_counter_word',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_source_owned',
    'Mochi.Machine.Mread.PutSliceSmallEntered.large_source_bytes',
    'Mochi.Machine.Mread.put_slice_large_refines_old',
    'Mochi.Machine.Mread.wide_error_output_step',
    'Mochi.Machine.Mread.wide_error_output_eventually',
    'Mochi.Machine.Mread.wide_error_cpu_block_world',
    'Mochi.Machine.Mread.wide_error_machine_witness',
    'Mochi.Machine.Mread.wide_error_eventually_witness',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_of_old',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_iff_old',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_full_write',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_return_frame',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_exit',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_number',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_write_available',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_exit_available',
    'Mochi.Machine.Mread.Syscall.wide_output_external_iff_old',
    'Mochi.Machine.Mread.Syscall.wide_output_machine_iff_old',
    'Mochi.Machine.Mread.wide_error_machine_iff_old',
    'Mochi.Machine.Mread.Syscall.runsWith_wide_output_world',
    'Mochi.Machine.Mread.Syscall.wide_output_machine_witness',
    'Mochi.Machine.Mread.Syscall.wide_output_eventually_witness',
    'Mochi.Machine.Mread.Syscall.wide_output_write_step_at',
    'Mochi.Machine.Mread.Syscall.wide_output_exit_step_at',
    'Mochi.Machine.Mread.put_slice_wide_direct_complete_world',
    'Mochi.Machine.Mread.put_slice_wide_direct_complete_safe',
    'Mochi.Machine.Mread.put_slice_wide_direct_complete_witness',
    'Mochi.Machine.Mread.put_slice_wide_direct_failure_world',
    'Mochi.Machine.Mread.put_slice_wide_direct_finish_world',
    'Mochi.Machine.Mread.put_slice_wide_direct_loop_world',
    'Mochi.Machine.Mread.put_slice_wide_cleared_code',
    'Mochi.Machine.Mread.PutSliceWideLargeBodyResources.cleared_source',
    'Mochi.Machine.Mread.put_slice_wide_cleared_count',
    'Mochi.Machine.Mread.put_slice_wide_cleared_data_eq',
    'Mochi.Machine.Mread.put_slice_wide_large_pending_failure_result',
    'Mochi.Machine.Mread.put_slice_wide_large_direct_failure_result',
    'Mochi.Machine.Mread.put_slice_wide_large_body_world',
    'Mochi.Machine.Mread.put_slice_wide_large_body_safe',
    'Mochi.Machine.Mread.put_slice_wide_large_body_witness',
    'Mochi.Machine.Mread.put_slice_wide_large_complete_world',
    'Mochi.Machine.Mread.put_slice_wide_large_complete_safe',
    'Mochi.Machine.Mread.put_slice_wide_large_complete_witness',
    'Mochi.Machine.Mread.put_slice_wide_large_direct_exit_world',
    'Mochi.Machine.Mread.put_slice_wide_large_direct_bad_response_world',
    'Mochi.Machine.Mread.put_slice_wide_large_pending_exit_world',
    'Mochi.Machine.Mread.put_slice_wide_large_pending_bad_response_world',
    'Mochi.Machine.Mread.PutSliceSmallEntered.wide_large_body_resources',
    'Mochi.Machine.Mread.put_slice_wide_pending_complete_world',
    'Mochi.Machine.Mread.put_slice_wide_pending_complete_safe',
    'Mochi.Machine.Mread.put_slice_wide_pending_complete_witness',
    'Mochi.Machine.Mread.put_slice_wide_pending_failure_world',
    'Mochi.Machine.Mread.put_slice_wide_pending_finish_world',
    'Mochi.Machine.Mread.put_slice_wide_pending_loop_world',
})
generic.update({
    'Mochi.Machine.Mread.Syscall.advice_output_iff_wide',
    'Mochi.Machine.Mread.Syscall.advice_output_return_frame',
    'Mochi.Machine.Mread.Syscall.advice_output_available',
    'Mochi.Machine.Mread.advice_external_refines',
    'Mochi.Machine.Mread.advice_wide_step',
    'Mochi.Machine.Mread.advice_wide_eventually',
    'Mochi.Machine.Mread.put_slice_advice_fetch_153',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_153',
    'Mochi.Machine.Mread.put_slice_advice_fetch_156',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_156',
    'Mochi.Machine.Mread.put_slice_advice_fetch_164',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_164',
    'Mochi.Machine.Mread.put_slice_advice_fetch_171',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_171',
    'Mochi.Machine.Mread.put_slice_advice_fetch_176',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_176',
    'Mochi.Machine.Mread.put_slice_advice_fetch_178',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_178',
    'Mochi.Machine.Mread.put_slice_advice_fetch_181',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_181',
    'Mochi.Machine.Mread.put_slice_advice_fetch_192',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_192',
    'Mochi.Machine.Mread.put_slice_advice_fetch_197',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_197',
    'Mochi.Machine.Mread.put_slice_advice_fetch_200',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_200',
    'Mochi.Machine.Mread.put_slice_advice_fetch_204',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_204',
    'Mochi.Machine.Mread.put_slice_advice_syscall_fetch_209',
    'Mochi.Machine.Mread.put_slice_advice_fetch_211',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_211',
    'Mochi.Machine.Mread.put_slice_advice_fetch_215',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_215',
    'Mochi.Machine.Mread.put_slice_advice_fetch_222',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_222',
    'Mochi.Machine.Mread.put_slice_advice_fetch_224',
    'Mochi.Machine.Mread.put_slice_advice_scalar_fetch_224',
    'Mochi.Machine.Mread.advice_step_at',
    'Mochi.Machine.Mread.advice_cpu_block_world',
    'Mochi.Machine.Mread.advice_machine_witness',
    'Mochi.Machine.Mread.advice_eventually_witness',
    'Mochi.Machine.Mread.PutSlicePopFrame.of_word',
    'Mochi.Machine.Mread.put_slice_advice_saved_restored_frame',
    'Mochi.Machine.Mread.put_slice_advice_saved_return_exec',
    'Mochi.Machine.Mread.put_slice_advice_map_args_exec',
    'Mochi.Machine.Mread.put_slice_advice_opened_address',
    'Mochi.Machine.Mread.put_slice_advice_count_exec',
    'Mochi.Machine.Mread.put_slice_advice_lea_exec',
    'Mochi.Machine.Mread.put_slice_advice_immediate_exec',
    'Mochi.Machine.Mread.put_slice_advice_setup_exec',
    'Mochi.Machine.Mread.put_slice_advice_empty_guard_exec',
    'Mochi.Machine.Mread.put_slice_advice_begin_exec',
    'Mochi.Machine.Mread.put_slice_advice_align_exec',
    'Mochi.Machine.Mread.put_slice_advice_increment_exec',
    'Mochi.Machine.Mread.put_slice_advice_loop_guard_exec',
    'Mochi.Machine.Mread.put_slice_advice_advance_exec',
    'Mochi.Machine.Mread.put_slice_advice_clear_exec',
    'Mochi.Machine.Mread.advice_output_discard',
    'Mochi.Machine.Mread.put_slice_advice_syscall_world',
    'Mochi.Machine.Mread.put_slice_advice_reply_frame',
    'Mochi.Machine.Mread.put_slice_advice_slot_address',
    'Mochi.Machine.Mread.PutSliceAdviceFrame.refl',
    'Mochi.Machine.Mread.PutSliceAdviceFrame.finish',
    'Mochi.Machine.Mread.PutSliceAdviceFrame.pop_frame',
    'Mochi.Machine.Mread.put_slice_advice_count_nat',
    'Mochi.Machine.Mread.put_slice_advice_index_next',
    'Mochi.Machine.Mread.PutSliceAdviceMaps.frame',
    'Mochi.Machine.Mread.put_slice_advice_prepare_world',
    'Mochi.Machine.Mread.put_slice_advice_advance_world',
    'Mochi.Machine.Mread.put_slice_advice_one_world',
    'Mochi.Machine.Mread.put_slice_advice_loop_world',
    'Mochi.Machine.Mread.put_slice_advice_loop_safe',
    'Mochi.Machine.Mread.put_slice_advice_loop_witness',
    'Mochi.Machine.Mread.put_slice_advice_begin_world',
    'Mochi.Machine.Mread.put_slice_advice_clear_world',
    'Mochi.Machine.Mread.put_slice_advice_cleared_word',
    'Mochi.Machine.Mread.put_slice_advice_through_world',
    'Mochi.Machine.Mread.put_slice_advice_complete_world',
    'Mochi.Machine.Mread.put_slice_advice_complete_safe',
    'Mochi.Machine.Mread.put_slice_advice_complete_witness',
    'Mochi.Machine.Mread.put_slice_advice_memory_frame',
    'Mochi.Machine.Mread.put_slice_advice_code_preserved',
    'Mochi.Machine.Mread.put_slice_advice_bytes_preserved',
    'Mochi.Machine.Mread.put_slice_tick_dispatch_exec',
    'Mochi.Machine.Mread.put_slice_dispatch_entry_exec',
    'Mochi.Machine.Mread.put_slice_dispatch_entry_world',
    'Mochi.Machine.Mread.put_slice_tick_complete_world',
    'Mochi.Machine.Mread.put_slice_tick_complete_safe',
    'Mochi.Machine.Mread.put_slice_tick_complete_witness',
    'Mochi.Machine.Mread.put_slice_tick_counter_bounded',
    'Mochi.Machine.Mread.put_slice_dispatch_complete_world',
    'Mochi.Machine.Mread.put_slice_dispatch_complete_safe',
    'Mochi.Machine.Mread.put_slice_dispatch_complete_witness',
    'Mochi.Machine.Mread.put_slice_dispatch_counter_bounded',
})
generic.update({
    'Mochi.Machine.Mread.PutSliceDispatchComplete.original_frame',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.saved_frame',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.code_preserved',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.bytes_preserved',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.buffer_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.of_bounded',
    'Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.to_bounded',
    'Mochi.Machine.Mread.put_slice_advised_large_inputs_eq',
    'Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.pre_separate',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.large_source_bytes',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.large_body_resources',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.large_cleared_original_frame',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.large_cleared_saved_frame',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.large_cleared_counter_word',
    'Mochi.Machine.Mread.put_slice_advised_large_return_frame',
    'Mochi.Machine.Mread.put_slice_advised_large_return_exec',
    'Mochi.Machine.Mread.advised_large_slice_result_eq',
    'Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.counter_sum',
    'Mochi.Machine.Mread.put_slice_advised_large_complete_world',
    'Mochi.Machine.Mread.put_slice_advised_large_complete_safe',
    'Mochi.Machine.Mread.put_slice_advised_large_complete_witness',
    'Mochi.Machine.Mread.put_slice_canonical_pc',
    'Mochi.Machine.Mread.put_slice_canonical_admission',
    'Mochi.Machine.Mread.put_slice_advised_large_canonical_world',
    'Mochi.Machine.Mread.put_slice_advised_large_canonical_safe',
    'Mochi.Machine.Mread.put_slice_advised_large_canonical_witness',
    'Mochi.Machine.Mread.PutSliceAdvisedFittingInputs.of_bounded',
    'Mochi.Machine.Mread.PutSliceAdvisedFittingInputs.to_bounded',
    'Mochi.Machine.Mread.put_slice_advised_fitting_inputs_eq',
    'Mochi.Machine.Mread.PutSliceAdvisedFittingInputs.pre_separate',
    'Mochi.Machine.Mread.PutSliceAdvisedFittingInputs.pending_word',
    'Mochi.Machine.Mread.PutSliceAdvisedFittingInputs.counter_sum',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.fitting_source_owned',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.fitting_source_bytes',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.fitting_pending_bytes',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.fitting_copy_disjoint',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.fitting_body_exec',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_original_frame',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_saved_frame',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_pop_frame',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_pending_count',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_counter_word',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_buffer_bytes',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_current_code',
    'Mochi.Machine.Mread.PutSliceSmallCopy.advised_epilogue_exec',
    'Mochi.Machine.Mread.advised_bounded_slice_result_eq',
    'Mochi.Machine.Mread.advised_large_bounded_result',
    'Mochi.Machine.Mread.advised_fitting_bounded_result',
    'Mochi.Machine.Mread.put_slice_advised_fitting_complete_world',
    'Mochi.Machine.Mread.put_slice_advised_fitting_complete_safe',
    'Mochi.Machine.Mread.put_slice_advised_fitting_complete_witness',
    'Mochi.Machine.Mread.put_slice_advised_fitting_canonical_world',
    'Mochi.Machine.Mread.put_slice_advised_fitting_canonical_safe',
    'Mochi.Machine.Mread.put_slice_advised_fitting_canonical_witness',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.of_bounded',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.to_bounded',
    'Mochi.Machine.Mread.put_slice_advised_buffered_inputs_eq',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.pre_separate',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.copy_disjoint',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.return_count_disjoint',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.return_owned_subset',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.return_count_separate',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.pending_word',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.counter_sum',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.buffered_source_owned',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.buffered_source_bytes',
    'Mochi.Machine.Mread.PutSliceDispatchComplete.buffered_pending_bytes',
    'Mochi.Machine.Mread.put_slice_advised_full_before_flush_world',
    'Mochi.Machine.Mread.PutSliceAdvisedFullStart.pending_bytes',
    'Mochi.Machine.Mread.PutSliceAdvisedFullStart.inline_resources',
    'Mochi.Machine.Mread.put_slice_advised_full_after_flush_exec',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.source_bytes',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.source_owned',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.selected_size',
    'Mochi.Machine.Mread.put_slice_advised_wide_flush_exit_world',
    'Mochi.Machine.Mread.put_slice_advised_wide_flush_bad_response_world',
    'Mochi.Machine.Mread.put_slice_advised_wide_inline_failure_world',
    'Mochi.Machine.Mread.put_slice_advised_wide_inline_finish_world',
    'Mochi.Machine.Mread.put_slice_advised_wide_inline_loop_world',
    'Mochi.Machine.Mread.put_slice_advised_wide_inline_complete_world',
    'Mochi.Machine.Mread.put_slice_advised_wide_inline_complete_safe',
    'Mochi.Machine.Mread.put_slice_advised_wide_inline_complete_witness',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.original_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.saved_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.counter_word',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.count_word',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.buffer_writable',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.pop_frame',
    'Mochi.Machine.Mread.AdvisedBufferedSliceTailInputs.complete_exec',
    'Mochi.Machine.Mread.AdvisedBufferedSliceTailInputs.of_old',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.tail_inputs',
    'Mochi.Machine.Mread.PutSliceAdvisedFullCopyReady.complete_exec',
    'Mochi.Machine.Mread.put_slice_advised_full_buffer_complete_world',
    'Mochi.Machine.Mread.put_slice_advised_full_buffer_complete_safe',
    'Mochi.Machine.Mread.put_slice_advised_full_buffer_complete_witness',
    'Mochi.Machine.Mread.advised_flush_copy_bounded_result',
    'Mochi.Machine.Mread.put_slice_advised_full_action_world',
    'Mochi.Machine.Mread.put_slice_advised_full_action_safe',
    'Mochi.Machine.Mread.put_slice_advised_full_action_witness',
    'Mochi.Machine.Mread.put_slice_advised_full_action_canonical_world',
    'Mochi.Machine.Mread.put_slice_advised_full_action_canonical_safe',
    'Mochi.Machine.Mread.put_slice_advised_full_action_canonical_witness',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.fitting_inputs',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.filling_disjoint',
    'Mochi.Machine.Mread.put_slice_advised_partial_before_copy_world',
    'Mochi.Machine.Mread.PutSliceAdvisedPartialStart.original_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedPartialStart.source_bytes',
    'Mochi.Machine.Mread.PutSliceAdvisedPartialStart.source_owned',
    'Mochi.Machine.Mread.PutSliceAdvisedPartialStart.pending_bytes',
    'Mochi.Machine.Mread.PutSliceAdvisedPartialStart.filling_exec',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.stable_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.original_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.saved_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.code',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.count_word',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.counter_word',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.caller_frame',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.remaining_length',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.buffer_bytes',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.inline_resources',
    'Mochi.Machine.Mread.PutSliceAdvisedPartialStart.source_count_disjoint',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.source_bytes',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.remaining_source_bytes',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.remaining_size',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.remaining_source_owned',
    'Mochi.Machine.Mread.put_slice_advised_filling_before_flush_world',
    'Mochi.Machine.Mread.PutSliceAdvisedFirstFilled.tail_inputs',
    'Mochi.Machine.Mread.AdvisedBufferedSliceTailInputs.transfer',
    'Mochi.Machine.Mread.put_slice_advised_flushed_tail_exec',
    'Mochi.Machine.Mread.put_slice_advised_flush_copy_world',
    'Mochi.Machine.Mread.put_slice_advised_flush_copy_safe',
    'Mochi.Machine.Mread.put_slice_advised_flush_copy_witness',
    'Mochi.Machine.Mread.put_slice_advised_filling_complete_world',
    'Mochi.Machine.Mread.put_slice_advised_filling_complete_safe',
    'Mochi.Machine.Mread.put_slice_advised_filling_complete_witness',
    'Mochi.Machine.Mread.put_slice_advised_bounded_complete_world',
    'Mochi.Machine.Mread.put_slice_advised_bounded_complete_safe',
    'Mochi.Machine.Mread.put_slice_advised_bounded_complete_witness',
    'Mochi.Machine.Mread.put_slice_advised_bounded_canonical_world',
    'Mochi.Machine.Mread.put_slice_advised_bounded_canonical_safe',
    'Mochi.Machine.Mread.put_slice_advised_bounded_canonical_witness',
    'Mochi.Machine.Mread.put_slice_advised_positive_complete_world',
    'Mochi.Machine.Mread.put_slice_advised_positive_complete_safe',
    'Mochi.Machine.Mread.put_slice_advised_positive_complete_witness',
    'Mochi.Machine.Mread.put_slice_advised_positive_canonical_world',
    'Mochi.Machine.Mread.put_slice_advised_positive_canonical_safe',
    'Mochi.Machine.Mread.put_slice_advised_positive_canonical_witness',
})
generic.update({
    'Mochi.Machine.Mread.put_slice_chunk_fetch_43',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_43',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_50',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_50',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_57',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_57',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_62',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_62',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_65',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_65',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_67',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_67',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_72',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_72',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_80',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_80',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_83',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_83',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_86',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_86',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_92',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_92',
    'Mochi.Machine.Mread.put_slice_chunk_syscall_fetch_95',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_97',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_97',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_100',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_100',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_102',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_102',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_104',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_104',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_109',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_109',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_114',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_114',
    'Mochi.Machine.Mread.put_slice_chunk_syscall_fetch_117',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_119',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_119',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_121',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_121',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_386',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_386',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_455',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_455',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_464',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_464',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_475',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_475',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_481',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_481',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_484',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_484',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_487',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_487',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_491',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_491',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_494',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_494',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_496',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_496',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_501',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_501',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_506',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_506',
    'Mochi.Machine.Mread.put_slice_chunk_syscall_fetch_509',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_511',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_511',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_514',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_514',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_516',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_516',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_519',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_519',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_522',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_522',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_524',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_524',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_531',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_531',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_534',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_534',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_541',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_541',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_547',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_547',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_549',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_549',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_557',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_557',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_564',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_564',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_569',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_569',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_571',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_571',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_576',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_576',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_581',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_581',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_584',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_584',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_588',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_588',
    'Mochi.Machine.Mread.put_slice_chunk_syscall_fetch_593',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_595',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_595',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_599',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_599',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_606',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_606',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_608',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_608',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_619',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_619',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_622',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_622',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_625',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_625',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_638',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_638',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_640',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_640',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_645',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_645',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_650',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_650',
    'Mochi.Machine.Mread.put_slice_chunk_syscall_fetch_653',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_655',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_655',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_657',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_657',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_690',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_690',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_733',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_733',
    'Mochi.Machine.Mread.put_slice_chunk_fetch_755',
    'Mochi.Machine.Mread.put_slice_chunk_scalar_fetch_755',
    'Mochi.Machine.Mread.put_slice_chunk_pending_response_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_retry_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_number_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_partial_response_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_final_response_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_load_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_pointer_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_guard_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pending_entry_exec',
    'Mochi.Machine.Mread.put_slice_chunk_wide_large_pending_exit_world',
    'Mochi.Machine.Mread.put_slice_chunk_wide_large_pending_bad_response_world',
    'Mochi.Machine.Mread.put_slice_chunk_wide_pending_failure_world',
    'Mochi.Machine.Mread.put_slice_chunk_wide_pending_finish_world',
    'Mochi.Machine.Mread.put_slice_chunk_wide_pending_loop_world',
    'Mochi.Machine.Mread.put_slice_chunk_wide_pending_complete_world',
    'Mochi.Machine.Mread.put_slice_chunk_wide_pending_complete_safe',
    'Mochi.Machine.Mread.put_slice_chunk_wide_pending_complete_witness',
    'Mochi.Machine.Mread.put_slice_chunk_pending_exit_prepare_exec',
    'Mochi.Machine.Mread.put_slice_chunk_pointer_exec',
    'Mochi.Machine.Mread.put_slice_chunk_entry_exec',
    'Mochi.Machine.Mread.put_slice_chunk_clear_count_exec',
    'Mochi.Machine.Mread.put_slice_chunk_word_toNat',
    'Mochi.Machine.Mread.put_slice_chunk_selected_bits',
    'Mochi.Machine.Mread.put_slice_chunk_select_exec',
    'Mochi.Machine.Mread.put_slice_chunk_write_prepare_exec',
    'Mochi.Machine.Mread.put_slice_chunk_entry_world',
    'Mochi.Machine.Mread.put_slice_chunk_entry_safe',
    'Mochi.Machine.Mread.put_slice_chunk_entry_witness',
    'Mochi.Machine.Mread.put_slice_chunk_output_response_exec',
    'Mochi.Machine.Mread.put_slice_chunk_output_retry_exec',
    'Mochi.Machine.Mread.put_slice_chunk_output_partial_response_exec',
    'Mochi.Machine.Mread.put_slice_chunk_output_final_response_exec',
    'Mochi.Machine.Mread.put_slice_chunk_output_exit_prepare_exec',
    'Mochi.Machine.Mread.put_slice_chunk_wide_output_exit_world',
    'Mochi.Machine.Mread.put_slice_chunk_wide_output_bad_response_world',
    'Mochi.Machine.Mread.put_slice_chunk_output_failure_world',
    'Mochi.Machine.Mread.put_slice_chunk_output_finish_world',
    'Mochi.Machine.Mread.put_slice_chunk_output_loop_world',
    'Mochi.Machine.Mread.put_slice_chunk_output_complete_world',
    'Mochi.Machine.Mread.put_slice_chunk_output_complete_safe',
    'Mochi.Machine.Mread.put_slice_chunk_output_complete_witness',
    'Mochi.Machine.Mread.put_slice_chunk_advice_map_args_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_opened_address',
    'Mochi.Machine.Mread.put_slice_chunk_advice_count_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_lea_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_immediate_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_setup_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_empty_guard_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_begin_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_align_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_increment_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_loop_guard_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_advance_exec',
    'Mochi.Machine.Mread.put_slice_chunk_advice_clear_exec',
    'Mochi.Machine.Mread.PutSliceChunkAdviceFrame.refl',
    'Mochi.Machine.Mread.PutSliceChunkAdviceFrame.finish',
    'Mochi.Machine.Mread.PutSliceChunkAdviceFrame.pop_frame',
    'Mochi.Machine.Mread.put_slice_chunk_advice_syscall_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_prepare_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_advance_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_one_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_loop_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_loop_safe',
    'Mochi.Machine.Mread.put_slice_chunk_advice_loop_witness',
    'Mochi.Machine.Mread.put_slice_chunk_advice_begin_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_clear_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_through_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_complete_world',
    'Mochi.Machine.Mread.put_slice_chunk_advice_complete_safe',
    'Mochi.Machine.Mread.put_slice_chunk_advice_complete_witness',
    'Mochi.Machine.Mread.put_slice_chunk_counter_load_exec',
    'Mochi.Machine.Mread.put_slice_chunk_counter_store_exec',
    'Mochi.Machine.Mread.put_slice_chunk_counter_guard_exec',
    'Mochi.Machine.Mread.put_slice_chunk_counter_add_exec',
    'Mochi.Machine.Mread.put_slice_chunk_tick_dispatch_exec',
    'Mochi.Machine.Mread.put_slice_chunk_tick_complete_world',
    'Mochi.Machine.Mread.put_slice_chunk_tick_complete_safe',
    'Mochi.Machine.Mread.put_slice_chunk_tick_complete_witness',
    'Mochi.Machine.Mread.put_slice_chunk_tick_counter_bounded',
    'Mochi.Machine.Mread.put_slice_chunk_advance_exec',
    'Mochi.Machine.Mread.put_slice_chunk_progress',
    'Mochi.Machine.Mread.put_slice_chunk_tick_advance_world',
    'Mochi.Machine.Mread.put_slice_chunk_step_world',
    'Mochi.Machine.Mread.PutSliceChunkMemory.refl',
    'Mochi.Machine.Mread.PutSliceChunkMemory.store',
    'Mochi.Machine.Mread.PutSliceChunkMemory.outside',
    'Mochi.Machine.Mread.PutSliceChunkMemory.bytes',
    'Mochi.Machine.Mread.PutSliceChunkMemory.code',
    'Mochi.Machine.Mread.PutSliceChunkMemory.maps',
    'Mochi.Machine.Mread.put_slice_chunks_loop_world',
    'Mochi.Machine.Mread.put_slice_chunks_complete_world',
    'Mochi.Machine.Mread.put_slice_chunks_complete_safe',
    'Mochi.Machine.Mread.put_slice_chunks_complete_witness',
    'Mochi.Machine.Mread.PutSliceChunkOriginalInputs.pre_separate',
    'Mochi.Machine.Mread.PutSliceChunkEntered.original_frame',
    'Mochi.Machine.Mread.PutSliceChunkEntered.counter_word',
    'Mochi.Machine.Mread.PutSliceChunkEntered.count_word',
    'Mochi.Machine.Mread.PutSliceChunkEntered.pending_bytes',
    'Mochi.Machine.Mread.PutSliceChunkEntered.source_bytes',
    'Mochi.Machine.Mread.PutSliceChunkEntered.pop_frame',
    'Mochi.Machine.Mread.put_slice_chunk_original_ready_exec',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.original_frame',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.saved_frame',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.code',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.count_word',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.counter_word',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.source_bytes',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.source_owned',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.selected_size',
    'Mochi.Machine.Mread.PutSliceChunkOriginalReady.chunks_resources',
    'Mochi.Machine.Mread.PutSliceChunksSuccess.original_frame',
    'Mochi.Machine.Mread.PutSliceChunksSuccess.saved_frame',
    'Mochi.Machine.Mread.PutSliceChunksSuccess.count_word',
    'Mochi.Machine.Mread.PutSliceChunksSuccess.pop_frame',
    'Mochi.Machine.Mread.put_slice_chunks_original_return_exec',
    'Mochi.Machine.Mread.put_slice_chunks_original_complete_world',
    'Mochi.Machine.Mread.put_slice_chunks_original_complete_safe',
    'Mochi.Machine.Mread.put_slice_chunks_original_complete_witness',
    'Mochi.Machine.Mread.put_slice_chunks_original_canonical_world',
    'Mochi.Machine.Mread.put_slice_chunks_original_canonical_safe',
    'Mochi.Machine.Mread.put_slice_chunks_original_canonical_witness',
})
generic.update({
    'Mochi.Machine.Mread.reader_put_text_size',
    'Mochi.Machine.Mread.text_bit_test_decodes',
    'Mochi.Machine.Mread.text_bit_test_reject_width',
    'Mochi.Machine.Mread.text_bit_test_reject_register',
    'Mochi.Machine.Mread.text_bit_test_reject_group',
    'Mochi.Machine.Mread.text_bit_test_reject_bit',
    'Mochi.Machine.Mread.text_bit_test_effect',
    'Mochi.Machine.Mread.text_decode_existing',
    'Mochi.Machine.Mread.text_shift_decodes',
    'Mochi.Machine.Mread.text_shift_reject_width',
    'Mochi.Machine.Mread.text_shift_reject_register',
    'Mochi.Machine.Mread.text_shift_reject_operation',
    'Mochi.Machine.Mread.text_shift_reject_count',
    'Mochi.Machine.Mread.text_logic_existing',
    'Mochi.Machine.Mread.text_or_lead_decodes',
    'Mochi.Machine.Mread.text_or_continuation_decodes',
    'Mochi.Machine.Mread.text_or_reject_width',
    'Mochi.Machine.Mread.text_or_reject_register',
    'Mochi.Machine.Mread.text_or_reject_group',
    'Mochi.Machine.Mread.text_native_fetch_0',
    'Mochi.Machine.Mread.text_native_error_fetch_0',
    'Mochi.Machine.Mread.text_native_fetch_1',
    'Mochi.Machine.Mread.text_native_error_fetch_1',
    'Mochi.Machine.Mread.text_native_fetch_2',
    'Mochi.Machine.Mread.text_native_error_fetch_2',
    'Mochi.Machine.Mread.text_native_fetch_11',
    'Mochi.Machine.Mread.text_native_error_fetch_11',
    'Mochi.Machine.Mread.text_native_fetch_17',
    'Mochi.Machine.Mread.text_native_error_fetch_17',
    'Mochi.Machine.Mread.text_native_fetch_27',
    'Mochi.Machine.Mread.text_native_error_fetch_27',
    'Mochi.Machine.Mread.text_native_fetch_30',
    'Mochi.Machine.Mread.text_native_error_fetch_30',
    'Mochi.Machine.Mread.text_native_fetch_34',
    'Mochi.Machine.Mread.text_native_error_fetch_34',
    'Mochi.Machine.Mread.text_native_fetch_37',
    'Mochi.Machine.Mread.text_native_error_fetch_37',
    'Mochi.Machine.Mread.text_native_fetch_44',
    'Mochi.Machine.Mread.text_native_error_fetch_44',
    'Mochi.Machine.Mread.text_native_fetch_48',
    'Mochi.Machine.Mread.text_native_error_fetch_48',
    'Mochi.Machine.Mread.text_native_fetch_53',
    'Mochi.Machine.Mread.text_native_error_fetch_53',
    'Mochi.Machine.Mread.text_native_fetch_56',
    'Mochi.Machine.Mread.text_native_error_fetch_56',
    'Mochi.Machine.Mread.text_native_fetch_62',
    'Mochi.Machine.Mread.text_native_error_fetch_62',
    'Mochi.Machine.Mread.text_native_fetch_69',
    'Mochi.Machine.Mread.text_native_error_fetch_69',
    'Mochi.Machine.Mread.text_native_fetch_72',
    'Mochi.Machine.Mread.text_native_error_fetch_72',
    'Mochi.Machine.Mread.text_native_fetch_78',
    'Mochi.Machine.Mread.text_native_error_fetch_78',
    'Mochi.Machine.Mread.text_native_fetch_82',
    'Mochi.Machine.Mread.text_native_error_fetch_82',
    'Mochi.Machine.Mread.text_native_fetch_85',
    'Mochi.Machine.Mread.text_native_error_fetch_85',
    'Mochi.Machine.Mread.text_native_fetch_88',
    'Mochi.Machine.Mread.text_native_error_fetch_88',
    'Mochi.Machine.Mread.text_native_fetch_94',
    'Mochi.Machine.Mread.text_native_error_fetch_94',
    'Mochi.Machine.Mread.text_native_fetch_101',
    'Mochi.Machine.Mread.text_native_error_fetch_101',
    'Mochi.Machine.Mread.text_native_fetch_104',
    'Mochi.Machine.Mread.text_native_error_fetch_104',
    'Mochi.Machine.Mread.text_native_fetch_111',
    'Mochi.Machine.Mread.text_native_error_fetch_111',
    'Mochi.Machine.Mread.text_native_fetch_117',
    'Mochi.Machine.Mread.text_native_error_fetch_117',
    'Mochi.Machine.Mread.text_native_fetch_119',
    'Mochi.Machine.Mread.text_native_error_fetch_119',
    'Mochi.Machine.Mread.text_native_fetch_122',
    'Mochi.Machine.Mread.text_native_error_fetch_122',
    'Mochi.Machine.Mread.text_native_fetch_130',
    'Mochi.Machine.Mread.text_native_error_fetch_130',
    'Mochi.Machine.Mread.text_native_fetch_137',
    'Mochi.Machine.Mread.text_native_error_fetch_137',
    'Mochi.Machine.Mread.text_native_fetch_142',
    'Mochi.Machine.Mread.text_native_error_fetch_142',
    'Mochi.Machine.Mread.text_native_fetch_144',
    'Mochi.Machine.Mread.text_native_error_fetch_144',
    'Mochi.Machine.Mread.text_native_fetch_148',
    'Mochi.Machine.Mread.text_native_error_fetch_148',
    'Mochi.Machine.Mread.text_native_fetch_151',
    'Mochi.Machine.Mread.text_native_error_fetch_151',
    'Mochi.Machine.Mread.text_native_fetch_155',
    'Mochi.Machine.Mread.text_native_error_fetch_155',
    'Mochi.Machine.Mread.text_native_syscall_fetch_160',
    'Mochi.Machine.Mread.text_native_fetch_162',
    'Mochi.Machine.Mread.text_native_error_fetch_162',
    'Mochi.Machine.Mread.text_native_fetch_166',
    'Mochi.Machine.Mread.text_native_error_fetch_166',
    'Mochi.Machine.Mread.text_native_fetch_173',
    'Mochi.Machine.Mread.text_native_error_fetch_173',
    'Mochi.Machine.Mread.text_native_fetch_175',
    'Mochi.Machine.Mread.text_native_error_fetch_175',
    'Mochi.Machine.Mread.text_native_fetch_186',
    'Mochi.Machine.Mread.text_native_error_fetch_186',
    'Mochi.Machine.Mread.text_native_fetch_193',
    'Mochi.Machine.Mread.text_native_error_fetch_193',
    'Mochi.Machine.Mread.text_native_fetch_200',
    'Mochi.Machine.Mread.text_native_error_fetch_200',
    'Mochi.Machine.Mread.text_native_fetch_205',
    'Mochi.Machine.Mread.text_native_error_fetch_205',
    'Mochi.Machine.Mread.text_native_fetch_208',
    'Mochi.Machine.Mread.text_native_error_fetch_208',
    'Mochi.Machine.Mread.text_native_fetch_211',
    'Mochi.Machine.Mread.text_native_error_fetch_211',
    'Mochi.Machine.Mread.text_native_fetch_214',
    'Mochi.Machine.Mread.text_native_error_fetch_214',
    'Mochi.Machine.Mread.text_native_fetch_216',
    'Mochi.Machine.Mread.text_native_error_fetch_216',
    'Mochi.Machine.Mread.text_native_fetch_223',
    'Mochi.Machine.Mread.text_native_error_fetch_223',
    'Mochi.Machine.Mread.text_native_fetch_227',
    'Mochi.Machine.Mread.text_native_error_fetch_227',
    'Mochi.Machine.Mread.text_native_fetch_231',
    'Mochi.Machine.Mread.text_native_error_fetch_231',
    'Mochi.Machine.Mread.text_native_fetch_237',
    'Mochi.Machine.Mread.text_native_error_fetch_237',
    'Mochi.Machine.Mread.text_native_fetch_239',
    'Mochi.Machine.Mread.text_native_error_fetch_239',
    'Mochi.Machine.Mread.text_native_fetch_243',
    'Mochi.Machine.Mread.text_native_error_fetch_243',
    'Mochi.Machine.Mread.text_native_fetch_245',
    'Mochi.Machine.Mread.text_native_error_fetch_245',
    'Mochi.Machine.Mread.text_native_fetch_247',
    'Mochi.Machine.Mread.text_native_error_fetch_247',
    'Mochi.Machine.Mread.text_native_fetch_254',
    'Mochi.Machine.Mread.text_native_error_fetch_254',
    'Mochi.Machine.Mread.text_native_fetch_258',
    'Mochi.Machine.Mread.text_native_error_fetch_258',
    'Mochi.Machine.Mread.text_native_fetch_262',
    'Mochi.Machine.Mread.text_native_error_fetch_262',
    'Mochi.Machine.Mread.text_native_fetch_265',
    'Mochi.Machine.Mread.text_native_error_fetch_265',
    'Mochi.Machine.Mread.text_native_fetch_267',
    'Mochi.Machine.Mread.text_native_error_fetch_267',
    'Mochi.Machine.Mread.text_native_fetch_271',
    'Mochi.Machine.Mread.text_native_error_fetch_271',
    'Mochi.Machine.Mread.text_native_fetch_272',
    'Mochi.Machine.Mread.text_native_error_fetch_272',
    'Mochi.Machine.Mread.text_native_fetch_273',
    'Mochi.Machine.Mread.text_native_error_fetch_273',
    'Mochi.Machine.Mread.text_native_fetch_274',
    'Mochi.Machine.Mread.text_native_error_fetch_274',
    'Mochi.Machine.Mread.text_native_fetch_280',
    'Mochi.Machine.Mread.text_native_fetch_283',
    'Mochi.Machine.Mread.text_native_fetch_286',
    'Mochi.Machine.Mread.text_native_error_fetch_286',
    'Mochi.Machine.Mread.text_native_fetch_290',
    'Mochi.Machine.Mread.text_native_error_fetch_290',
    'Mochi.Machine.Mread.text_native_fetch_294',
    'Mochi.Machine.Mread.text_native_error_fetch_294',
    'Mochi.Machine.Mread.text_native_fetch_298',
    'Mochi.Machine.Mread.text_native_error_fetch_298',
    'Mochi.Machine.Mread.text_native_fetch_305',
    'Mochi.Machine.Mread.text_native_error_fetch_305',
    'Mochi.Machine.Mread.text_native_fetch_308',
    'Mochi.Machine.Mread.text_native_fetch_311',
    'Mochi.Machine.Mread.text_native_error_fetch_311',
    'Mochi.Machine.Mread.text_native_fetch_315',
    'Mochi.Machine.Mread.text_native_error_fetch_315',
    'Mochi.Machine.Mread.text_native_fetch_317',
    'Mochi.Machine.Mread.text_native_error_fetch_317',
    'Mochi.Machine.Mread.text_native_fetch_320',
    'Mochi.Machine.Mread.text_native_error_fetch_320',
    'Mochi.Machine.Mread.text_native_fetch_327',
    'Mochi.Machine.Mread.text_native_error_fetch_327',
    'Mochi.Machine.Mread.text_native_fetch_336',
    'Mochi.Machine.Mread.text_native_error_fetch_336',
    'Mochi.Machine.Mread.text_native_syscall_fetch_339',
    'Mochi.Machine.Mread.text_native_fetch_341',
    'Mochi.Machine.Mread.text_native_error_fetch_341',
    'Mochi.Machine.Mread.text_native_fetch_344',
    'Mochi.Machine.Mread.text_native_error_fetch_344',
    'Mochi.Machine.Mread.text_native_fetch_346',
    'Mochi.Machine.Mread.text_native_error_fetch_346',
    'Mochi.Machine.Mread.text_native_fetch_349',
    'Mochi.Machine.Mread.text_native_error_fetch_349',
    'Mochi.Machine.Mread.text_native_fetch_352',
    'Mochi.Machine.Mread.text_native_error_fetch_352',
    'Mochi.Machine.Mread.text_native_fetch_354',
    'Mochi.Machine.Mread.text_native_error_fetch_354',
    'Mochi.Machine.Mread.text_native_fetch_359',
    'Mochi.Machine.Mread.text_native_error_fetch_359',
    'Mochi.Machine.Mread.text_native_fetch_361',
    'Mochi.Machine.Mread.text_native_error_fetch_361',
    'Mochi.Machine.Mread.text_native_fetch_363',
    'Mochi.Machine.Mread.text_native_error_fetch_363',
    'Mochi.Machine.Mread.text_native_fetch_368',
    'Mochi.Machine.Mread.text_native_error_fetch_368',
    'Mochi.Machine.Mread.text_native_fetch_373',
    'Mochi.Machine.Mread.text_native_error_fetch_373',
    'Mochi.Machine.Mread.text_native_syscall_fetch_376',
    'Mochi.Machine.Mread.text_native_fetch_378',
    'Mochi.Machine.Mread.text_native_error_fetch_378',
    'Mochi.Machine.Mread.text_native_fetch_380',
    'Mochi.Machine.Mread.text_native_error_fetch_380',
    'Mochi.Machine.Mread.text_native_fetch_384',
    'Mochi.Machine.Mread.text_native_error_fetch_384',
    'Mochi.Machine.Mread.text_native_fetch_389',
    'Mochi.Machine.Mread.text_native_error_fetch_389',
    'Mochi.Machine.Mread.text_native_fetch_392',
    'Mochi.Machine.Mread.text_native_error_fetch_392',
    'Mochi.Machine.Mread.text_native_fetch_397',
    'Mochi.Machine.Mread.text_native_error_fetch_397',
    'Mochi.Machine.Mread.text_native_fetch_402',
    'Mochi.Machine.Mread.text_native_error_fetch_402',
    'Mochi.Machine.Mread.text_native_fetch_406',
    'Mochi.Machine.Mread.text_native_error_fetch_406',
    'Mochi.Machine.Mread.text_native_fetch_408',
    'Mochi.Machine.Mread.text_native_error_fetch_408',
    'Mochi.Machine.Mread.text_native_fetch_414',
    'Mochi.Machine.Mread.text_native_error_fetch_414',
    'Mochi.Machine.Mread.text_native_fetch_421',
    'Mochi.Machine.Mread.text_native_error_fetch_421',
    'Mochi.Machine.Mread.text_native_fetch_428',
    'Mochi.Machine.Mread.text_native_error_fetch_428',
    'Mochi.Machine.Mread.text_native_fetch_432',
    'Mochi.Machine.Mread.text_native_error_fetch_432',
    'Mochi.Machine.Mread.text_native_fetch_435',
    'Mochi.Machine.Mread.text_native_error_fetch_435',
    'Mochi.Machine.Mread.text_native_fetch_436',
    'Mochi.Machine.Mread.text_native_error_fetch_436',
    'Mochi.Machine.Mread.text_native_fetch_437',
    'Mochi.Machine.Mread.text_native_error_fetch_437',
    'Mochi.Machine.Mread.text_native_fetch_442',
    'Mochi.Machine.Mread.text_native_error_fetch_442',
    'Mochi.Machine.Mread.put_text_bit_test_fetch',
    'Mochi.Machine.Mread.text_span_cpu_runs',
    'Mochi.Machine.Mread.text_advice_step',
    'Mochi.Machine.Mread.text_advice_eventually',
    'Mochi.Machine.Mread.text_span_output_step',
    'Mochi.Machine.Mread.text_span_output_eventually',
    'Mochi.Machine.Mread.text_cpu_block_world',
    'Mochi.Machine.Mread.text_bit_scalar_rejected',
    'Mochi.Machine.Mread.text_bit_divide_rejected',
    'Mochi.Machine.Mread.text_bit_string_rejected',
    'Mochi.Machine.Mread.text_bit_error_rejected',
    'Mochi.Machine.Mread.text_bit_cpu',
    'Mochi.Machine.Mread.text_bit_exec',
    'Mochi.Machine.Mread.text_extra_scalar_rejected',
    'Mochi.Machine.Mread.text_extra_divide_rejected',
    'Mochi.Machine.Mread.text_extra_string_rejected',
    'Mochi.Machine.Mread.text_extra_error_rejected',
    'Mochi.Machine.Mread.text_extra_fallback',
    'Mochi.Machine.Mread.text_extra_cpu_280',
    'Mochi.Machine.Mread.text_extra_cpu_283',
    'Mochi.Machine.Mread.text_extra_cpu_308',
    'Mochi.Machine.Mread.text_scalar_executor',
    'Mochi.Machine.Mread.text_error_cpu_runs',
    'Mochi.Machine.Mread.text_machine_witness',
    'Mochi.Machine.Mread.text_eventually_witness',
    'Mochi.Machine.Mread.text_latin_fold_eq_old',
    'Mochi.Machine.Mread.text_latin_step_ascii',
    'Mochi.Machine.Mread.text_latin_step_extended',
    'Mochi.Machine.Mread.text_latin_fold_finish',
    'Mochi.Machine.Mread.text_latin_fold_next',
    'Mochi.Machine.Mread.text_latin_leading_word',
    'Mochi.Machine.Mread.text_latin_continuation_word',
    'Mochi.Machine.Mread.text_latin_sign_bit',
    'Mochi.Machine.Mread.text_latin_step_size',
    'Mochi.Machine.Mread.text_latin_step_size_bound',
    'Mochi.Machine.Mread.text_fill_fetch_2',
    'Mochi.Machine.Mread.text_fill_cpu_2',
    'Mochi.Machine.Mread.text_fill_fetch_11',
    'Mochi.Machine.Mread.text_fill_cpu_11',
    'Mochi.Machine.Mread.text_fill_fetch_17',
    'Mochi.Machine.Mread.text_fill_cpu_17',
    'Mochi.Machine.Mread.text_fill_fetch_27',
    'Mochi.Machine.Mread.text_fill_cpu_27',
    'Mochi.Machine.Mread.text_fill_fetch_30',
    'Mochi.Machine.Mread.text_fill_cpu_30',
    'Mochi.Machine.Mread.text_fill_fetch_34',
    'Mochi.Machine.Mread.text_fill_cpu_34',
    'Mochi.Machine.Mread.text_fill_fetch_37',
    'Mochi.Machine.Mread.text_fill_cpu_37',
    'Mochi.Machine.Mread.text_fill_fetch_44',
    'Mochi.Machine.Mread.text_fill_cpu_44',
    'Mochi.Machine.Mread.text_fill_fetch_48',
    'Mochi.Machine.Mread.text_fill_cpu_48',
    'Mochi.Machine.Mread.text_fill_fetch_53',
    'Mochi.Machine.Mread.text_fill_cpu_53',
    'Mochi.Machine.Mread.text_fill_fetch_56',
    'Mochi.Machine.Mread.text_fill_cpu_56',
    'Mochi.Machine.Mread.text_fill_fetch_62',
    'Mochi.Machine.Mread.text_fill_cpu_62',
    'Mochi.Machine.Mread.text_fill_fetch_69',
    'Mochi.Machine.Mread.text_fill_cpu_69',
    'Mochi.Machine.Mread.text_fill_fetch_72',
    'Mochi.Machine.Mread.text_fill_cpu_72',
    'Mochi.Machine.Mread.text_fill_fetch_78',
    'Mochi.Machine.Mread.text_fill_cpu_78',
    'Mochi.Machine.Mread.text_fill_fetch_82',
    'Mochi.Machine.Mread.text_fill_cpu_82',
    'Mochi.Machine.Mread.text_fill_fetch_85',
    'Mochi.Machine.Mread.text_fill_cpu_85',
    'Mochi.Machine.Mread.text_fill_fetch_88',
    'Mochi.Machine.Mread.text_fill_cpu_88',
    'Mochi.Machine.Mread.text_fill_fetch_94',
    'Mochi.Machine.Mread.text_fill_cpu_94',
    'Mochi.Machine.Mread.text_fill_fetch_101',
    'Mochi.Machine.Mread.text_fill_cpu_101',
    'Mochi.Machine.Mread.text_fill_fetch_104',
    'Mochi.Machine.Mread.text_fill_cpu_104',
    'Mochi.Machine.Mread.text_fill_fetch_111',
    'Mochi.Machine.Mread.text_fill_cpu_111',
    'Mochi.Machine.Mread.text_fill_fetch_117',
    'Mochi.Machine.Mread.text_fill_cpu_117',
    'Mochi.Machine.Mread.text_fill_fetch_119',
    'Mochi.Machine.Mread.text_fill_cpu_119',
    'Mochi.Machine.Mread.text_fill_fetch_122',
    'Mochi.Machine.Mread.text_fill_cpu_122',
    'Mochi.Machine.Mread.text_fill_fetch_130',
    'Mochi.Machine.Mread.text_fill_cpu_130',
    'Mochi.Machine.Mread.text_fill_fetch_137',
    'Mochi.Machine.Mread.text_fill_cpu_137',
    'Mochi.Machine.Mread.text_fill_fetch_142',
    'Mochi.Machine.Mread.text_fill_cpu_142',
    'Mochi.Machine.Mread.text_fill_fetch_144',
    'Mochi.Machine.Mread.text_fill_cpu_144',
    'Mochi.Machine.Mread.text_fill_fetch_148',
    'Mochi.Machine.Mread.text_fill_cpu_148',
    'Mochi.Machine.Mread.text_fill_fetch_151',
    'Mochi.Machine.Mread.text_fill_cpu_151',
    'Mochi.Machine.Mread.text_fill_fetch_155',
    'Mochi.Machine.Mread.text_fill_cpu_155',
    'Mochi.Machine.Mread.text_fill_fetch_162',
    'Mochi.Machine.Mread.text_fill_cpu_162',
    'Mochi.Machine.Mread.text_fill_fetch_166',
    'Mochi.Machine.Mread.text_fill_cpu_166',
    'Mochi.Machine.Mread.text_fill_fetch_173',
    'Mochi.Machine.Mread.text_fill_cpu_173',
    'Mochi.Machine.Mread.text_fill_fetch_175',
    'Mochi.Machine.Mread.text_fill_cpu_175',
    'Mochi.Machine.Mread.text_fill_fetch_186',
    'Mochi.Machine.Mread.text_fill_cpu_186',
    'Mochi.Machine.Mread.text_fill_fetch_193',
    'Mochi.Machine.Mread.text_fill_cpu_193',
    'Mochi.Machine.Mread.text_fill_fetch_200',
    'Mochi.Machine.Mread.text_fill_cpu_200',
    'Mochi.Machine.Mread.text_fill_fetch_205',
    'Mochi.Machine.Mread.text_fill_cpu_205',
    'Mochi.Machine.Mread.text_fill_fetch_208',
    'Mochi.Machine.Mread.text_fill_cpu_208',
    'Mochi.Machine.Mread.text_fill_fetch_211',
    'Mochi.Machine.Mread.text_fill_cpu_211',
    'Mochi.Machine.Mread.text_fill_fetch_214',
    'Mochi.Machine.Mread.text_fill_cpu_214',
    'Mochi.Machine.Mread.text_fill_fetch_216',
    'Mochi.Machine.Mread.text_fill_cpu_216',
    'Mochi.Machine.Mread.text_fill_fetch_223',
    'Mochi.Machine.Mread.text_fill_cpu_223',
    'Mochi.Machine.Mread.text_fill_fetch_227',
    'Mochi.Machine.Mread.text_fill_cpu_227',
    'Mochi.Machine.Mread.text_fill_fetch_231',
    'Mochi.Machine.Mread.text_fill_cpu_231',
    'Mochi.Machine.Mread.text_fill_fetch_237',
    'Mochi.Machine.Mread.text_fill_cpu_237',
    'Mochi.Machine.Mread.text_fill_fetch_239',
    'Mochi.Machine.Mread.text_fill_cpu_239',
    'Mochi.Machine.Mread.text_fill_fetch_245',
    'Mochi.Machine.Mread.text_fill_cpu_245',
    'Mochi.Machine.Mread.text_fill_fetch_247',
    'Mochi.Machine.Mread.text_fill_cpu_247',
    'Mochi.Machine.Mread.text_fill_fetch_254',
    'Mochi.Machine.Mread.text_fill_cpu_254',
    'Mochi.Machine.Mread.text_fill_fetch_258',
    'Mochi.Machine.Mread.text_fill_cpu_258',
    'Mochi.Machine.Mread.text_fill_fetch_262',
    'Mochi.Machine.Mread.text_fill_cpu_262',
    'Mochi.Machine.Mread.text_fill_fetch_265',
    'Mochi.Machine.Mread.text_fill_cpu_265',
    'Mochi.Machine.Mread.text_fill_fetch_267',
    'Mochi.Machine.Mread.text_fill_cpu_267',
    'Mochi.Machine.Mread.text_fill_fetch_273',
    'Mochi.Machine.Mread.text_fill_cpu_273',
    'Mochi.Machine.Mread.text_fill_fetch_274',
    'Mochi.Machine.Mread.text_fill_cpu_274',
    'Mochi.Machine.Mread.text_fill_fetch_286',
    'Mochi.Machine.Mread.text_fill_cpu_286',
    'Mochi.Machine.Mread.text_fill_fetch_290',
    'Mochi.Machine.Mread.text_fill_cpu_290',
    'Mochi.Machine.Mread.text_fill_fetch_294',
    'Mochi.Machine.Mread.text_fill_cpu_294',
    'Mochi.Machine.Mread.text_fill_fetch_298',
    'Mochi.Machine.Mread.text_fill_cpu_298',
    'Mochi.Machine.Mread.text_fill_fetch_305',
    'Mochi.Machine.Mread.text_fill_cpu_305',
    'Mochi.Machine.Mread.text_fill_fetch_311',
    'Mochi.Machine.Mread.text_fill_cpu_311',
    'Mochi.Machine.Mread.text_fill_fetch_315',
    'Mochi.Machine.Mread.text_fill_cpu_315',
    'Mochi.Machine.Mread.text_fill_fetch_317',
    'Mochi.Machine.Mread.text_fill_cpu_317',
    'Mochi.Machine.Mread.text_fill_fetch_320',
    'Mochi.Machine.Mread.text_fill_cpu_320',
    'Mochi.Machine.Mread.text_fill_fetch_327',
    'Mochi.Machine.Mread.text_fill_cpu_327',
    'Mochi.Machine.Mread.text_fill_fetch_336',
    'Mochi.Machine.Mread.text_fill_cpu_336',
    'Mochi.Machine.Mread.text_fill_fetch_341',
    'Mochi.Machine.Mread.text_fill_cpu_341',
    'Mochi.Machine.Mread.text_fill_fetch_344',
    'Mochi.Machine.Mread.text_fill_cpu_344',
    'Mochi.Machine.Mread.text_fill_fetch_346',
    'Mochi.Machine.Mread.text_fill_cpu_346',
    'Mochi.Machine.Mread.text_fill_fetch_349',
    'Mochi.Machine.Mread.text_fill_cpu_349',
    'Mochi.Machine.Mread.text_fill_fetch_352',
    'Mochi.Machine.Mread.text_fill_cpu_352',
    'Mochi.Machine.Mread.text_fill_fetch_354',
    'Mochi.Machine.Mread.text_fill_cpu_354',
    'Mochi.Machine.Mread.text_fill_fetch_359',
    'Mochi.Machine.Mread.text_fill_cpu_359',
    'Mochi.Machine.Mread.text_fill_fetch_361',
    'Mochi.Machine.Mread.text_fill_cpu_361',
    'Mochi.Machine.Mread.text_fill_fetch_363',
    'Mochi.Machine.Mread.text_fill_cpu_363',
    'Mochi.Machine.Mread.text_fill_fetch_368',
    'Mochi.Machine.Mread.text_fill_cpu_368',
    'Mochi.Machine.Mread.text_fill_fetch_373',
    'Mochi.Machine.Mread.text_fill_cpu_373',
    'Mochi.Machine.Mread.text_fill_fetch_378',
    'Mochi.Machine.Mread.text_fill_cpu_378',
    'Mochi.Machine.Mread.text_fill_fetch_380',
    'Mochi.Machine.Mread.text_fill_cpu_380',
    'Mochi.Machine.Mread.text_fill_fetch_384',
    'Mochi.Machine.Mread.text_fill_cpu_384',
    'Mochi.Machine.Mread.text_fill_fetch_389',
    'Mochi.Machine.Mread.text_fill_cpu_389',
    'Mochi.Machine.Mread.text_fill_fetch_392',
    'Mochi.Machine.Mread.text_fill_cpu_392',
    'Mochi.Machine.Mread.text_fill_fetch_397',
    'Mochi.Machine.Mread.text_fill_cpu_397',
    'Mochi.Machine.Mread.text_fill_fetch_402',
    'Mochi.Machine.Mread.text_fill_cpu_402',
    'Mochi.Machine.Mread.text_fill_fetch_406',
    'Mochi.Machine.Mread.text_fill_cpu_406',
    'Mochi.Machine.Mread.text_fill_fetch_408',
    'Mochi.Machine.Mread.text_fill_cpu_408',
    'Mochi.Machine.Mread.text_fill_fetch_414',
    'Mochi.Machine.Mread.text_fill_cpu_414',
    'Mochi.Machine.Mread.text_fill_fetch_421',
    'Mochi.Machine.Mread.text_fill_cpu_421',
    'Mochi.Machine.Mread.text_fill_fetch_428',
    'Mochi.Machine.Mread.text_fill_cpu_428',
    'Mochi.Machine.Mread.text_fill_fetch_432',
    'Mochi.Machine.Mread.text_fill_cpu_432',
    'Mochi.Machine.Mread.text_fill_fetch_437',
    'Mochi.Machine.Mread.text_fill_cpu_437',
    'Mochi.Machine.Mread.text_fill_fetch_442',
    'Mochi.Machine.Mread.text_fill_cpu_442',
    'Mochi.Machine.Mread.text_fetch_reject_prefix',
    'Mochi.Machine.Mread.text_fetch_reject_first',
    'Mochi.Machine.Mread.text_divide_reject_prefix',
    'Mochi.Machine.Mread.text_stack_fill_decode_reject',
    'Mochi.Machine.Mread.text_stack_string_decode_reject',
    'Mochi.Machine.Mread.text_stack_divide_decode_reject',
    'Mochi.Machine.Mread.text_stack_fill_fetch_reject',
    'Mochi.Machine.Mread.text_stack_string_fetch_reject',
    'Mochi.Machine.Mread.text_stack_divide_fetch_reject',
    'Mochi.Machine.Mread.text_stack_cpu',
    'Mochi.Machine.Mread.text_stack_cpu_0',
    'Mochi.Machine.Mread.text_stack_cpu_1',
    'Mochi.Machine.Mread.text_stack_cpu_271',
    'Mochi.Machine.Mread.text_stack_cpu_272',
    'Mochi.Machine.Mread.text_stack_cpu_435',
    'Mochi.Machine.Mread.text_stack_cpu_436',
    'Mochi.Machine.Mread.text_boundary_scalar_rejected',
    'Mochi.Machine.Mread.text_boundary_divide_rejected',
    'Mochi.Machine.Mread.text_string_fetch_243',
    'Mochi.Machine.Mread.text_string_cpu_243',
    'Mochi.Machine.Mread.text_cpu_syscall',
    'Mochi.Machine.Mread.text_syscall_cpu_160',
    'Mochi.Machine.Mread.text_syscall_cpu_339',
    'Mochi.Machine.Mread.text_syscall_cpu_376',
    'Mochi.Machine.Mread.text_instruction_table',
    'Mochi.Machine.Mread.text_bit_branch_exec',
    'Mochi.Machine.Mread.text_prologue_registers',
    'Mochi.Machine.Mread.text_prologue_vectors',
    'Mochi.Machine.Mread.text_prologue_frame',
    'Mochi.Machine.Mread.text_prologue_exec',
    'Mochi.Machine.Mread.text_entry_exec',
    'Mochi.Machine.Mread.text_cell_escape_bit',
    'Mochi.Machine.Mread.text_cell_offset_word',
    'Mochi.Machine.Mread.text_cell_length_word',
    'Mochi.Machine.Mread.text_packed_span_spec',
    'Mochi.Machine.Mread.text_packed_values_exec',
    'Mochi.Machine.Mread.text_packed_store_44_exec',
    'Mochi.Machine.Mread.text_packed_store_48_exec',
    'Mochi.Machine.Mread.text_cell_latin_flag',
    'Mochi.Machine.Mread.text_latin_branch_exec',
    'Mochi.Machine.Mread.text_local_slots_disjoint',
    'Mochi.Machine.Mread.text_local_store_frame',
    'Mochi.Machine.Mread.text_local_stores_exec',
    'Mochi.Machine.Mread.text_packed_words_registers',
    'Mochi.Machine.Mread.text_packed_frame',
    'Mochi.Machine.Mread.text_packed_exec',
    'Mochi.Machine.Mread.text_packed_span_value',
    'Mochi.Machine.Mread.text_packed_words_refine_old',
    'Mochi.Machine.Mread.text_packed_entry_exec',
    'Mochi.Machine.Mread.text_packed_entry_refines_old',
    'Mochi.Machine.Mread.text_put_text_raw_spec',
    'Mochi.Machine.Mread.text_put_text_packed_raw_spec',
    'Mochi.Machine.Mread.text_raw_global_414_exec',
    'Mochi.Machine.Mread.text_raw_global_421_exec',
    'Mochi.Machine.Mread.text_raw_pop_435_exec',
    'Mochi.Machine.Mread.text_raw_pop_436_exec',
    'Mochi.Machine.Mread.text_raw_tail_jump_exec',
    'Mochi.Machine.Mread.text_raw_restore_prepare_exec',
    'Mochi.Machine.Mread.text_raw_restore_exec',
    'Mochi.Machine.Mread.text_raw_transfer_exec',
    'Mochi.Machine.Mread.text_prologue_rbx_word',
    'Mochi.Machine.Mread.text_prologue_rbp_word',
    'Mochi.Machine.Mread.text_forward_stack_words_disjoint',
    'Mochi.Machine.Mread.text_packed_saved_word_frame',
    'Mochi.Machine.Mread.text_packed_prologue_rbx_word',
    'Mochi.Machine.Mread.text_packed_prologue_rbp_word',
    'Mochi.Machine.Mread.text_packed_entry_frame',
    'Mochi.Machine.Mread.text_packed_raw_exec',
    'Mochi.Machine.Mread.text_packed_raw_refines_old',
    'Mochi.Machine.Mread.text_packed_raw_prefix_world',
    'Mochi.Machine.Mread.text_packed_raw_tail_distinct',
    'Mochi.Machine.Mread.text_packed_raw_prefix_derived_world',
    'Mochi.Machine.Mread.text_packed_raw_prefix_safe',
    'Mochi.Machine.Mread.text_packed_raw_prefix_witness',
    'Mochi.Machine.Mread.text_latin_step_append',
    'Mochi.Machine.Mread.text_latin_fold_append',
    'Mochi.Machine.Mread.text_latin_fold_accumulator',
    'Mochi.Machine.Mread.text_latin_fold_size_bounds',
    'Mochi.Machine.Mread.text_latin_old_size_bounds',
    'Mochi.Machine.Mread.text_latin_byte_load_exec',
    'Mochi.Machine.Mread.text_latin_byte_branch_exec',
    'Mochi.Machine.Mread.text_latin_ascii_count_exec',
    'Mochi.Machine.Mread.text_latin_ascii_byte_exec',
    'Mochi.Machine.Mread.text_byte_word_store_commute',
    'Mochi.Machine.Mread.text_word_store_overwrite',
    'Mochi.Machine.Mread.text_latin_count_address',
    'Mochi.Machine.Mread.text_latin_buffer_address',
    'Mochi.Machine.Mread.text_latin_counter_disjoint',
    'Mochi.Machine.Mread.text_latin_ascii_memory_eq',
    'Mochi.Machine.Mread.text_latin_ascii_count_word',
    'Mochi.Machine.Mread.text_latin_ascii_append_array',
    'Mochi.Machine.Mread.text_latin_ascii_memory_frame',
    'Mochi.Machine.Mread.text_latin_ascii_append_old_step',
    'Mochi.Machine.Mread.text_latin_ascii_exec',
    'Mochi.Machine.Mread.text_latin_ascii_refines_old_step',
    'Mochi.Machine.Mread.text_latin_shift_exec',
    'Mochi.Machine.Mread.text_latin_or_leading_exec',
    'Mochi.Machine.Mread.text_latin_shifted_low_word',
    'Mochi.Machine.Mread.text_latin_leading_exec',
    'Mochi.Machine.Mread.text_latin_next_count',
    'Mochi.Machine.Mread.text_latin_extended_memory_eq',
    'Mochi.Machine.Mread.text_latin_extended_append_old_step',
    'Mochi.Machine.Mread.text_latin_extended_count_word',
    'Mochi.Machine.Mread.text_latin_extended_memory_frame',
    'Mochi.Machine.Mread.text_latin_mask_exec',
    'Mochi.Machine.Mread.text_latin_or_continuation_exec',
    'Mochi.Machine.Mread.text_latin_continuation_exec',
    'Mochi.Machine.Mread.text_latin_leading_store_exec',
    'Mochi.Machine.Mread.text_latin_reload_exec',
    'Mochi.Machine.Mread.text_latin_extended_advance_exec',
    'Mochi.Machine.Mread.text_latin_extended_count_exec',
    'Mochi.Machine.Mread.text_latin_continuation_store_exec',
    'Mochi.Machine.Mread.text_latin_extended_back_exec',
    'Mochi.Machine.Mread.text_latin_low_byte_of_word',
    'Mochi.Machine.Mread.text_latin_count_after_leading',
    'Mochi.Machine.Mread.text_latin_second_byte_after_stores',
    'Mochi.Machine.Mread.text_latin_extended_exec',
    'Mochi.Machine.Mread.text_latin_extended_refines_old_step',
    'Mochi.Machine.Mread.text_latin_byte_exec',
    'Mochi.Machine.Mread.text_latin_byte_cut_distinct',
    'Mochi.Machine.Mread.text_latin_byte_world',
    'Mochi.Machine.Mread.text_latin_byte_safe',
    'Mochi.Machine.Mread.text_latin_byte_witness',
    'Mochi.Machine.Mread.text_latin_output_begin',
    'Mochi.Machine.Mread.text_latin_output_next',
    'Mochi.Machine.Mread.text_latin_output_flush',
    'Mochi.Machine.Mread.text_latin_output_done',
    'Mochi.Machine.Mread.text_latin_room_flag',
    'Mochi.Machine.Mread.text_latin_capacity_exec',
    'Mochi.Machine.Mread.text_latin_count_load_exec',
    'Mochi.Machine.Mread.text_latin_count_values_exec',
    'Mochi.Machine.Mread.text_latin_capacity_compare_exec',
    'Mochi.Machine.Mread.text_latin_capacity_branch_exec',
    'Mochi.Machine.Mread.text_latin_capacity_flags',
    'Mochi.Machine.Mread.text_latin_capacity_cut_distinct',
    'Mochi.Machine.Mread.text_latin_capacity_world',
    'Mochi.Machine.Mread.text_latin_capacity_safe',
    'Mochi.Machine.Mread.text_latin_capacity_witness',
    'Mochi.Machine.Mread.text_latin_flush_complete_world',
    'Mochi.Machine.Mread.text_latin_flush_complete_safe',
    'Mochi.Machine.Mread.text_latin_flush_complete_witness',
    'Mochi.Machine.Mread.TextLatinFlushResources.failure',
    'Mochi.Machine.Mread.text_latin_flush_exit_world',
    'Mochi.Machine.Mread.text_latin_flush_bad_response_world',
    'Mochi.Machine.Mread.TextLatinFlushResources.finish',
    'Mochi.Machine.Mread.text_latin_flush_loop_world',
    'Mochi.Machine.Mread.text_latin_flush_prepare_exec',
    'Mochi.Machine.Mread.text_latin_flush_exit_prepare_exec',
    'Mochi.Machine.Mread.text_latin_flush_response_exec',
    'Mochi.Machine.Mread.text_latin_flush_retry_exec',
    'Mochi.Machine.Mread.text_latin_flush_partial_response_exec',
    'Mochi.Machine.Mread.text_latin_flush_final_response_exec',
    'Mochi.Machine.Mread.text_latin_flush_finished_response_exec',
    'Mochi.Machine.Mread.text_wide_output_step',
    'Mochi.Machine.Mread.text_latin_flush_buffer_exec',
    'Mochi.Machine.Mread.text_latin_flush_padding_exec',
    'Mochi.Machine.Mread.text_latin_flush_number_exec',
    'Mochi.Machine.Mread.text_latin_flush_finish_exec',
    'Mochi.Machine.Mread.text_latin_iteration_exec',
    'Mochi.Machine.Mread.text_latin_source_advance_exec',
    'Mochi.Machine.Mread.text_latin_loop_guard_exec',
    'Mochi.Machine.Mread.text_latin_loop_tail_exec',
    'Mochi.Machine.Mread.text_latin_compare_exec',
    'Mochi.Machine.Mread.text_latin_not_equal_exec',
    'Mochi.Machine.Mread.text_latin_sub_zero_flag',
    'Mochi.Machine.Mread.text_latin_pointer_finished',
    'Mochi.Machine.Mread.text_latin_return_exec',
    'Mochi.Machine.Mread.text_latin_stack_release_exec',
    'Mochi.Machine.Mread.text_latin_pop_271_exec',
    'Mochi.Machine.Mread.text_latin_pop_272_exec',
    'Mochi.Machine.Mread.text_latin_ret_exec',
    'Mochi.Machine.Mread.text_latin_stream_start_eq_body',
    'Mochi.Machine.Mread.text_latin_body_world',
    'Mochi.Machine.Mread.text_latin_body_safe',
    'Mochi.Machine.Mread.text_latin_body_witness',
    'Mochi.Machine.Mread.StringFrame.trans',
    'Mochi.Machine.Mread.TextLatinIterationResult.byteState',
    'Mochi.Machine.Mread.text_latin_byte_tail_world',
    'Mochi.Machine.Mread.text_latin_complete_world',
    'Mochi.Machine.Mread.text_latin_complete_safe',
    'Mochi.Machine.Mread.text_latin_complete_witness',
    'Mochi.Machine.Mread.text_latin_flush_byte_world',
    'Mochi.Machine.Mread.TextLatinByteResult.callerFrame',
    'Mochi.Machine.Mread.TextLatinIterationResult.callerFrame',
    'Mochi.Machine.Mread.TextLatinByteResult.sourceRegisters',
    'Mochi.Machine.Mread.TextLatinIterationResult.sourceRegisters',
    'Mochi.Machine.Mread.text_latin_full_byte_world',
    'Mochi.Machine.Mread.TextLatinIterationResult.slots',
    'Mochi.Machine.Mread.text_latin_iteration_world',
    'Mochi.Machine.Mread.text_latin_iteration_safe',
    'Mochi.Machine.Mread.text_latin_iteration_witness',
    'Mochi.Machine.Mread.text_latin_loop_tail_cut_distinct',
    'Mochi.Machine.Mread.text_latin_loop_tail_world',
    'Mochi.Machine.Mread.text_latin_loop_tail_safe',
    'Mochi.Machine.Mread.text_latin_loop_tail_witness',
    'Mochi.Machine.Mread.text_latin_output_state_eq_byte_state',
    'Mochi.Machine.Mread.text_latin_flush_step_trace',
    'Mochi.Machine.Mread.text_latin_return_cursor_world',
    'Mochi.Machine.Mread.StringFrame.savedWord',
    'Mochi.Machine.Mread.text_latin_slots_store',
    'Mochi.Machine.Mread.text_latin_ascii_slots',
    'Mochi.Machine.Mread.text_latin_extended_slots',
    'Mochi.Machine.Mread.TextLatinByteResult.slots',
    'Mochi.Machine.Mread.text_latin_source_byte',
    'Mochi.Machine.Mread.text_latin_source_advance',
    'Mochi.Machine.Mread.text_latin_current_slots',
    'Mochi.Machine.Mread.text_latin_pending_word',
    'Mochi.Machine.Mread.text_latin_next_pending_bound',
    'Mochi.Machine.Mread.TextLatinCursor.currentCode',
    'Mochi.Machine.Mread.TextLatinCursor.currentSource',
    'Mochi.Machine.Mread.TextLatinCursor.currentByte',
    'Mochi.Machine.Mread.TextLatinCursor.next',
    'Mochi.Machine.Mread.text_latin_stream_loop_world',
    'Mochi.Machine.Mread.text_latin_fold_from_accumulator',
    'Mochi.Machine.Mread.text_latin_stream_next',
    'Mochi.Machine.Mread.text_latin_stream_failure',
})
generic.update({
    'Mochi.Machine.Mread.text_latin_advice_advance_exec',
    'Mochi.Machine.Mread.text_latin_advice_advance_world',
    'Mochi.Machine.Mread.text_latin_advice_begin_exec',
    'Mochi.Machine.Mread.text_latin_advice_begin_world',
    'Mochi.Machine.Mread.text_latin_advice_clear_exec',
    'Mochi.Machine.Mread.text_latin_advice_clear_world',
    'Mochi.Machine.Mread.text_latin_advice_complete_world',
    'Mochi.Machine.Mread.text_latin_advice_complete_safe',
    'Mochi.Machine.Mread.text_latin_advice_complete_witness',
    'Mochi.Machine.Mread.text_latin_advice_opened_address',
    'Mochi.Machine.Mread.text_latin_advice_count_exec',
    'Mochi.Machine.Mread.text_latin_advice_syscall_world',
    'Mochi.Machine.Mread.text_latin_advice_index_exec',
    'Mochi.Machine.Mread.text_latin_advice_entry_world',
    'Mochi.Machine.Mread.text_latin_advice_immediate_exec',
    'Mochi.Machine.Mread.text_latin_advice_increment_exec',
    'Mochi.Machine.Mread.TextAdviceFrame.refl',
    'Mochi.Machine.Mread.TextAdviceFrame.finish',
    'Mochi.Machine.Mread.text_latin_advice_lea_exec',
    'Mochi.Machine.Mread.text_latin_advice_loop_world',
    'Mochi.Machine.Mread.text_latin_advice_loop_safe',
    'Mochi.Machine.Mread.text_latin_advice_loop_witness',
    'Mochi.Machine.Mread.text_latin_advice_loop_guard_exec',
    'Mochi.Machine.Mread.text_latin_advice_map_args_exec',
    'Mochi.Machine.Mread.text_advice_counter_shift',
    'Mochi.Machine.Mread.text_advice_count_shift',
    'Mochi.Machine.Mread.text_advice_opened_shift',
    'Mochi.Machine.Mread.text_advice_count_word',
    'Mochi.Machine.Mread.text_advice_descriptors',
    'Mochi.Machine.Mread.text_advice_cleared_word',
    'Mochi.Machine.Mread.text_advice_slot_address',
    'Mochi.Machine.Mread.text_advice_index_next',
    'Mochi.Machine.Mread.text_latin_advice_one_world',
    'Mochi.Machine.Mread.text_latin_advice_prepare_world',
    'Mochi.Machine.Mread.text_latin_advice_setup_exec',
    'Mochi.Machine.Mread.text_latin_advice_empty_guard_exec',
    'Mochi.Machine.Mread.text_latin_advice_through_world',
    'Mochi.Machine.Mread.text_latin_good_bounds_exec',
    'Mochi.Machine.Mread.text_latin_bad_length_exec',
    'Mochi.Machine.Mread.text_latin_size_load_exec',
    'Mochi.Machine.Mread.text_latin_length_compare_exec',
    'Mochi.Machine.Mread.text_latin_length_branch_exec',
    'Mochi.Machine.Mread.text_latin_offset_load_exec',
    'Mochi.Machine.Mread.text_latin_remaining_exec',
    'Mochi.Machine.Mread.text_latin_offset_compare_exec',
    'Mochi.Machine.Mread.text_latin_offset_branch_exec',
    'Mochi.Machine.Mread.text_latin_good_bounds_world',
    'Mochi.Machine.Mread.text_latin_empty_decoder',
    'Mochi.Machine.Mread.text_latin_empty_world',
    'Mochi.Machine.Mread.text_latin_empty_safe',
    'Mochi.Machine.Mread.text_latin_empty_witness',
    'Mochi.Machine.Mread.text_latin_from_span_world',
    'Mochi.Machine.Mread.text_latin_from_span_safe',
    'Mochi.Machine.Mread.text_latin_from_span_witness',
    'Mochi.Machine.Mread.text_latin_prefix_world',
    'Mochi.Machine.Mread.text_latin_prefix_safe',
    'Mochi.Machine.Mread.text_latin_prefix_witness',
    'Mochi.Machine.Mread.TextLatinPrefixResult.memory',
    'Mochi.Machine.Mread.TextLatinPrefixResult.streamResources',
    'Mochi.Machine.Mread.TextLatinPrefixResult.countWord',
    'Mochi.Machine.Mread.TextLatinPrefixResult.pendingAt',
    'Mochi.Machine.Mread.TextLatinPrefixResult.slots',
    'Mochi.Machine.Mread.TextLatinPrefixResult.savedWord',
    'Mochi.Machine.Mread.TextLatinCursor.rebase',
    'Mochi.Machine.Mread.TextLatinCompleteResult.rebase',
    'Mochi.Machine.Mread.TextLatinPrefixResult.memoryFrame',
    'Mochi.Machine.Mread.TextLatinPrefixResult.restoredFrame',
    'Mochi.Machine.Mread.text_latin_bad_offset_exec',
    'Mochi.Machine.Mread.text_latin_setup_exec',
    'Mochi.Machine.Mread.text_latin_initial_guard',
    'Mochi.Machine.Mread.text_latin_empty_guard',
    'Mochi.Machine.Mread.text_latin_pointer_load_exec',
    'Mochi.Machine.Mread.text_latin_buffer_address_exec',
    'Mochi.Machine.Mread.text_latin_pointer_values_exec',
    'Mochi.Machine.Mread.text_latin_source_compare_exec',
    'Mochi.Machine.Mread.text_latin_source_branch_exec',
    'Mochi.Machine.Mread.text_latin_setup_cut_distinct',
    'Mochi.Machine.Mread.text_latin_setup_world',
    'Mochi.Machine.Mread.text_latin_setup_safe',
    'Mochi.Machine.Mread.text_latin_setup_witness',
    'Mochi.Machine.Mread.text_put_text_latin_spec',
    'Mochi.Machine.Mread.text_put_text_latin_damage_spec',
    'Mochi.Machine.Mread.text_latin_tick_dispatch_exec',
    'Mochi.Machine.Mread.text_latin_counter_add_exec',
    'Mochi.Machine.Mread.text_latin_counter_load_exec',
    'Mochi.Machine.Mread.text_latin_counter_store_exec',
    'Mochi.Machine.Mread.text_latin_touched_code_disjoint',
    'Mochi.Machine.Mread.text_latin_counter_guard_exec',
    'Mochi.Machine.Mread.text_latin_tick_memory_frame',
    'Mochi.Machine.Mread.text_latin_tick_code_preserved',
    'Mochi.Machine.Mread.text_latin_tick_pointer_preserved',
    'Mochi.Machine.Mread.text_latin_tick_complete_world',
    'Mochi.Machine.Mread.text_latin_tick_complete_safe',
    'Mochi.Machine.Mread.text_latin_tick_complete_witness',
    'Mochi.Machine.Mread.text_latin_tick_counter_bounded',
})

generic.update({
    'Mochi.Machine.Mread.text_advice_maps_memory_frame',
    'Mochi.Machine.Mread.text_escaped_call_exec',
    'Mochi.Machine.Mread.SpanReturn.textOffsetWord',
    'Mochi.Machine.Mread.SpanReturn.textLengthWord',
    'Mochi.Machine.Mread.SpanReturn.textCallerFrame',
    'Mochi.Machine.Mread.text_escaped_flag_exec',
    'Mochi.Machine.Mread.text_escaped_dispatch_exec',
    'Mochi.Machine.Mread.text_escaped_encoding_world',
    'Mochi.Machine.Mread.text_escaped_encoding_safe',
    'Mochi.Machine.Mread.text_escaped_encoding_witness',
    'Mochi.Machine.Mread.text_escaped_entry_exec',
    'Mochi.Machine.Mread.text_escaped_prefix_world',
    'Mochi.Machine.Mread.text_escaped_prefix_safe',
    'Mochi.Machine.Mread.text_escaped_prefix_witness',
    'Mochi.Machine.Mread.TextEscapedLatinHeap.oldText',
    'Mochi.Machine.Mread.text_escaped_latin_world',
    'Mochi.Machine.Mread.text_escaped_latin_safe',
    'Mochi.Machine.Mread.text_escaped_latin_witness',
    'Mochi.Machine.Mread.TextEscapedLatinHeap.toSpan',
    'Mochi.Machine.Mread.text_escaped_call_memory',
    'Mochi.Machine.Mread.TextEscapedEntryInputs.callCode',
    'Mochi.Machine.Mread.text_escaped_span_stack',
    'Mochi.Machine.Mread.text_escaped_args_exec',
    'Mochi.Machine.Mread.SpanReturn.dispatched',
    'Mochi.Machine.Mread.text_escaped_resume_world',
    'Mochi.Machine.Mread.SpanReturn.textRbxWord',
    'Mochi.Machine.Mread.SpanReturn.textRbpWord',
    'Mochi.Machine.Mread.SpanReturn.textReturnWord',
    'Mochi.Machine.Mread.text_escaped_saved_word_frame',
    'Mochi.Machine.Mread.text_escaped_saved_rbx_word',
    'Mochi.Machine.Mread.text_escaped_saved_rbp_word',
    'Mochi.Machine.Mread.text_escaped_caller_return_word',
    'Mochi.Machine.Mread.text_escaped_span_output_spec',
    'Mochi.Machine.Mread.text_escaped_span_world',
    'Mochi.Machine.Mread.text_escaped_span_safe',
    'Mochi.Machine.Mread.text_escaped_span_witness',
    'Mochi.Machine.Mread.text_escaped_words_exec',
    'Mochi.Machine.Mread.TextLatinGlobals.frame',
    'Mochi.Machine.Mread.TextLatinGlobals.toPrefix',
    'Mochi.Machine.Mread.TextLatinStreamResources.memoryFrame',
    'Mochi.Machine.Mread.TextLatinSlots.memoryFrame',
    'Mochi.Machine.Mread.text_latin_pending_memory_frame',
    'Mochi.Machine.Mread.TextLatinPrefixInputs.congr',
    'Mochi.Machine.Mread.TextLatinStreamResources.congr',
    'Mochi.Machine.Mread.TextLatinSpanInputs.congr',
    'Mochi.Machine.Mread.TextLatinCompleteResult.originalCaller',
    'Mochi.Machine.Mread.TextLatinCursor.restrict',
    'Mochi.Machine.Mread.TextLatinCompleteResult.restrict',
    'Mochi.Machine.Mread.text_packed_latin_world',
    'Mochi.Machine.Mread.text_packed_latin_safe',
    'Mochi.Machine.Mread.text_packed_latin_witness',
    'Mochi.Machine.Mread.text_put_text_packed_latin_spec',
    'Mochi.Machine.Mread.TextPackedLatinResources.oldText',
    'Mochi.Machine.Mread.text_packed_latin_refines_world',
    'Mochi.Machine.Mread.text_packed_latin_refines_safe',
    'Mochi.Machine.Mread.text_packed_latin_refines_witness',
    'Mochi.Machine.Mread.TextPackedLatinResources.toSpan',
    'Mochi.Machine.Mread.TextPackedLatinResources.offsetValue',
    'Mochi.Machine.Mread.TextPackedLatinResources.lengthValue',
    'Mochi.Machine.Mread.text_packed_return_stack',
    'Mochi.Machine.Mread.TextPackedLatinReady.returnFrame',
    'Mochi.Machine.Mread.TextLatinCompleteResult.packedEntry',
    'Mochi.Machine.Mread.text_packed_latin_prefix_world',
    'Mochi.Machine.Mread.text_packed_offset_word',
    'Mochi.Machine.Mread.text_packed_length_word',
    'Mochi.Machine.Mread.text_prologue_return_pointer',
    'Mochi.Machine.Mread.text_prologue_return_word',
    'Mochi.Machine.Mread.text_packed_return_word_frame',
    'Mochi.Machine.Mread.text_packed_prologue_return_word',
    'Mochi.Machine.Mread.text_saved_owner_retained',
    'Mochi.Machine.Mread.text_saved_owner_word',
    'Mochi.Machine.Mread.text_saved_owner_separate',
    'Mochi.Machine.Mread.text_escaped_bit_spec',
    'Mochi.Machine.Mread.text_escaped_span_word_bounds',
    'Mochi.Machine.Mread.damaged_initial_read_registers',
    'Mochi.Machine.Mread.SpanWorldInputs.congr',
    'Mochi.Machine.Mread.SpanReturn.rebaseCaller',
    'Mochi.Machine.Mread.text_span_valid_world',
    'Mochi.Machine.Mread.text_span_valid_safe',
    'Mochi.Machine.Mread.text_span_valid_witness',
    'Mochi.Machine.Mread.text_store_memory_frame',
})

generic.update({
    'Mochi.Machine.Mread.TextAdviceReadResources.frame',
    'Mochi.Machine.Mread.text_advice_pending_shift',
    'Mochi.Machine.Mread.text_escaped_raw_chunks_world',
    'Mochi.Machine.Mread.text_escaped_raw_chunks_safe',
    'Mochi.Machine.Mread.text_escaped_raw_chunks_witness',
    'Mochi.Machine.Mread.text_escaped_raw_heap_frame',
    'Mochi.Machine.Mread.text_escaped_raw_positive_world',
    'Mochi.Machine.Mread.text_escaped_raw_positive_safe',
    'Mochi.Machine.Mread.text_escaped_raw_positive_witness',
    'Mochi.Machine.Mread.text_escaped_raw_prefix_world',
    'Mochi.Machine.Mread.text_escaped_raw_prefix_safe',
    'Mochi.Machine.Mread.text_escaped_raw_prefix_witness',
    'Mochi.Machine.Mread.text_escaped_raw_zero_world',
    'Mochi.Machine.Mread.text_escaped_raw_zero_safe',
    'Mochi.Machine.Mread.text_escaped_raw_zero_witness',
    'Mochi.Machine.Mread.text_raw_tail_stack_address',
    'Mochi.Machine.Mread.text_escaped_raw_slice_slots',
    'Mochi.Machine.Mread.text_packed_raw_chunks_world',
    'Mochi.Machine.Mread.text_packed_raw_chunks_safe',
    'Mochi.Machine.Mread.text_packed_raw_chunks_witness',
    'Mochi.Machine.Mread.TextPackedRawEntryInputs.prefixWorld',
    'Mochi.Machine.Mread.text_packed_raw_positive_world',
    'Mochi.Machine.Mread.text_packed_raw_positive_safe',
    'Mochi.Machine.Mread.text_packed_raw_positive_witness',
    'Mochi.Machine.Mread.text_packed_raw_zero_world',
    'Mochi.Machine.Mread.text_packed_raw_zero_safe',
    'Mochi.Machine.Mread.text_packed_raw_zero_witness',
    'Mochi.Machine.Mread.text_raw_advised_result',
    'Mochi.Machine.Mread.text_raw_chunks_result',
    'Mochi.Machine.Mread.text_raw_transfer_world',
    'Mochi.Machine.Mread.text_raw_transfer_safe',
    'Mochi.Machine.Mread.text_raw_transfer_witness',
    'Mochi.Machine.Mread.text_slice_chunks_world',
    'Mochi.Machine.Mread.text_slice_chunks_safe',
    'Mochi.Machine.Mread.text_slice_chunks_witness',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.heapFrame',
    'Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.heapFrame',
    'Mochi.Machine.Mread.PutSliceChunkOriginalInputs.heapFrame',
    'Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.congr',
    'Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.congr',
    'Mochi.Machine.Mread.PutSliceChunkOriginalInputs.congr',
    'Mochi.Machine.Mread.PutSliceZeroInputs.congr',
    'Mochi.Machine.Mread.text_slice_positive_world',
    'Mochi.Machine.Mread.text_slice_positive_safe',
    'Mochi.Machine.Mread.text_slice_positive_witness',
    'Mochi.Machine.Mread.StringFrame.pushed',
    'Mochi.Machine.Mread.StringFrame.slicePrologue',
    'Mochi.Machine.Mread.text_slice_prologue_memory',
    'Mochi.Machine.Mread.byte_return_original_caller',
    'Mochi.Machine.Mread.BufferedSliceReturn.originalCaller',
    'Mochi.Machine.Mread.TextPackedRawReady.callerFrame',
    'Mochi.Machine.Mread.text_slice_zero_buffered_world',
    'Mochi.Machine.Mread.PutSliceZeroInputs.heapFrame',
    'Mochi.Machine.Mread.text_slice_zero_world',
    'Mochi.Machine.Mread.text_slice_zero_safe',
    'Mochi.Machine.Mread.text_slice_zero_witness',
})

generic.update({
    'Mochi.Machine.Mread.text_narrow_cpu_block_world',
    'Mochi.Machine.Mread.text_narrow_machine_witness',
    'Mochi.Machine.Mread.text_narrow_eventually_witness',
    'Mochi.Machine.Mread.text_span_complete_narrow_world',
    'Mochi.Machine.Mread.text_span_complete_narrow_safe',
    'Mochi.Machine.Mread.text_span_complete_narrow_witness',
    'Mochi.Machine.Mread.text_escaped_narrow_prefix_world',
    'Mochi.Machine.Mread.text_escaped_narrow_prefix_safe',
    'Mochi.Machine.Mread.text_escaped_narrow_prefix_witness',
    'Mochi.Machine.Mread.text_escaped_whole_span_narrow_world',
    'Mochi.Machine.Mread.text_escaped_whole_span_narrow_safe',
    'Mochi.Machine.Mread.text_escaped_whole_span_narrow_witness',
    'Mochi.Machine.Mread.read_bind_error',
    'Mochi.Machine.Mread.text_put_text_span_error_spec',
    'Mochi.Machine.Mread.text_escaped_decode_narrow_world',
    'Mochi.Machine.Mread.text_escaped_decode_narrow_safe',
    'Mochi.Machine.Mread.text_escaped_decode_narrow_witness',
    'Mochi.Machine.Mread.Syscall.wide_linux_output_write_bound_iff_old',
    'Mochi.Machine.Mread.Syscall.output_external_wide_write_bound',
    'Mochi.Machine.Mread.text_output_step_write_bound',
    'Mochi.Machine.Mread.text_output_exit_step',
    'Mochi.Machine.Mread.text_kernel_cpu_runs',
    'Mochi.Machine.Mread.text_kernel_cpu_block_world',
    'Mochi.Machine.Mread.text_error_cpu_block_world',
    'Mochi.Machine.Mread.text_flush_exit_world',
    'Mochi.Machine.Mread.text_flush_bad_response_world',
    'Mochi.Machine.Mread.text_flush_r8_failure_world',
    'Mochi.Machine.Mread.text_flush_r8_finish_world',
    'Mochi.Machine.Mread.text_flush_r8_loop_world',
    'Mochi.Machine.Mread.text_flush_r8_complete_world',
    'Mochi.Machine.Mread.text_flush_r8_complete_safe',
    'Mochi.Machine.Mread.text_flush_r8_complete_witness',
    'Mochi.Machine.Mread.text_die3_failure_exit_world',
    'Mochi.Machine.Mread.text_die3_failed_write_world',
    'Mochi.Machine.Mread.text_die3_normal_exit_world',
    'Mochi.Machine.Mread.text_error_write_failure',
    'Mochi.Machine.Mread.text_error_write_finish',
    'Mochi.Machine.Mread.text_error_write_loop_world',
    'Mochi.Machine.Mread.text_error_write_nonempty_world',
    'Mochi.Machine.Mread.text_error_write_nonempty_safe',
    'Mochi.Machine.Mread.text_error_write_nonempty_witness',
    'Mochi.Machine.Mread.text_string_cpu_runs',
    'Mochi.Machine.Mread.text_string_cpu_block_world',
    'Mochi.Machine.Mread.text_put_string_capacity_world',
    'Mochi.Machine.Mread.text_put_string_tail_world',
    'Mochi.Machine.Mread.text_put_string_insert_world',
    'Mochi.Machine.Mread.text_put_string_capacity_input_world',
    'Mochi.Machine.Mread.text_put_string_tail_input_world',
    'Mochi.Machine.Mread.text_error_string_short_byte_world',
    'Mochi.Machine.Mread.text_error_string_byte_world',
    'Mochi.Machine.Mread.text_error_string_tail_loop_world',
    'Mochi.Machine.Mread.text_error_string_guard_loop_world',
    'Mochi.Machine.Mread.text_error_string_pending_return_mapped_world',
    'Mochi.Machine.Mread.text_error_string_ready_return_mapped_world',
    'Mochi.Machine.Mread.text_error_string_small_mapped_world',
    'Mochi.Machine.Mread.text_put_char_short_world',
    'Mochi.Machine.Mread.text_die3_byte_call_world',
    'Mochi.Machine.Mread.text_die3_fixed_suffix_world',
    'Mochi.Machine.Mread.text_die3_suffix_write_world',
    'Mochi.Machine.Mread.text_die3_string_call_mapped_world',
    'Mochi.Machine.Mread.text_die3_string_write_world',
    'Mochi.Machine.Mread.text_die3_flush_call_world',
    'Mochi.Machine.Mread.text_die3_flush_call_safe',
    'Mochi.Machine.Mread.text_die3_flush_call_witness',
    'Mochi.Machine.Mread.text_die3_fixed_world',
    'Mochi.Machine.Mread.text_die3_initial_fixed_world',
    'Mochi.Machine.Mread.text_die3_initial_fixed_safe',
    'Mochi.Machine.Mread.text_die3_initial_fixed_witness',
    'Mochi.Machine.Mread.text_damaged_complete_world',
    'Mochi.Machine.Mread.text_span_cpu_block_world',
    'Mochi.Machine.Mread.text_damaged_world',
    'Mochi.Machine.Mread.text_damaged_safe',
    'Mochi.Machine.Mread.text_damaged_witness',
    'Mochi.Machine.Mread.text_damaged_initial_world',
    'Mochi.Machine.Mread.text_damaged_initial_safe',
    'Mochi.Machine.Mread.text_damaged_initial_witness',
    'Mochi.Machine.Mread.text_span_short_damage_world',
    'Mochi.Machine.Mread.text_span_short_damage_safe',
    'Mochi.Machine.Mread.text_span_short_damage_witness',
    'Mochi.Machine.Mread.text_span_short_damage_refines_world',
    'Mochi.Machine.Mread.text_span_long_damage_world',
    'Mochi.Machine.Mread.text_span_long_damage_safe',
    'Mochi.Machine.Mread.text_span_long_damage_witness',
    'Mochi.Machine.Mread.text_span_long_damage_refines_world',
    'Mochi.Machine.Mread.text_span_complete_world',
    'Mochi.Machine.Mread.text_span_complete_safe',
    'Mochi.Machine.Mread.text_span_complete_witness',
    'Mochi.Machine.Mread.text_escaped_whole_span_world',
    'Mochi.Machine.Mread.text_escaped_whole_span_safe',
    'Mochi.Machine.Mread.text_escaped_whole_span_witness',
    'Mochi.Machine.Mread.text_escaped_decode_world',
    'Mochi.Machine.Mread.text_escaped_decode_safe',
    'Mochi.Machine.Mread.text_escaped_decode_witness',
    'Mochi.Machine.Mread.text_damage_call_exec',
    'Mochi.Machine.Mread.text_damage_target_distinct',
    'Mochi.Machine.Mread.text_damage_call_resources_exec',
    'Mochi.Machine.Mread.text_latin_bad_length_world',
    'Mochi.Machine.Mread.text_latin_bad_offset_world',
    'Mochi.Machine.Mread.text_put_text_latin_rejected_spec',
    'Mochi.Machine.Mread.text_latin_rejected_refines_world',
    'Mochi.Machine.Mread.text_latin_rejected_refines_safe',
    'Mochi.Machine.Mread.text_latin_rejected_refines_witness',
    'Mochi.Machine.Mread.TextDamageResources.congr',
    'Mochi.Machine.Mread.text_packed_latin_rejected_world',
    'Mochi.Machine.Mread.text_packed_latin_rejected_safe',
    'Mochi.Machine.Mread.text_packed_latin_rejected_witness',
    'Mochi.Machine.Mread.text_span_cells_slot_exec',
    'Mochi.Machine.Mread.text_span_valid_slot_exec',
    'Mochi.Machine.Mread.text_span_slot_refines_exec',
    'Mochi.Machine.Mread.text_span_valid_slot_world',
    'Mochi.Machine.Mread.text_escaped_span_slot_world',
    'Mochi.Machine.Mread.text_escaped_resume_memory_world',
    'Mochi.Machine.Mread.text_escaped_encoding_slot_world',
    'Mochi.Machine.Mread.DamagedInitialResources.stableFrame',
    'Mochi.Machine.Mread.damaged_initial_read_stack',
    'Mochi.Machine.Mread.TextEscapedDamageHeap.toDamage',
    'Mochi.Machine.Mread.text_escaped_latin_rejected_world',
    'Mochi.Machine.Mread.text_escaped_latin_rejected_safe',
    'Mochi.Machine.Mread.text_escaped_latin_rejected_witness',
    'Mochi.Machine.Mread.text_slice_damage_world',
    'Mochi.Machine.Mread.text_slice_damage_safe',
    'Mochi.Machine.Mread.text_slice_damage_witness',
    'Mochi.Machine.Mread.PutSliceDamageInputs.congr',
    'Mochi.Machine.Mread.text_packed_raw_rejected_world',
    'Mochi.Machine.Mread.text_packed_raw_rejected_safe',
    'Mochi.Machine.Mread.text_packed_raw_rejected_witness',
    'Mochi.Machine.Mread.text_escaped_actual_call_word',
    'Mochi.Machine.Mread.text_escaped_raw_damage_slots',
    'Mochi.Machine.Mread.text_raw_damage_base',
    'Mochi.Machine.Mread.text_raw_tail_original_stack',
    'Mochi.Machine.Mread.text_raw_tail_damage_handler',
    'Mochi.Machine.Mread.text_escaped_raw_rejected_world',
    'Mochi.Machine.Mread.text_escaped_raw_rejected_safe',
    'Mochi.Machine.Mread.text_escaped_raw_rejected_witness',
})

for path, expected in [(out / 'axioms.log', generic), (out / 'elf.log', artifact)]:
    text = path.read_text()
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))$",
        text, re.M)
    if len(reports) != len(expected) or {name for name, _, _ in reports} != expected:
        raise SystemExit(f'incomplete reader axiom audit in {path.name}')
    for name, axioms, _ in reports:
        used = {axiom.strip() for axiom in axioms.split(',') if axiom.strip()}
        if used - {'propext', 'Classical.choice', 'Quot.sound'}:
            raise SystemExit(f'unapproved reader axioms in {name}: {used}')
    print(f'Reader standard-axiom audit passed ({len(reports)} reports in {path.name})')
PY

for invocation in 'word rd_u64.part.0.isra.0' 'cell cell.part.0' 'memcpy memcpy' 'memset memset' 'rows rows' 'need_count need_count' 'parse parse_u64.part.0' 'line line_of' 'flush flush_out' 'put_char put_ch' 'put_string put_str' 'put_number put_u64' 'span span_of.part.0' 'die3 die3' 'die die' 'damaged damaged' 'put_slice put_slice.isra.0' 'put_text put_text'; do
  read -r stem symbol <<< "$invocation"
  python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mread.elf" "$symbol" \
    "$out/mread-$stem.bin" --objdump-json "$out/$stem.json"
  nice "$lake" env lean --run CrossCheck.lean "mread_$stem" "$out/$stem.json"
done
python3 - "$out" "$repo/tools" <<'PY'
import json
import sys
from pathlib import Path

out = Path(sys.argv[1])
sys.path.insert(0, sys.argv[2])
from kraken_elf_certificate import search_hints

for stem in ['word', 'cell', 'memcpy', 'memset', 'rows', 'need_count', 'parse', 'line', 'flush', 'put_char', 'put_string', 'put_number', 'span', 'die3', 'die', 'damaged', 'put_slice', 'put_text']:
    changed = bytearray((out / f'mread-{stem}.bin').read_bytes())
    changed[-1] ^= 1
    (out / f'{stem}-changed.bin').write_bytes(changed)
    rows = json.loads((out / f'{stem}.json').read_text())
    rows[0]['text'] = 'nop'
    (out / f'{stem}-changed.json').write_text(json.dumps(rows) + '\n')
rows = json.loads((out / 'cell.json').read_text())
lea = next(row for row in rows if row['pc'] == 10)
original = lea['text']
changes = {
    'displacement': original.replace('0x10', '0x18'),
    'scale': original.replace(',8)', ',4)'),
    'index': original.replace('%rsi', '%rdi', 1),
    'destination': original.rsplit('%rsi', 1)[0] + '%rax',
    'base': original.replace('(,', '(%rax,'),
}
for field, changed in changes.items():
    if changed == original:
        raise SystemExit(f'index-only LEA mutation missed {field}')
    lea['text'] = changed
    (out / f'cell-lea-{field}.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'memcpy.json').read_text())
for field, pc, before, after in [
    ('load-register', 16, '%ecx', '%edx'),
    ('store-register', 20, '%cl', '%dl'),
    ('increment', 23, '$0x1', '$0x2'),
    ('result', 32, '%rdi', '%rsi'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'copy mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'memcpy-{field}.json').write_text(json.dumps(rows) + '\n')
rows = json.loads(json.dumps(original))
next(row for row in rows if row['pc'] == 30)['target'] = 17
(out / 'memcpy-target.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'memset.json').read_text())
for field, pc, before, after in [
    ('move-source', 33, '%esi', '%edi'),
    ('move-destination', 33, '%xmm0', '%xmm1'),
    ('broadcast-source', 44, '%xmm0', '%xmm1'),
    ('broadcast-destination', 44, '%ymm0', '%ymm1'),
    ('store-source', 61, '%ymm0', '%ymm1'),
    ('store-address', 61, '%rdi', '%rsi'),
    ('store-displacement', 88, '-0x20', '-0x10'),
    ('vector-increment', 84, '$0x40', '$0x20'),
    ('complement', 117, '%rdx', '%rcx'),
    ('upper-clear', 202, 'vzeroupper', 'vzeroall'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'fill mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'memset-{field}.json').write_text(json.dumps(rows) + '\n')
rows = json.loads(json.dumps(original))
next(row for row in rows if row['pc'] == 55)['target'] = 81
(out / 'memset-target.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'rows.json').read_text())
for field, pc, before, after in [
    ('divisor', 41, '%rcx', '%rbx'),
    ('width', 41, '%rcx', '%ecx'),
    ('shift', 21, '$0x3', '$0x2'),
    ('capacity', 25, '$0x2', '$0x1'),
    ('header', 16, '$0x8', '$0x10'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'rows mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'rows-{field}.json').write_text(json.dumps(rows) + '\n')
for field, pc in [('branch-target', 37), ('header-call', 29), ('damage-call', 51)]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    (out / f'rows-{field}.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'need_count.json').read_text())
for field, pc, before, after in [
    ('size-offset', 0, '0x8', '0x10'),
    ('short-limit', 4, '$0xf', '$0xe'),
    ('header-offset', 13, '$0x8', '$0x10'),
    ('capacity-shift', 18, '$0x3', '$0x2'),
    ('capacity-subtract', 22, '$0x2', '$0x1'),
    ('count-source', 31, '%rax', '%rcx'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'count validation mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'need_count-{field}.json').write_text(json.dumps(rows) + '\n')
for field, pc in [('branch-target', 34), ('word-target', 26), ('damage-target', 37)]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    (out / f'need_count-{field}.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'parse.json').read_text())
for field, pc, before, after in [
    ('input', 0, '%rdi', '%rsi'),
    ('test', 8, '%al,%al', '%al,%cl'),
    ('reciprocal', 12, '0xcccccccccccccccd', '0xcccccccccccccccc'),
    ('byte-extension', 32, 'movsbl', 'movzbl'),
    ('word-extension', 38, 'movslq', 'mov'),
    ('multiply', 50, '%r8', '%r9'),
    ('quotient-shift', 53, '$0x3', '$0x2'),
    ('overflow-source', 57, '%rsi', '%rdi'),
    ('times-five', 62, ',4)', ',2)'),
    ('input-increment', 66, '$0x1', '$0x2'),
    ('decimal-scale', 70, ',2)', ',4)'),
    ('ascii-limit', 84, '$0x9', '$0x8'),
    ('output', 92, '%r9', '%r8'),
    ('success', 95, '$0x1', '$0x2'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'decimal parser mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'parse-{field}.json').write_text(json.dumps(rows) + '\n')
for pc in [10, 22, 60, 79, 87]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    (out / f'parse-target-{pc}.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'line.json').read_text())
for field, pc, before, after in [
    ('index-argument', 0, '%rcx', '%rdx'),
    ('start-argument', 3, '%r8', '%r9'),
    ('zero-output', 11, '%rsi', '%rdi'),
    ('zero-offset', 18, '$0x10', '$0x18'),
    ('size-global', 23, '0x2047ea', '0x2047eb'),
    ('short-limit', 30, '$0x7', '$0x6'),
    ('end-capacity', 36, '$0x8', '$0x10'),
    ('end-payload-global', 45, '0x2047cc', '0x2047cd'),
    ('start-index', 64, '-0x5', '-0x4'),
    ('start-limit', 71, '0x1ffffffffffffffd', '0x1ffffffffffffffc'),
    ('start-output', 86, '%r8', '%r9'),
    ('end-index', 89, ',4)', ',2)'),
    ('end-limit', 93, '0x1ffffffffffffffd', '0x1ffffffffffffffc'),
    ('end-output', 110, '%rdx', '%rcx'),
    ('order-source', 113, '%r8', '%r9'),
    ('start-size-global', 128, '0x204781', '0x204782'),
    ('start-offset', 141, '0x10', '0x18'),
    ('start-capacity', 149, '$0x8', '$0x10'),
    ('start-payload-global', 161, '0x204758', '0x204759'),
    ('end-offset', 176, '0x10', '0x18'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'line interval mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'line-{field}.json').write_text(json.dumps(rows) + '\n')
for pc in [9, 34, 43, 52, 57, 84, 106, 116, 139, 156, 168, 173, 184, 189]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    (out / f'line-target-{pc}.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'flush.json').read_text())
for field, pc, before, after in [
    ('count-global', 0, '0x206099', '0x20609a'),
    ('count-test', 7, '%rdx,%rdx', '%rdx,%rcx'),
    ('buffer-global', 12, '0x2060ad', '0x2060ae'),
    ('descriptor', 19, '$0x1', '$0x2'),
    ('advance', 32, '%rax', '%rcx'),
    ('remaining', 35, '%rax', '%rcx'),
    ('write-number', 40, '%rdi', '%rsi'),
    ('reply-test', 45, '%rax,%rax', '%rax,%rcx'),
    ('error-zero', 50, '%esi,%esi', '%esi,%edi'),
    ('exit-number', 52, '$0xe7', '$0xe6'),
    ('exit-status', 57, '$0x3', '$0x4'),
    ('exit-count', 62, '%rsi', '%rdi'),
    ('clear-value', 72, '$0x0', '$0x1'),
    ('clear-address', 72, '0x20604d', '0x20604e'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'flush mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'flush-{field}.json').write_text(json.dumps(rows) + '\n')
for pc in [10,24,38,48,67]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    (out / f'flush-target-{pc}.json').write_text(json.dumps(rows) + '\n')
for pc in [43,65]:
    for field, value in [('text', 'sysenter'), ('text', 'syscall %rax'), ('size', 3), ('target', 0)]:
        rows = json.loads(json.dumps(original))
        next(row for row in rows if row['pc'] == pc)[field] = value
        label = 'operands' if value == 'syscall %rax' else field
        (out / f'flush-syscall-{pc}-{label}.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'put_char.json').read_text())
for field, pc, before, after in [
    ('count-global', 0, '0x205dd9', '0x205dda'),
    ('saved-char', 7, '%edi', '%esi'),
    ('full-threshold', 10, '$0x10000', '$0xffff'),
    ('next-length', 19, '0x1', '0x2'),
    ('short-buffer-global', 23, '0x205de2', '0x205de3'),
    ('short-byte', 30, '%r9b', '%r10b'),
    ('short-byte-index', 30, '%rdx,1', '%rdx,2'),
    ('short-count-global', 34, '0x205db7', '0x205db8'),
    ('full-buffer-global', 48, '0x205dc9', '0x205dca'),
    ('descriptor', 55, '$0x1', '$0x2'),
    ('source', 60, '%r8', '%r9'),
    ('write-number', 64, '%rdi', '%rsi'),
    ('reply-test', 69, '%rax,%rax', '%rax,%rcx'),
    ('advance', 74, '%rax', '%rcx'),
    ('remaining', 77, '%rax', '%rcx'),
    ('new-length', 82, '$0x1', '$0x2'),
    ('full-byte', 87, '%r9b', '%r10b'),
    ('full-byte-index', 87, '%rdx,1', '%rdx,2'),
    ('full-count-global', 91, '0x205d7e', '0x205d7f'),
    ('error-zero', 99, '%esi,%esi', '%esi,%edi'),
    ('exit-number', 101, '$0xe7', '$0xe6'),
    ('exit-status', 106, '$0x3', '$0x4'),
    ('exit-count', 111, '%rsi', '%rdi'),
    ]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'character mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'put_char-{field}.json').write_text(json.dumps(rows) + '\n')
for pc in [17, 72, 80, 116]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    (out / f'put_char-target-{pc}.json').write_text(json.dumps(rows) + '\n')
for pc in [67, 114]:
    for label, field, value in [('mnemonic', 'text', 'sysenter'), ('operands', 'text', 'syscall %rax'),
                              ('size', 'size', 3), ('target', 'target', 0)]:
        rows = json.loads(json.dumps(original))
        next(row for row in rows if row['pc'] == pc)[field] = value
        (out / f'put_char-syscall-{pc}-{label}.json').write_text(json.dumps(rows) + '\n')
original = json.loads((out / 'put_string.json').read_text())
string_mutants = []
for field, pc, before, after in [
    ('initial-source', 0, '%rdi', '%rsi'),
    ('initial-char', 0, '%r9d', '%r10d'),
    ('source-save', 4, '%rdi', '%rsi'),
    ('initial-test', 7, '%r9b,%r9b', '%r9b,%r10b'),
    ('count-global', 12, '0x205f7d', '0x205f7e'),
    ('buffer-global', 19, '0x205f96', '0x205f97'),
    ('descriptor', 26, '$0x1', '$0x2'),
    ('old-index', 48, '%rdx', '%rcx'),
    ('count-increment', 51, '$0x1', '$0x2'),
    ('source-increment', 55, '$0x1', '$0x2'),
    ('inserted-char', 59, '%r9b', '%r10b'),
    ('inserted-index', 59, '%rax,1', '%rdx,1'),
    ('inserted-scale', 59, '%rax,1', '%rax,2'),
    ('source-load', 63, '%r8', '%r10'),
    ('next-char', 63, '%r9d', '%r10d'),
    ('count-source', 67, '%rdx', '%rcx'),
    ('count-store', 67, '0x205f46', '0x205f47'),
    ('next-test', 74, '%r9b,%r9b', '%r9b,%r10b'),
    ('full-threshold', 79, '$0x10000', '$0xffff'),
    ('full-buffer', 88, '0x205f51', '0x205f52'),
    ('write-number', 96, '%rdi', '%rsi'),
    ('reply-test', 101, '%rax,%rax', '%rax,%rcx'),
    ('advance', 106, '%rax', '%rcx'),
    ('remaining', 109, '%rax', '%rcx'),
    ('reset-index', 114, '%eax,%eax', '%eax,%ecx'),
    ('reset-count', 116, '$0x1', '$0x2'),
    ('error-zero', 129, '%esi,%esi', '%esi,%edi'),
    ('exit-number', 131, '$0xe7', '$0xe6'),
    ('exit-status', 136, '$0x3', '$0x4'),
    ('exit-count', 141, '%rsi', '%rdi'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'string mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'put_string-{field}.json').write_text(json.dumps(rows) + '\n')
    string_mutants.append(field)
for pc in [10, 31, 77, 86, 104, 112, 121, 146]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    field = f'target-{pc}'
    (out / f'put_string-{field}.json').write_text(json.dumps(rows) + '\n')
    string_mutants.append(field)
for pc in [99, 144]:
    for label, field, value in [('mnemonic', 'text', 'sysenter'), ('operands', 'text', 'syscall %rax'),
                              ('size', 'size', 3), ('target', 'target', 0)]:
        rows = json.loads(json.dumps(original))
        next(row for row in rows if row['pc'] == pc)[field] = value
        name = f'syscall-{pc}-{label}'
        (out / f'put_string-{name}.json').write_text(json.dumps(rows) + '\n')
        string_mutants.append(name)
if len(string_mutants) != 46 or len(set(string_mutants)) != 46:
    raise SystemExit('incomplete string mutation set')
(out / 'put-string-mutants.txt').write_text('\n'.join(string_mutants) + '\n')
original = json.loads((out / 'put_number.json').read_text())
number_mutants = []
for field, pc, before, after in [
    ('reciprocal', 0, '$0xcccccccccccccccd', '$0xcccccccccccccccc'),
    ('saved-register', 10, '%rbx', '%rbp'),
    ('counter-zero', 11, '%esi,%esi', '%esi,%edi'),
    ('scratch-offset', 13, '-0x20', '-0x21'),
    ('scratch-stack', 13, '%rsp', '%rbp'),
    ('scratch-register', 13, '%r8', '%r10'),
    ('input-source', 80, '%rdi', '%rsi'),
    ('scratch-increment', 83, '$0x1', '$0x2'),
    ('multiply-source', 87, '%r9', '%r8'),
    ('quotient-shift', 93, '$0x3', '$0x4'),
    ('quotient-scale', 97, ',4)', ',2)'),
    ('quotient-source', 97, '%rdx', '%rdi'),
    ('temporary-destination', 97, '%rcx', '%rax'),
    ('ten-times', 101, '%rcx,%rcx', '%rcx,%rdx'),
    ('remainder', 104, '%rcx', '%rdx'),
    ('old-index', 107, '%ecx', '%edx'),
    ('digit-count-increment', 109, '$0x1', '$0x2'),
    ('ascii-base', 112, '$0x30', '$0x31'),
    ('digit-value', 115, '%al', '%cl'),
    ('digit-store-address', 115, '-0x1', '-0x2'),
    ('branch-value', 119, '%rdi', '%rsi'),
    ('next-quotient', 122, '%rdx', '%rax'),
    ('digit-threshold', 125, '$0x9', '$0xa'),
    ('count-global', 131, '0x205e66', '0x205e67'),
    ('index-source', 138, '%rcx', '%rdx'),
    ('indexed-scale', 138, ',1)', ',2)'),
    ('source-offset', 138, '-0x20', '-0x21'),
    ('sentinel-offset', 143, '-0x21', '-0x20'),
    ('buffer-global', 148, '0x205e75', '0x205e76'),
    ('source-load', 155, '%r8', '%r10'),
    ('character-destination', 155, '%r9d', '%r10d'),
    ('full-threshold', 159, '$0x10000', '$0xffff'),
    ('old-buffer-index', 168, '%rdx', '%rcx'),
    ('pending-count-increment', 171, '$0x1', '$0x2'),
    ('source-decrement', 175, '$0x1', '$0x2'),
    ('inserted-char', 179, '%r9b', '%r10b'),
    ('inserted-index', 179, '%rax,1', '%rdx,1'),
    ('inserted-scale', 179, '%rax,1', '%rax,2'),
    ('count-source', 183, '%rdx', '%rcx'),
    ('count-store-global', 183, '0x205e32', '0x205e33'),
    ('sentinel-register', 190, '%r10', '%r9'),
    ('restored-register', 195, '%rbx', '%rbp'),
    ('return-instruction', 196, 'ret', 'nop'),
    ('write-buffer-global', 200, '0x205e41', '0x205e42'),
    ('descriptor', 207, '$0x1', '$0x2'),
    ('write-number', 224, '%rdi', '%rsi'),
    ('reply-test', 229, '%rax,%rax', '%rax,%rcx'),
    ('write-advance', 234, '%rax', '%rcx'),
    ('write-remaining', 237, '%rax', '%rcx'),
    ('reset-index', 242, '%eax,%eax', '%eax,%ecx'),
    ('reset-count', 244, '$0x1', '$0x2'),
    ('error-zero', 251, '%esi,%esi', '%esi,%edi'),
    ('exit-number', 253, '$0xe7', '$0xe6'),
    ('exit-status', 258, '$0x3', '$0x4'),
    ('exit-count', 263, '%rsi', '%rdi'),
]:
    rows = json.loads(json.dumps(original))
    row = next(row for row in rows if row['pc'] == pc)
    if before not in row['text']:
        raise SystemExit(f'numeric mutation missed {field}')
    row['text'] = row['text'].replace(before, after)
    (out / f'put_number-{field}.json').write_text(json.dumps(rows) + '\n')
    number_mutants.append(field)
for pc in [129, 166, 193, 232, 240, 249, 268]:
    rows = json.loads(json.dumps(original))
    next(row for row in rows if row['pc'] == pc)['target'] += 1
    field = f'target-{pc}'
    (out / f'put_number-{field}.json').write_text(json.dumps(rows) + '\n')
    number_mutants.append(field)
for pc in [227, 266]:
    for label, field, value in [('mnemonic', 'text', 'sysenter'), ('operands', 'text', 'syscall %rax'),
                              ('size', 'size', 3), ('target', 'target', 0)]:
        rows = json.loads(json.dumps(original))
        next(row for row in rows if row['pc'] == pc)[field] = value
        name = f'syscall-{pc}-{label}'
        (out / f'put_number-{name}.json').write_text(json.dumps(rows) + '\n')
        number_mutants.append(name)
if len(number_mutants) != 70 or len(set(number_mutants)) != 70:
    raise SystemExit('incomplete numeric mutation set')
(out / 'put-number-mutants.txt').write_text('\n'.join(number_mutants) + '\n')

original = json.loads((out / 'span.json').read_text())
span_mutants = [
    ('entry-boundary', 0, {'pc': 1}),
    ('reset-size', 159, {'size': 4}),
    ('reset-boundary', 159, {'pc': 160}),
    ('reset-target', 159, {'target': 0}),
    ('reset-operation', 159, {'text': 'bts    $0x3f,%rdx'}),
    ('reset-width', 159, {'text': 'btr    $0x3f,%edx'}),
    ('reset-register', 159, {'text': 'btr    $0x3f,%rcx'}),
    ('reset-bit-low', 159, {'text': 'btr    $0x3e,%rdx'}),
    ('reset-bit-high', 159, {'text': 'btr    $0x40,%rdx'}),
    ('size-global', 3, {'text': 'mov    0x2048df(%rip),%rdx'}),
    ('payload-global', 40, {'text': 'mov    0x2048b2(%rip),%rdi'}),
    ('reloaded-size', 117, {'text': 'mov    0x20486d(%rip),%rax'}),
    ('count-condition', 68, {'text': 'jae     4018e8 <span_of.part.0+0xb8>'}),
    ('row-condition', 89, {'text': 'jb    4018e8 <span_of.part.0+0xb8>'}),
    ('call-target-60', 60, {'target': -1503}),
    ('call-target-109', 109, {'target': -1503}),
    ('call-target-147', 147, {'target': -1503}),
    ('call-target-184', 184, {'target': -703}),
    ('offset-store-address', 114, {'text': 'mov    %rax,(%r8)'}),
    ('length-store-address', 164, {'text': 'mov    %rdx,(%r9)'}),
    ('length-store-value', 164, {'text': 'mov    %rax,(%r8)'}),
    ('flag-shift', 155, {'text': 'shr    $0x3e,%rax'}),
    ('return-operation', 167, {'text': 'nop'}),
    ('cell-stride', 96, {'text': 'lea    0x10(,%rdx,4),%rsi'}),
    ('cell-origin', 130, {'text': 'lea    0x10(,%rdx,8),%rsi'}),
    ('row-mask', 70, {'text': 'movabs $0x1fffffffffffffff,%rdx'}),
]
if len(span_mutants) != 26 or len({name for name, _, _ in span_mutants}) != 26:
    raise SystemExit('incomplete escaped-span mutation set')
for name, pc, changes in span_mutants:
    rows = [dict(row) for row in original]
    row = next(row for row in rows if row['pc'] == pc)
    row.update(changes)
    (out / f'span-{name}.json').write_text(json.dumps(rows) + '\n')
(out / 'span-mutants.txt').write_text('\n'.join(name for name, _, _ in span_mutants) + '\n')

import re
import struct

diagnostic_image = (out / 'mread.elf').read_bytes()
diagnostic_hints, _ = search_hints(diagnostic_image, {'damaged'})
diagnostic_address = diagnostic_hints['damaged']['placement'][1]+14992
header = struct.unpack_from('<16sHHIQQQIHHHHHH', diagnostic_image)
segments = [struct.unpack_from('<IIQQQQQQ', diagnostic_image, header[5]+56*index)
            for index in range(header[10])]
candidates = [segment for segment in segments if segment[0] == 1 and segment[1] == 4
              and segment[3] <= diagnostic_address and diagnostic_address+54 <= segment[3]+segment[5]]
if len(candidates) != 1:
    raise SystemExit('diagnostic requires one file-backed read-only segment')
segment = candidates[0]
diagnostic_offset = segment[2]+diagnostic_address-segment[3]
if diagnostic_offset+54 > len(diagnostic_image):
    raise SystemExit('diagnostic file range is truncated')
if (out / 'mread-diagnostic.bin').read_bytes() != diagnostic_image[diagnostic_offset:diagnostic_offset+54]:
    raise SystemExit('Lean diagnostic bytes differ from the read-only ELF segment')
print('Diagnostic 54-byte NUL-terminated message agrees with the read-only ELF segment')

error_mutants = []
error_rows = {stem: json.loads((out / f'{stem}.json').read_text())
              for stem in ['die3', 'die', 'damaged']}
register_changes = {
    'rax': 'rcx', 'rbx': 'rcx', 'rcx': 'rdx', 'rdx': 'rcx',
    'rsi': 'rdi', 'rdi': 'rsi', 'rbp': 'rbx', 'rsp': 'rbp',
    'r8': 'r9', 'r12': 'r13', 'rip': 'rax',
    'eax': 'ecx', 'ebx': 'ecx', 'ecx': 'edx', 'edx': 'ecx',
    'esi': 'edi', 'edi': 'esi', 'ebp': 'ebx',
}
for stem, offsets in [
    ('die3', [0, 2, 5, 8, 9, 11, 12, 20, 28, 33, 41, 46, 54, 64, 71,
              76, 83, 96, 99, 104, 111, 116, 118, 123, 128, 135, 137, 140, 145]),
    ('die', [0, 2]), ('damaged', [5, 7]),
]:
    for pc in offsets:
        row = next(row for row in error_rows[stem] if row['pc'] == pc)
        register = re.search(r'%([a-z0-9]+)', row['text'])
        if register is None or register[1] not in register_changes:
            raise SystemExit(f'diagnostic register mutation missed {stem}+{pc}')
        changed = row['text'][:register.start()]+'%'+register_changes[register[1]]+row['text'][register.end():]
        error_mutants.append((stem, f'register-{pc}', pc, {'text': changed}))
for stem, offsets in [
    ('die3', [15, 23, 31, 36, 44, 49, 59, 74, 88, 102, 114, 133, 150]),
    ('die', [4]), ('damaged', [14]),
]:
    for pc in offsets:
        row = next(row for row in error_rows[stem] if row['pc'] == pc)
        if row['target'] is None:
            raise SystemExit(f'diagnostic target mutation missed {stem}+{pc}')
        error_mutants.append((stem, f'target-{pc}', pc, {'target': row['target']+1}))
for stem, offsets in [('die3', [64, 76]), ('damaged', [7])]:
    for pc in offsets:
        row = next(row for row in error_rows[stem] if row['pc'] == pc)
        displacement = re.search(r'-?0x[0-9a-fA-F]+(?=\()', row['text'])
        if displacement is None:
            raise SystemExit(f'diagnostic address mutation missed {stem}+{pc}')
        changed = row['text'][:displacement.start()]+f'{int(displacement[0], 16)+1:#x}'+row['text'][displacement.end():]
        error_mutants.append((stem, f'address-{pc}', pc, {'text': changed}))
for stem, offsets in [('die3', [54, 83, 104, 118, 123, 140]), ('damaged', [0])]:
    for pc in offsets:
        row = next(row for row in error_rows[stem] if row['pc'] == pc)
        immediate = re.search(r'\$0x[0-9a-fA-F]+', row['text'])
        if immediate is None:
            raise SystemExit(f'diagnostic immediate mutation missed {stem}+{pc}')
        changed = row['text'][:immediate.start()]+f'${int(immediate[0][1:], 16)+1:#x}'+row['text'][immediate.end():]
        error_mutants.append((stem, f'immediate-{pc}', pc, {'text': changed}))
for pc in [109, 131, 148]:
    for field, value in [('mnemonic', {'text': 'sysret'}), ('operands', {'text': 'syscall %rax'}),
                         ('size', {'size': 3}), ('target', {'target': 1})]:
        error_mutants.append(('die3', f'syscall-{pc}-{field}', pc, value))
if len(error_mutants) != 70 or len({(stem, name) for stem, name, _, _ in error_mutants}) != 70:
    raise SystemExit('incomplete diagnostic mutation set')
for stem, name, pc, changes in error_mutants:
    rows = [dict(row) for row in error_rows[stem]]
    row = next(row for row in rows if row['pc'] == pc)
    row.update(changes)
    (out / f'error-{stem}-{name}.json').write_text(json.dumps(rows)+'\n')
(out / 'error-mutants.txt').write_text(''.join(f'{stem} {name}\n' for stem, name, _, _ in error_mutants))


image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'memcpy'})
image[hints['memcpy']['placement'][0] + 35] ^= 1
(out / 'mread-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'memset'})
image[hints['memset']['placement'][0] + 206] ^= 1
(out / 'mread-fill-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'rows'})
image[hints['rows']['placement'][0] + 43] ^= 3
(out / 'mread-rows-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'need_count'})
image[hints['need_count']['placement'][0] + 35] ^= 1
(out / 'mread-count-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'parse_u64.part.0'})
image[hints['parse_u64.part.0']['placement'][0] + 52] ^= 1
(out / 'mread-parse-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'line_of'})
image[hints['line_of']['placement'][0] + 68] ^= 1
(out / 'mread-line-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'flush_out'})
image[hints['flush_out']['placement'][0] + 44] ^= 1
(out / 'mread-flush-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'put_ch'})
image[hints['put_ch']['placement'][0] + 115] ^= 1
(out / 'mread-put-char-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'put_str'})
image[hints['put_str']['placement'][0] + 145] ^= 1
(out / 'mread-put-string-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'put_u64'})
image[hints['put_u64']['placement'][0] + 89] ^= 1
(out / 'mread-put-number-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'span_of.part.0'})
image[hints['span_of.part.0']['placement'][0] + 161] ^= 1
(out / 'mread-span-changed.elf').write_bytes(image)

error_hints, _ = search_hints(diagnostic_image, {'die3', 'die', 'damaged'})
for stem, relative in [('die3', 138), ('die', 0), ('damaged', 1)]:
    image = bytearray(diagnostic_image)
    image[error_hints[stem]['placement'][0]+relative] ^= 1
    (out / f'mread-error-{stem}-changed.elf').write_bytes(image)
image = bytearray(diagnostic_image)
slice_hints, _ = search_hints(image, {'put_slice.isra.0'})
image[slice_hints['put_slice.isra.0']['placement'][0] + 138] ^= 1
(out / 'mread-slice-changed.elf').write_bytes(image)
slice_rows = json.loads((out / 'put_slice.json').read_text())
selected = [0, 2, 4, 5, 6, 9, 15, 18, 21, 24, 30, 34, 41, 43, 50, 57, 62, 65, 67, 72, 80, 83, 86, 92, 95, 97, 100, 102, 104, 109, 114, 117, 119, 121, 128, 135, 138, 145, 151, 153, 156, 164, 171, 176, 178, 181, 192, 197, 200, 204, 209, 211, 215, 222, 224, 235, 242, 248, 251, 257, 264, 271, 278, 280, 285, 292, 295, 298, 302, 304, 306, 310, 320, 325, 329, 333, 336, 338, 341, 348, 351, 357, 360, 367, 369, 374, 377, 380, 384, 386, 392, 399, 404, 409, 416, 419, 421, 424, 430, 433, 436, 438, 443, 446, 450, 455, 464, 475, 481, 484, 487, 491, 494, 496, 501, 506, 509, 511, 514, 516, 519, 522, 524, 531, 534, 541, 547, 549, 557, 564, 569, 571, 576, 581, 584, 588, 593, 595, 599, 606, 608, 619, 622, 625, 631, 632, 633, 635, 637, 638, 640, 645, 650, 653, 655, 657, 664, 671, 678, 683, 686, 688, 690, 696, 699, 702, 704, 707, 709, 712, 714, 716, 721, 726, 729, 731, 733, 736, 738, 743, 748, 751, 753, 755, 760, 771, 776, 784, 787, 790, 793, 795, 798, 800, 803, 806, 808, 813, 815, 820, 825, 828, 830, 832]
for pc in selected:
    rows = [dict(row) for row in slice_rows]
    row = next(row for row in rows if row['pc']==pc)
    words = row['text'].split()
    is_nop = any(word.startswith('nop') for word in words) or words == ['xchg', '%ax,%ax']
    row['text'] = 'hlt' if is_nop else 'nop'
    (out / f'slice-instruction-{pc}.json').write_text(json.dumps(rows)+'\n')
rows = [dict(row) for row in slice_rows]
row = next(row for row in rows if row['pc']==298)
original = row['text']
row['text'] = original.replace('cmova', 'cmovbe', 1)
if row['text']==original:
    raise SystemExit('slice conditional-move mutation missed CMOVA')
(out / 'slice-instruction-cmov-condition.json').write_text(json.dumps(rows)+'\n')
(out / 'slice-mutants.txt').write_text(''.join(f'{pc}\n' for pc in selected)+'cmov-condition\n')
image = bytearray(diagnostic_image)
image[slice_hints['put_slice.isra.0']['placement'][0]+300] ^= 1
(out / 'mread-slice-cmov-changed.elf').write_bytes(image)
for offset, stem in [(707,'pending-write'),(793,'direct-write'),(209,'advice')]:
    image = bytearray(diagnostic_image)
    image[slice_hints['put_slice.isra.0']['placement'][0]+offset] ^= 1
    (out / f'mread-slice-{stem}-changed.elf').write_bytes(image)
for offset, stem in [(419,'write'),(448,'tail-cmov')]:
    image = bytearray(diagnostic_image)
    image[slice_hints['put_slice.isra.0']['placement'][0]+offset] ^= 1
    (out / f'mread-slice-{stem}-changed.elf').write_bytes(image)
for offset, stem in [(509,'chunk-write'),(593,'chunk-advice')]:
    image = bytearray(diagnostic_image)
    if image[slice_hints['put_slice.isra.0']['placement'][0]+offset:][:2] != bytes([0x0f,0x05]):
        raise SystemExit('chunk syscall mutation missed its instruction')
    image[slice_hints['put_slice.isra.0']['placement'][0]+offset] ^= 1
    (out / f'mread-slice-{stem}-changed.elf').write_bytes(image)
image = bytearray(diagnostic_image)
chunk_condition = slice_hints['put_slice.isra.0']['placement'][0]+489
if image[chunk_condition] != 0x46:
    raise SystemExit('chunk selection mutation missed CMOVBE')
image[chunk_condition] ^= 1
(out / 'mread-slice-chunk-cmov-changed.elf').write_bytes(image)
image = bytearray(diagnostic_image)
image[diagnostic_offset] ^= 1
(out / 'mread-error-diagnostic-changed.elf').write_bytes(image)
PY
for invocation in 'word rd_u64.part.0.isra.0' 'cell cell.part.0' 'memcpy memcpy' 'memset memset' 'rows rows' 'need_count need_count' 'parse parse_u64.part.0' 'line line_of' 'flush flush_out' 'put_char put_ch' 'put_string put_str' 'put_number put_u64' 'span span_of.part.0' 'die3 die3' 'die die' 'damaged damaged' 'put_slice put_slice.isra.0' 'put_text put_text'; do
  read -r stem symbol <<< "$invocation"
  if python3 "$repo/tools/check_elf_symbol_bytes.py" "$out/mread.elf" "$symbol" \
      "$out/$stem-changed.bin" > "$out/negative-byte.log" 2>&1; then
    echo "changed reader $stem byte was accepted" >&2
    exit 1
  fi
  if nice "$lake" env lean --run CrossCheck.lean "mread_$stem" \
      "$out/$stem-changed.json" > "$out/negative-ast.log" 2>&1; then
    echo "changed reader $stem instruction was accepted" >&2
    exit 1
  fi
done
for field in displacement scale index destination base; do
  if nice "$lake" env lean --run CrossCheck.lean mread_cell \
      "$out/cell-lea-$field.json" > "$out/negative-lea.log" 2>&1; then
    echo "changed reader LEA $field was accepted" >&2
    exit 1
  fi
done
for field in load-register store-register increment result target; do
  if nice "$lake" env lean --run CrossCheck.lean mread_memcpy \
      "$out/memcpy-$field.json" > "$out/negative-copy.log" 2>&1; then
    echo "changed reader copy $field was accepted" >&2
    exit 1
  fi
done
for field in move-source move-destination broadcast-source broadcast-destination \
    store-source store-address store-displacement vector-increment complement upper-clear target; do
  if nice "$lake" env lean --run CrossCheck.lean mread_memset \
      "$out/memset-$field.json" > "$out/negative-fill.log" 2>&1; then
    echo "changed reader fill $field was accepted" >&2
    exit 1
  fi
done
for field in divisor width shift capacity header branch-target header-call damage-call; do
  if nice "$lake" env lean --run CrossCheck.lean mread_rows \
      "$out/rows-$field.json" > "$out/negative-rows.log" 2>&1; then
    echo "changed reader rows $field was accepted" >&2
    exit 1
  fi
done
for field in size-offset short-limit header-offset capacity-shift capacity-subtract \
    count-source branch-target word-target damage-target; do
  if nice "$lake" env lean --run CrossCheck.lean mread_need_count \
      "$out/need_count-$field.json" > "$out/negative-count.log" 2>&1; then
    echo "changed reader count validation $field was accepted" >&2
    exit 1
  fi
done
for field in input test reciprocal byte-extension word-extension multiply quotient-shift \
    overflow-source times-five input-increment decimal-scale ascii-limit output success \
    target-10 target-22 target-60 target-79 target-87; do
  if nice "$lake" env lean --run CrossCheck.lean mread_parse \
      "$out/parse-$field.json" > "$out/negative-parse.log" 2>&1; then
    echo "changed reader decimal parser $field was accepted" >&2
    exit 1
  fi
done
for field in index-argument start-argument zero-output zero-offset size-global short-limit \
    end-capacity end-payload-global start-index start-limit start-output end-index end-limit \
    end-output order-source start-size-global start-offset start-capacity start-payload-global end-offset \
    target-9 target-34 target-43 target-52 target-57 target-84 target-106 target-116 \
    target-139 target-156 target-168 target-173 target-184 target-189; do
  if nice "$lake" env lean --run CrossCheck.lean mread_line \
      "$out/line-$field.json" > "$out/negative-line.log" 2>&1; then
    echo "changed reader line interval $field was accepted" >&2
    exit 1
  fi
done
for field in count-global count-test buffer-global descriptor advance remaining write-number reply-test \
    error-zero exit-number exit-status exit-count clear-value clear-address \
    target-10 target-24 target-38 target-48 target-67 \
    syscall-43-text syscall-43-operands syscall-43-size syscall-43-target \
    syscall-65-text syscall-65-operands syscall-65-size syscall-65-target; do
  if nice "$lake" env lean --run CrossCheck.lean mread_flush \
      "$out/flush-$field.json" > "$out/negative-flush.log" 2>&1; then
    echo "changed reader flush $field was accepted" >&2
    exit 1
  fi
done
for field in count-global saved-char full-threshold next-length short-buffer-global \
    short-byte short-byte-index short-count-global full-buffer-global descriptor \
    source write-number reply-test advance remaining \
    new-length full-byte full-byte-index full-count-global error-zero \
    exit-number exit-status exit-count target-17 target-72 \
    target-80 target-116 syscall-67-mnemonic syscall-67-operands syscall-67-size \
    syscall-67-target syscall-114-mnemonic syscall-114-operands syscall-114-size syscall-114-target; do
  if nice "$lake" env lean --run CrossCheck.lean mread_put_char \
      "$out/put_char-$field.json" > "$out/negative-put-char.log" 2>&1; then
    echo "changed reader character $field was accepted" >&2
    exit 1
  fi
done
while IFS= read -r field; do
  if nice "$lake" env lean --run CrossCheck.lean mread_put_string \
      "$out/put_string-$field.json" > "$out/negative-put-string.log" 2>&1; then
    echo "changed reader string $field was accepted" >&2
    exit 1
  fi
done < "$out/put-string-mutants.txt"
echo 'Rejected all 46 string operand, target and syscall mutations'
while IFS= read -r field; do
  if nice "$lake" env lean --run CrossCheck.lean mread_put_number \
      "$out/put_number-$field.json" > "$out/negative-put-number.log" 2>&1; then
    echo "changed reader numeric $field was accepted" >&2
    exit 1
  fi
done < "$out/put-number-mutants.txt"
echo 'Rejected all 70 numeric operand, target and syscall mutations' 
while IFS= read -r field; do
  if nice "$lake" env lean --run CrossCheck.lean mread_span \
      "$out/span-$field.json" > "$out/negative-span.log" 2>&1; then
    echo "changed reader escaped-span $field was accepted" >&2
    exit 1
  fi
done < "$out/span-mutants.txt"
echo 'Rejected all 26 escaped-span operand, address, return, target and BTR mutations'
while read -r stem field; do
  if nice "$lake" env lean --run CrossCheck.lean "mread_$stem"       "$out/error-$stem-$field.json" > "$out/negative-error-$stem-$field.log" 2>&1; then
    echo "changed reader diagnostic $stem $field was accepted" >&2
    exit 1
  fi
done < "$out/error-mutants.txt"
python3 - "$out" <<'PYERRORAST'
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
entries = [line.split() for line in (out / 'error-mutants.txt').read_text().splitlines()]
if len(entries) != len({tuple(entry) for entry in entries}) or len(entries) != 70:
    raise SystemExit('incomplete diagnostic AST audit')
for stem, field in entries:
    text = (out / f'negative-error-{stem}-{field}.log').read_text()
    if 'uncaught exception:' not in text or re.search(r'^(?:error\b|.*:\d+:\d+:\s+error\b)', text, re.M):
        raise SystemExit(f'diagnostic rejection requires a verification exception for {stem} {field}')
print('Rejected all 70 diagnostic register, address, immediate, target and syscall mutations')
PYERRORAST
while read -r pc; do
  if nice "$lake" env lean --run CrossCheck.lean mread_put_slice \
      "$out/slice-instruction-$pc.json" > "$out/negative-slice-$pc.log" 2>&1; then
    echo "changed slice instruction $pc was accepted" >&2
    exit 1
  else
    rejected_status=$?
  fi
  if (( rejected_status != 1 )); then
    echo "slice instruction $pc rejection exited $rejected_status" >&2
    exit 1
  fi
done < "$out/slice-mutants.txt"
python3 - "$out" <<'PYSLICEAST'
from pathlib import Path
import re
import sys
out=Path(sys.argv[1])
entries=(out/'slice-mutants.txt').read_text().splitlines()
if len(entries)!=len(set(entries)) or len(entries)!=205:
    raise SystemExit('incomplete slice AST audit')
for pc in entries:
    text=(out/f'negative-slice-{pc}.log').read_text()
    if 'uncaught exception:' not in text or re.search(r'^(?:error\b|.*:\d+:\d+:\s+error\b)',text,re.M):
        raise SystemExit(f'slice rejection requires a verification exception at {pc}')
print('Rejected all 205 selected slice instruction mutations')
PYSLICEAST
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-changed.elf" \
  "$out/ReaderMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderMutantCertificate.lean" > "$out/negative-elf.log" 2>&1; then
  echo 'changed whole-ELF reader copy code was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-fill-changed.elf" \
  "$out/ReaderFillMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderFillMutantCertificate.lean" > "$out/negative-fill-elf.log" 2>&1; then
  echo 'changed whole-ELF reader fill code was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-rows-changed.elf" \
  "$out/ReaderRowsMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderRowsMutantCertificate.lean" > "$out/negative-rows-elf.log" 2>&1; then
  echo 'changed whole-ELF reader rows code was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-count-changed.elf" \
  "$out/ReaderCountMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderCountMutantCertificate.lean" > "$out/negative-count-elf.log" 2>&1; then
  echo 'changed whole-ELF reader count validation code was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-parse-changed.elf" \
  "$out/ReaderParseMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderParseMutantCertificate.lean" > "$out/negative-parse-elf.log" 2>&1; then
  echo 'changed whole-ELF reader decimal parser code was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-line-changed.elf" \
  "$out/ReaderLineMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderLineMutantCertificate.lean" > "$out/negative-line-elf.log" 2>&1; then
  echo 'changed whole-ELF reader line interval code was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-flush-changed.elf" \
  "$out/ReaderFlushMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderFlushMutantCertificate.lean" > "$out/negative-flush-elf.log" 2>&1; then
  echo 'changed whole-ELF reader syscall opcode was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-put-char-changed.elf" \
  "$out/ReaderPutCharMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderPutCharMutantCertificate.lean" > "$out/negative-put-char-elf.log" 2>&1; then
  echo 'changed whole-ELF reader character syscall was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-put-string-changed.elf" \
  "$out/ReaderPutStringMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderPutStringMutantCertificate.lean" > "$out/negative-put-string-elf.log" 2>&1; then
  echo 'changed whole-ELF reader string syscall was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-put-number-changed.elf" \
  "$out/ReaderPutNumberMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderPutNumberMutantCertificate.lean" > "$out/negative-put-number-elf.log" 2>&1; then
  echo 'changed whole-ELF reader numeric multiply was accepted' >&2
  exit 1
fi
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-span-changed.elf" \
  "$out/ReaderSpanMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSpanMutantCertificate.lean" > "$out/negative-span-elf.log" 2>&1; then
  echo 'changed whole-ELF reader escaped-span code was accepted' >&2
  exit 1
fi
for stem in die3 die damaged diagnostic; do
  certificate="$out/ReaderError-$stem-MutantCertificate.lean"
  log="$out/negative-error-$stem-elf.log"
  python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-error-$stem-changed.elf" "$certificate"
  if nice "$lake" env lean "$certificate" > "$log" 2>&1; then
    echo "changed whole-ELF diagnostic $stem was accepted" >&2
    exit 1
  else
    rejected_status=$?
  fi
  if (( rejected_status != 1 )); then
    echo "diagnostic $stem rejection exited $rejected_status" >&2
    exit 1
  fi
  python3 - "$certificate" "$log" "${stem}_code" <<'PYERRORELF'
from pathlib import Path
import re
import sys

certificate, log, expected = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
lines = certificate.read_text().splitlines()
start = next(index+1 for index, line in enumerate(lines) if line.startswith('theorem '+expected+' '))
end = next((index+1 for index in range(start, len(lines)) if lines[index].startswith('theorem ')), len(lines)+1)
first = re.search(r'^.*?:(\d+):\d+:\s+error\b', log.read_text(), re.M)
if first is None or not start <= int(first[1]) < end:
    raise SystemExit(f'first whole-ELF diagnostic rejection must be {expected}')
PYERRORELF
done
echo 'Rejected all 4 diagnostic whole-ELF mutations at their checked code or message quote'
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-changed.elf" \
  "$out/ReaderSliceMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceMutantCertificate.lean" > "$out/negative-slice-elf.log" 2>&1; then
  echo 'changed whole-ELF slice counter store was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceMutantCertificate.lean" "$out/negative-slice-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-cmov-changed.elf" \
  "$out/ReaderSliceCmovMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceCmovMutantCertificate.lean" > "$out/negative-slice-cmov-elf.log" 2>&1; then
  echo 'changed whole-ELF slice conditional move was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceCmovMutantCertificate.lean" "$out/negative-slice-cmov-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice conditional-move mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-write-changed.elf" \
  "$out/ReaderSliceWriteMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceWriteMutantCertificate.lean" > "$out/negative-slice-write-elf.log" 2>&1; then
  echo 'changed whole-ELF slice write opcode was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceWriteMutantCertificate.lean" "$out/negative-slice-write-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice write opcode mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-tail-cmov-changed.elf" \
  "$out/ReaderSliceTailCmovMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceTailCmovMutantCertificate.lean" > "$out/negative-slice-tail-cmov-elf.log" 2>&1; then
  echo 'changed whole-ELF slice post-flush conditional move was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceTailCmovMutantCertificate.lean" "$out/negative-slice-tail-cmov-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice post-flush conditional move mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-pending-write-changed.elf" \
  "$out/ReaderSlicePendingWriteMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSlicePendingWriteMutantCertificate.lean" > "$out/negative-slice-pending-write-elf.log" 2>&1; then
  echo 'changed whole-ELF slice pending write opcode was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSlicePendingWriteMutantCertificate.lean" "$out/negative-slice-pending-write-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice pending write opcode mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-direct-write-changed.elf" \
  "$out/ReaderSliceDirectWriteMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceDirectWriteMutantCertificate.lean" > "$out/negative-slice-direct-write-elf.log" 2>&1; then
  echo 'changed whole-ELF slice direct write opcode was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceDirectWriteMutantCertificate.lean" "$out/negative-slice-direct-write-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice direct write opcode mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-advice-changed.elf" \
  "$out/ReaderSliceAdviceMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceAdviceMutantCertificate.lean" > "$out/negative-slice-advice-elf.log" 2>&1; then
  echo 'changed whole-ELF slice advisory syscall opcode was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceAdviceMutantCertificate.lean" "$out/negative-slice-advice-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice advisory syscall opcode mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-chunk-write-changed.elf" \
  "$out/ReaderSliceChunkWriteMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceChunkWriteMutantCertificate.lean" > "$out/negative-slice-chunk-write-elf.log" 2>&1; then
  echo 'changed whole-ELF slice chunk write opcode was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceChunkWriteMutantCertificate.lean" "$out/negative-slice-chunk-write-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice chunk write opcode mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-chunk-advice-changed.elf" \
  "$out/ReaderSliceChunkAdviceMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceChunkAdviceMutantCertificate.lean" > "$out/negative-slice-chunk-advice-elf.log" 2>&1; then
  echo 'changed whole-ELF slice chunk advisory syscall opcode was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceChunkAdviceMutantCertificate.lean" "$out/negative-slice-chunk-advice-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice chunk advisory syscall opcode mutation at its checked code quote')
PYSLICEELF
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-slice-chunk-cmov-changed.elf" \
  "$out/ReaderSliceChunkCmovMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderSliceChunkCmovMutantCertificate.lean" > "$out/negative-slice-chunk-cmov-elf.log" 2>&1; then
  echo 'changed whole-ELF slice chunk selection conditional move was accepted' >&2
  exit 1
else
  rejected_status=$?
fi
if (( rejected_status != 1 )); then
  echo "slice quote rejection exited $rejected_status" >&2
  exit 1
fi
python3 - "$out/ReaderSliceChunkCmovMutantCertificate.lean" "$out/negative-slice-chunk-cmov-elf.log" <<'PYSLICEELF'
from pathlib import Path
import re
import sys
certificate, log=map(Path,sys.argv[1:])
lines=certificate.read_text().splitlines()
start=next(index+1 for index,line in enumerate(lines) if line.startswith('theorem slice_code '))
end=next((index+1 for index in range(start,len(lines)) if lines[index].startswith('theorem ')),len(lines)+1)
first=re.search(r'^.*?:(\d+):\d+:\s+error\b',log.read_text(),re.M)
if first is None or not start<=int(first[1])<end:
    raise SystemExit('first whole-ELF slice rejection must be slice_code')
print('Rejected the whole-ELF slice chunk selection conditional move mutation at its checked code quote')
PYSLICEELF
echo 'Reader proofs, standard-axiom audits, ELF bytes, objdump ASTs and negative checks passed'

python3 - "$out" "$repo" "$lake" <<'PYTEXTELF'
from pathlib import Path
import os
import re
import subprocess
import sys

out, repo = map(Path, sys.argv[1:3])
lake = sys.argv[3]
sys.path.insert(0, str(repo / 'tools'))
from kraken_elf_certificate import search_hints
from kraken_mread_certificate import REPORTS

original = (out / 'mread.elf').read_bytes()
hints, _ = search_hints(original, {'put_text'})
text_offset = hints['put_text']['placement'][0]
cases = [('bit-selector', 10, 1), ('byte-shift', 282, 1), ('leading-or', 285, 1),
         ('continuation-or', 310, 1), ('span-call', 393, 1), ('slice-jump', 438, 1),
         ('damage-call', 443, 1), ('ascii-count-source', 249, 8),
         ('ascii-count-address', 253, 1), ('ascii-byte-operand', 257, 8)]
for label, relative, mask in cases:
    changed = bytearray(original)
    changed[text_offset + relative] ^= mask
    image = out / ('mread-text-' + label + '-changed.elf')
    certificate = out / ('ReaderText-' + label + '-MutantCertificate.lean')
    log = out / ('negative-text-' + label + '-elf.log')
    image.write_bytes(changed)
    with (out / ('prepare-text-' + label + '.log')).open('w') as prepared:
        result = subprocess.run([sys.executable, str(repo / 'tools/kraken_mread_certificate.py'),
                                 str(image), str(certificate)], stdout=prepared,
                                stderr=subprocess.STDOUT, check=False)
    if result.returncode != 0:
        raise SystemExit('text mutation certificate preparation failed at ' + label)
    print(f'Prepared {len(REPORTS)} whole-ELF reader reports')
    with log.open('w') as output:
        result = subprocess.run(['nice', lake, 'env', 'lean', str(certificate)],
                                stdout=output, stderr=subprocess.STDOUT, check=False,
                                env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'))
    if result.returncode != 1:
        raise SystemExit('text mutation requires an ordinary proof rejection at ' + label)
    lines = certificate.read_text().splitlines()
    start = next(index + 1 for index, line in enumerate(lines) if line.startswith('theorem text_code '))
    end = next((index + 1 for index in range(start, len(lines)) if lines[index].startswith('theorem ')), len(lines) + 1)
    first = re.search(r'^.*?:(\d+):\d+:\s+error\b', log.read_text(), re.M)
    if first is None or not start <= int(first[1]) < end:
        raise SystemExit('first text rejection must occur at its code quotation for ' + label)
print('Rejected all 10 text whole-ELF mutations at their checked code quote')
PYTEXTELF
