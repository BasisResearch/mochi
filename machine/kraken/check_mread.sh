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
generic = {'Mochi.Machine.Mread.' + name for name in generic}
generic.add('Mochi.Compat.string_trim_eq')
artifact = {'Mochi.Machine.Mread.Artifact.' + name for name in REPORTS}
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

for invocation in 'word rd_u64.part.0.isra.0' 'cell cell.part.0' 'memcpy memcpy' 'memset memset'; do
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

for stem in ['word', 'cell', 'memcpy', 'memset']:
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
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'memcpy'})
image[hints['memcpy']['placement'][0] + 35] ^= 1
(out / 'mread-changed.elf').write_bytes(image)
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'memset'})
image[hints['memset']['placement'][0] + 206] ^= 1
(out / 'mread-fill-changed.elf').write_bytes(image)
PY
for invocation in 'word rd_u64.part.0.isra.0' 'cell cell.part.0' 'memcpy memcpy' 'memset memset'; do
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
echo 'Reader proofs, standard-axiom audits, ELF bytes, objdump ASTs and negative checks passed'
