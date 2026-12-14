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

for invocation in 'word rd_u64.part.0.isra.0' 'cell cell.part.0' 'memcpy memcpy'; do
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

for stem in ['word', 'cell', 'memcpy']:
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
image = bytearray((out / 'mread.elf').read_bytes())
hints, _ = search_hints(image, {'memcpy'})
image[hints['memcpy']['placement'][0] + 35] ^= 1
(out / 'mread-changed.elf').write_bytes(image)
PY
for invocation in 'word rd_u64.part.0.isra.0' 'cell cell.part.0' 'memcpy memcpy'; do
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
python3 "$repo/tools/kraken_mread_certificate.py" "$out/mread-changed.elf" \
  "$out/ReaderMutantCertificate.lean"
if nice "$lake" env lean "$out/ReaderMutantCertificate.lean" > "$out/negative-elf.log" 2>&1; then
  echo 'changed whole-ELF reader copy code was accepted' >&2
  exit 1
fi
echo 'Reader proofs, standard-axiom audits, ELF bytes, objdump ASTs and negative checks passed'
