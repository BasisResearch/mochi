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
if (( LEAN_NUM_THREADS > 8 )); then
  echo 'LEAN_NUM_THREADS must be at most 8' >&2
  exit 2
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/mochi-kraken.XXXXXX")
trap 'rm -rf -- "$out"' EXIT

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
expected = {'foreach_loads', 'foreach_correct', 'u8_even_returns', 'u8_large_refines', 'u8_odd_returns', 'u8_refines', 'u8_refines_at', 'foreach_correct_at', 'size_refines', 'boxed_size', 'u64Ref_eq', 'wordLoop_eight_bound', 'shift8_or_byte', 'decodeC_eq_of_some', 'scanC_eq_of_some', 'u64_prefix_decodes', 'fetchAuxWith_base', 'fetchWith_base', 'returnsWith_base', 'u64_even_returns', 'u64_large_refines', 'returnsWith_fuel_mono', 'u64_bad_returns', 'u64_bad_refines', 'returnsWith_post_mono', 'u64_read_iteration', 'u64_word_loop', 'shift8_or_byte_ofNat', 'wordBits_eq', 'wordBits_rdU64', 'u64_word_returns', 'u64_small_returns', 'u64_scalar_refines', 'rdU64_bound', 'u64_word_refines', 'rel32_fetch', 'u64_runtime_fetch', 'u64_big_tail', 'u64_big_refines'}
if {name.rsplit('.', 1)[-1] for name, _ in reports} != expected:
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
}
check_elf "$out/mochi_mmap.so"
if (( $# == 1 )); then
  linked_elf=$1
  [[ $linked_elf == /* ]] || linked_elf="$invocation_dir/$linked_elf"
  check_elf "$linked_elf"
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
echo 'Lean proofs, axiom audit, ELF bytes, objdump ASTs, and mutation checks passed'
