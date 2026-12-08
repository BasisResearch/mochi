#!/bin/bash
# W4: everything a task needs before its first run (as root on the box), after `task.py build OUT`:
#   OUT/store-orig, OUT/store-src   Mochi stores of the original and the sorried tree, with the
#                                   elaborated-facts cache seeded (leanfacts, one module per pass)
#   OUT/facts-orig.jsonl, facts-src.jsonl   `leanfacts dump` of each: the reference facts
#   OUT/check.json                  task.py check: every statement unchanged, every obligation a sorry
#   OUT/pinned                      `pin NAME` for every declaration of the original (P1 policy)
#   OUT/src.git                     the sorried tree as one git commit (prepare_run.py's source)
# Env: E2ENV (default /opt/e2-env) holds lean/, packages/, bin/leanfacts, bin/mochi.
set -euo pipefail
OUT=$(realpath "$1")
H=$(dirname "$(realpath "$0")")
E2ENV=${E2ENV:-/opt/e2-env}
export LEAN_SYSROOT=$E2ENV/lean
export LEAN_PATH=$(ls -d $E2ENV/packages/*/.lake/build/lib/lean | tr '\n' ':')
M=$E2ENV/bin/mochi
LF=$E2ENV/bin/leanfacts

lfloop() {   # leanfacts STORE ARGS..., one module per process (a cold pass leaks GBs per import)
  for i in $(seq 1 400); do
    rc=0
    LEANFACTS_BUDGET_MB=1 systemd-run --scope -q -p MemoryMax=${MEMMAX:-40G} "$LF" "$@" || rc=$?
    [ $rc -ne 75 ] && return $rc
  done
  return 1
}

for t in orig src; do
  S=$OUT/store-$t
  if [ ! -d $S/.mochi ]; then
    rm -rf $S && mkdir -p $S/base && cp -a $OUT/$t/. $S/base/
    (cd $S && $M init >/dev/null && $M snapshot base >/dev/null && rm -rf base)
    # the sorried tree differs only in the scope's files: start from the original's cache, so
    # only those modules (and none downstream: proofs are not interfaces) are elaborated again
    [ $t = src ] && cp -a $OUT/store-orig/.mochi/facts-cache $S/.mochi/facts-cache
    # SEED=another task's store-orig: its unchanged modules are reused (the cache checks each one)
    [ $t = orig ] && [ -n "${SEED:-}" ] && cp -a $SEED/.mochi/facts-cache $S/.mochi/facts-cache
  fi
  t0=$(date +%s)
  lfloop $S write >&2
  lfloop $S dump > $OUT/facts-$t.jsonl
  echo "facts-$t: $(wc -l < $OUT/facts-$t.jsonl) declarations in $(( $(date +%s) - t0 )) s" >&2
done
python3 $H/task.py check $OUT > $OUT/check.json
python3 - "$OUT" <<'EOF'
import json, sys, pathlib
out = pathlib.Path(sys.argv[1])
names = [json.loads(l)["name"] for l in open(out / "facts-orig.jsonl")]
(out / "pinned").write_text("".join(f"pin {n}\n" for n in names))
print(f"pinned: {len(names)} declarations", file=sys.stderr)
EOF
rm -rf $OUT/src.git && git init -q -b main $OUT/src.git.tmp && cp -a $OUT/src/. $OUT/src.git.tmp/ \
  && git -C $OUT/src.git.tmp add -A && git -C $OUT/src.git.tmp -c user.name=e2 -c user.email=e2@e2 commit -qm "W4 task $(basename $OUT)" \
  && mv $OUT/src.git.tmp $OUT/src.git
cat $OUT/check.json
