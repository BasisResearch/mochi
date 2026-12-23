#!/bin/sh
# `workspace new` applies file modes with the system `chmod`, and the invocation has to
# work on BOTH coreutils and BSD (macOS: the MBP builds and runs the darwin client).
#
#   sh tools/remote/modes_portable_test.sh [PATH-TO-mochi]
#
# WHY A STUB. The bug this guards was invisible on Linux: `chmod MODE -- PATH` works with
# GNU chmod, which handles `--` wherever it appears, and FAILS with BSD chmod, which uses
# getopt and stops option parsing at the first non-option argument -- the MODE. `--` is
# then an operand, so chmod looks for a file called `--`, fails, and the client leaves the
# workspace half-moded. A test that just ran the real chmod here would pass on this box
# and keep passing while macOS stayed broken, so instead this puts a chmod on PATH that
# BEHAVES LIKE BSD: it refuses a literal `--` operand. That makes the platform contract
# checkable on any machine, which is the only way this stays fixed.
set -eu
CLI=${1:-spec/.lake/build/bin/mochi}
[ -x "$CLI" ] || { echo "modes_portable_test: no mochi at $CLI" >&2; exit 2; }
case "$CLI" in /*) ;; *) CLI=$PWD/$CLI ;; esac

T=$(mktemp -d "${TMPDIR:-/tmp}/modes_portable.XXXXXX")
trap 'rm -rf "$T"' EXIT INT TERM
mkdir -p "$T/bin"

# A chmod that is GNU underneath but BSD at the boundary: any operand that is exactly
# `--` is an error, as it is on macOS. Every call's argv is recorded so a failure can be
# read rather than guessed at.
cat > "$T/bin/chmod" <<'STUB'
#!/bin/sh
echo "chmod $*" >> "$MODES_TEST_LOG"
mode=
for a in "$@"; do
  if [ -z "$mode" ]; then mode=$a; continue; fi
  if [ "$a" = "--" ]; then
    echo "chmod: --: No such file or directory" >&2
    exit 1
  fi
done
# Hand off to the real chmod. `exec` REPLACES this shell, so an exec of a path that does
# not exist ENDS THE STUB THERE and anything after `||` never runs. That is why this test
# failed on the box: it exec'd /run/current-system/sw/bin/chmod, a NixOS path that Ubuntu
# does not have, and the fallback was unreachable -- the stub died before chmod'ing
# anything and `workspace new` reported a BSD-like chmod. So test before exec'ing, and use
# the real chmod captured BEFORE PATH was changed (line 68 prefixes $T/bin for one
# subshell only), which is absolute and so cannot resolve back into this stub.
# `env -u PATH` stops a re-resolution for the same reason.
if [ -n "$REAL_CHMOD" ] && [ -x "$REAL_CHMOD" ]; then
  exec /usr/bin/env -u PATH "$REAL_CHMOD" "$@"
fi
echo "chmod stub: no real chmod to hand off to (REAL_CHMOD='$REAL_CHMOD')" >&2
exit 127
STUB
chmod +x "$T/bin/chmod"
REAL_CHMOD=$(command -v chmod)
export REAL_CHMOD
export MODES_TEST_LOG="$T/chmod.log"
: > "$MODES_TEST_LOG"

# A store that actually HAS a recorded mode, which takes three steps: `snapshot` records
# none (its .mochi/modes is empty), so the bit has to arrive through a landing -- and a
# landing records modes as a change of their OWN, "... (file modes)", exactly as
# `mogi import --mochi` does. So the base to check out is that change, not the content one.
mkdir -p "$T/src/sub"
printf '#!/bin/sh\necho hi\n' > "$T/src/sub/script.sh"
printf 'plain\n' > "$T/src/plain.txt"
mkdir -p "$T/store"
( cd "$T/store" && "$CLI" init >/dev/null && "$CLI" snapshot --agent setup ../src >/dev/null \
    && "$CLI" workspace new w --base 1 >/dev/null ) ||
  { echo "modes_portable_test: the setup snapshot failed" >&2; exit 1; }
"$REAL_CHMOD" +x "$T/store/ws/w/sub/script.sh"
( cd "$T/store" && "$CLI" land --agent modes --intent "mark script.sh executable" w >/dev/null 2>&1 ) ||
  { echo "modes_portable_test: the setup landing failed" >&2; exit 1; }
# the modes change is the one after the content change; find it rather than assume a number
MODEBASE=$( cd "$T/store" && "$CLI" log 2>/dev/null | awk '/\(file modes\)/{print $1; exit}' )
[ -n "$MODEBASE" ] || { echo "modes_portable_test: no '(file modes)' change was landed" >&2; exit 1; }
# and the checkout must really have something to do, or this test proves nothing
( cd "$T/store" && "$CLI" workspace new wcheck --base "$MODEBASE" >/dev/null 2>&1 )
grep -q 'exe sub/script.sh' "$T/store/ws/wcheck/.mochi/modes" 2>/dev/null ||
  { echo "modes_portable_test: the checkout has no mode to apply; the test would be vacuous" >&2; exit 1; }
if ! ( cd "$T/store" && PATH="$T/bin:$PATH" "$CLI" workspace new w2 --base "$MODEBASE" ) > "$T/out" 2>&1; then
  echo "FAIL: workspace new failed with a BSD-like chmod:"
  sed 's/^/    /' "$T/out"
  echo "  chmod calls:"; sed 's/^/    /' "$MODES_TEST_LOG"
  exit 1
fi

fail=0
# No call may pass `--` as an operand.
if grep -q ' -- ' "$MODES_TEST_LOG"; then
  echo "FAIL: a chmod call still passes '--' as an operand:"
  grep ' -- ' "$MODES_TEST_LOG" | sed 's/^/    /'
  fail=1
else
  echo "  ok   no chmod call passes '--'"
fi
# The bit actually arrived, which is the point of the whole step.
if [ -x "$T/store/ws/w2/sub/script.sh" ]; then echo "  ok   the executable bit was applied"
else echo "FAIL: sub/script.sh is not executable after the checkout"; fail=1; fi
if [ -x "$T/store/ws/w2/plain.txt" ]; then echo "FAIL: plain.txt became executable"; fail=1
else echo "  ok   a plain file stayed plain"; fi
# And every operand is option-safe, so dropping `--` cost nothing.
if awk '{for(i=2;i<=NF;i++) if (i>2 && substr($i,1,1)=="-") exit 1}' "$MODES_TEST_LOG"; then
  echo "  ok   no operand begins with '-'"
else
  echo "FAIL: an operand begins with '-'"; fail=1
fi

[ $fail -eq 0 ] && echo "modes_portable_test: ok" || echo "modes_portable_test: FAILED"
exit $fail
