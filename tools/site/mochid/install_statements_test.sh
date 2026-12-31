#!/bin/sh
# install-statements.sh must refuse to install a leanfacts that is not the one the
# deployed sources build.
#
# This is the bug it guards: deploy-from-mochi.sh copies the previous deploy's
# build directory into the new checkout (`cp -a $B/src/spec/.lake`), which brings
# `.lake/build/bin/leanfacts` with it, and the script used to build leanfacts only
# when the checkout had none -- so every deploy after the first installed the
# copied binary unchanged, Lake was never asked, and a fix to LeanFacts.lean sat
# on main for two deploys while the statement check kept being OOM-killed with
# byte-identical figures.
#
# The guard is Lake's own verdict: `lake build --no-build leanfacts` exits
# non-zero if anything would be rebuilt. The cases below use a fake `lake` so the
# test needs no toolchain and no network.
# Usage: tools/site/mochid/install_statements_test.sh
set -eu
MOCHI_TEST_REAL_INSTALL=$(command -v install)
MOCHI_TEST_REAL_MV=$(command -v mv)
export MOCHI_TEST_REAL_INSTALL MOCHI_TEST_REAL_MV
D=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }

# A checkout: the script reads $SRC/tools/site/mochid and $SRC/spec.
setup() { # setup CASE LAKE_BEHAVIOUR
  C=$T/$1; mkdir -p "$C/src/spec/.lake/build/bin" "$C/bin" "$C/fake"
  mkdir -p "$C/src/tools/site/mochid" "$C/src/.mochi"
  cp "$D/../../checked_history.py" "$C/src/tools/"
  cp "$D/mochi-statement-check" "$C/src/tools/site/mochid/"
  echo 1537 > "$C/src/.mochi/base"
  printf 'STALE\n' > "$C/src/spec/.lake/build/bin/leanfacts"
  chmod +x "$C/src/spec/.lake/build/bin/leanfacts"
  cat > "$C/fake/lake" <<SH
#!/bin/sh
# \$1 is "build". A --no-build query is the freshness verdict.
for a in "\$@"; do [ "\$a" = --no-build ] && { exit $2; }; done
# a real build writes the binary these sources make
printf 'FRESH\n' > "$C/src/spec/.lake/build/bin/leanfacts"
chmod +x "$C/src/spec/.lake/build/bin/leanfacts"
echo "Build completed successfully (1 job)."
SH
  chmod +x "$C/fake/lake"
  # the script wants the box's `mochi` user; the rest of its work (the units, the
  # toolchain copy) runs after the install and is not what this tests, so the
  # assertions below are about the installed binary and the ORDER of the refusal,
  # not about the script running to completion in a sandbox.
  cat > "$C/fake/id" <<'SH'
#!/bin/sh
[ "$1" = mochi ] && exit 0
exec /run/current-system/sw/bin/id "$@"
SH
  chmod +x "$C/fake/id"
}

run() { # run CASE  -> exit code in $rc, output in $C/out
  C=$T/$1
  set +e
  ( cd "$C" && PATH="$C/fake:$PATH" SRC="$C/src" MOCHI_BIN_DIR="$C/bin" \
      sh "$D/install-statements.sh" ) > "$C/out" 2>&1
  rc=$?
  set -e
}

# 1. Lake rebuilds and then says the target is current: the FRESH binary installs.
setup fresh 0
run fresh
cmp "$D/../../checked_history.py" "$T/fresh/bin/checked_history.py" || fail "history module missing or stale"
[ -x "$T/fresh/bin/leanfacts" ] || fail "fresh: nothing was installed: $(tail -3 "$T/fresh/out")"
grep -q FRESH "$T/fresh/bin/leanfacts" || fail "fresh: installed binary is not the one the build wrote"
if grep -q STALE "$T/fresh/bin/leanfacts"; then fail "fresh: the stale binary was installed"; fi

# 2. Lake leaves the stale binary in place and says it WOULD rebuild -- which is
#    exactly the deploy that copied a previous .lake. The script must refuse.
setup stale 3
# this fake lake does not rewrite the binary at all
cat > "$T/stale/fake/lake" <<'SH'
#!/bin/sh
for a in "$@"; do [ "$a" = --no-build ] && exit 3; done
echo "Build completed successfully (0 jobs)."
SH
chmod +x "$T/stale/fake/lake"
run stale
[ "$rc" != 0 ] || fail "stale: the script exited 0 with a binary Lake would rebuild"
grep -q "not current for its sources" "$T/stale/out" \
  || fail "stale: it failed but did not say why: $(tail -3 "$T/stale/out")"
if [ -e "$T/stale/bin/leanfacts" ]; then fail "stale: it installed the binary anyway"; fi

# 3. The script half: an install that silently does not replace
#    $BIN/mochi-statement-check must be caught, for the same reason as the
#    binary. The fake `install` below passes everything through except that one
#    destination, which it leaves alone.
setup script 0
mkdir -p "$T/script/bin"
printf 'OLD SCRIPT\n' > "$T/script/bin/mochi-statement-check"
chmod +x "$T/script/bin/mochi-statement-check"
cat > "$T/script/fake/install" <<'SH'
#!/bin/sh
for a in "$@"; do
  case $a in *mochi-statement-check.new) exit 0 ;; esac
done
exec "$MOCHI_TEST_REAL_INSTALL" "$@"
SH
chmod +x "$T/script/fake/install"
cat > "$T/script/fake/mv" <<'SH'
#!/bin/sh
for a in "$@"; do
  case $a in *mochi-statement-check) exit 0 ;; esac
done
exec "$MOCHI_TEST_REAL_MV" "$@"
SH
chmod +x "$T/script/fake/mv"
run script
[ "$rc" != 0 ] || fail "script: exited 0 with a stale mochi-statement-check installed"
grep -q "is not the script in" "$T/script/out" \
  || fail "script: it failed but not about the script: $(tail -3 "$T/script/out")"
grep -q "OLD SCRIPT" "$T/script/bin/mochi-statement-check" \
  || fail "script: the fixture did not actually keep the stale script"

echo "install-statements.sh refuses a stale install: ok (fresh installs; a stale leanfacts and a stale mochi-statement-check are each refused with a reason)"
