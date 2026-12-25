#!/bin/sh
# C31-R-certify-scope: `leanfacts certify` must be runnable, and must say why when it is not.
#
# THREE FAULTS IT COULD NOT GET PAST, all found while trying to certify 2111's meaning changes:
#
# 1. It imported EVERY module under Mochi/ into one environment. Many of them declare `main`
#    (Mochi/Foot/Check/P1, P2, P3, P5, P6, MergedView, Mochi/Disk/Reads, Mochi/Fields/Board,
#    Mochi/Foot/ColdRows, Mochi/Forge/HeadDiskRun, ...), so it aborted with "import
#    Mochi.Foot.Check.P2 failed, environment already contains 'main' from Mochi.Foot.Check.P1".
#    It now imports only the modules that DECLARE the requested names; `importModules` pulls
#    their transitive imports, which is all a `NAME_stock` twin and the theorem stating the
#    equality need, since both live beside the definition.
# 2. Because it imported everything, it also required everything BUILT: 25 modules reported
#    "target is out-of-date" under the default lake target (Mochi.Disk.RTab2Read,
#    Mochi.Foot.BuildAudit, ...), so it refused with "the build is not current" on a tree that
#    was perfectly current for the names asked about. The freshness check is now scoped too.
# 3. Run from anywhere but the tree, elan selects the default toolchain and the first olean read
#    dies with "failed to read file '.../v4.29.1/lib/lean/Init.olean', incompatible header",
#    which names neither the tree nor the toolchain. It now compares `lean-toolchain` against the
#    running version and says so.
#
# WHAT THIS DOES NOT TOUCH: what counts as certified. The acceptance rule is still POLICY-A's --
# a `NAME_stock` in the tree, a theorem proving `NAME = NAME_stock` plainly or pointwise, and
# standard axioms only. Only reachability and diagnostics changed.
#
# Usage: tools/fuzz/regress/leanfacts_certify.sh [MOCHI] [MOCHID] [LEANFACTS]
# The first two are run_all.sh's convention and are unused here; LEANFACTS is the third, as
# LANDCOST is in conflicts_read_path.sh. Taking LEANFACTS as $1 made the suite hand this the
# `mochi` binary and every assertion failed against its usage text.
set -u
R=$(cd "$(dirname "$0")/../../.." && pwd)
SPEC="$R/spec"
LF=${3:-$SPEC/.lake/build/bin/leanfacts}
[ -x "$LF" ] || { echo "setup: no leanfacts at $LF"; exit 2; }
[ -f "$SPEC/lean-toolchain" ] || { echo "setup: no lean-toolchain in $SPEC"; exit 2; }
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
bad=0

# (1) a name WITH a stock twin and a proved equality certifies, and the `main` collision is gone.
( cd "$SPEC" && "$LF" certify . Mochi.Foot.EverydayIndexed.plan ) > "$T/ok.json" 2>&1
rc=$?
case "$(cat "$T/ok.json")" in *"already contains 'main'"*)
  echo "FAIL: certify still imports the whole tree and collides on 'main'"; bad=1 ;; *) ;; esac
case "$(cat "$T/ok.json")" in *"is not current"*)
  echo "FAIL: certify demanded a build it does not need: $(head -1 "$T/ok.json")"; bad=1 ;; *) ;; esac
[ "$rc" = 0 ] || { echo "FAIL: certify of a certifiable name exited $rc"; head -3 "$T/ok.json"; bad=1; }
case "$(cat "$T/ok.json")" in *'"name": "Mochi.Foot.EverydayIndexed.plan"'*) ;; *)
  echo "FAIL: certify did not report the name it was given"; bad=1 ;; esac
case "$(cat "$T/ok.json")" in *'"uncertified": []'*) ;; *)
  echo "FAIL: a name with a proved stock equality came back uncertified"; head -6 "$T/ok.json"; bad=1 ;; esac
case "$(cat "$T/ok.json")" in *'"axioms": ["propext", "Classical.choice", "Quot.sound"]'*) ;; *)
  echo "FAIL: certify did not record the standard axioms it checked"; bad=1 ;; esac

# (2) a name with NO stock twin is refused, and the reason names what is missing. This is the
#     half that keeps the rule intact: reachability must not become acceptance.
( cd "$SPEC" && "$LF" certify . Mochi.Foot.EverydayIndexed.rrActions ) > "$T/no.json" 2>&1
rc2=$?
[ "$rc2" = 3 ] || { echo "FAIL: a name with no _stock twin exited $rc2, expected 3"; bad=1; }
case "$(cat "$T/no.json")" in *"no stock definition"*) ;; *)
  echo "FAIL: certify did not say the stock definition is missing"; head -4 "$T/no.json"; bad=1 ;; esac

# (3) a name no module declares. `Mochi.lean` matches any `Mochi.*` prefix, so the module
#     search finds SOMETHING; what must not happen is blaming a missing stock for a name that
#     is not declared at all, which reads as "write a _stock" when the name is simply wrong.
( cd "$SPEC" && "$LF" certify . Mochi.Nope.NoSuchModule.thing ) > "$T/none.json" 2>&1
rc3=$?
[ "$rc3" = 3 ] || { echo "FAIL: an undeclared name exited $rc3, expected 3"; bad=1; }
case "$(cat "$T/none.json")" in *"no declaration"*) ;; *)
  echo "FAIL: certify did not say the declaration is absent: $(head -3 "$T/none.json" | tr -d '\n')"; bad=1 ;; esac
case "$(cat "$T/none.json")" in *"no stock definition"*)
  echo "FAIL: certify blamed a missing _stock for a name that is not declared at all"; bad=1 ;; *) ;; esac

# (4) run from OUTSIDE the tree, which is the real toolchain trap: elan takes the toolchain from
#     the working directory, so from the repo root it selects the default one and every olean
#     read fails with "Init.olean, incompatible header", naming neither the tree nor the
#     toolchain. Only assert this where the default really differs from the tree's.
TCV=$(sed -n 's/.*:\(v[0-9.]*\).*/\1/p' "$SPEC/lean-toolchain")
( cd "$R" && "$LF" certify spec Mochi.Foot.EverydayIndexed.plan ) > "$T/tc.json" 2>&1
rc4=$?
if [ "$rc4" = 0 ]; then
  echo "  (the toolchain outside the tree matches $TCV, so the trap cannot fire here)"
else
  case "$(cat "$T/tc.json")" in *"running against the sysroot"*) ;; *)
    echo "FAIL: certify outside the tree exited $rc4 without naming the toolchain: $(head -1 "$T/tc.json")"; bad=1 ;; esac
  case "$(cat "$T/tc.json")" in *"incompatible header"*)
    echo "FAIL: certify still dies on the olean header instead of naming the toolchain"; bad=1 ;; *) ;; esac
  [ "$rc4" = 4 ] || { echo "FAIL: a toolchain mismatch exited $rc4, expected 4"; bad=1; }
fi

[ "$bad" = 0 ] || exit 1
echo "PASS leanfacts certify: scoped imports (no 'main' collision), scoped freshness, and named diagnostics for a missing stock, an undeclared name and a toolchain mismatch"
