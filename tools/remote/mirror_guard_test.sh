#!/bin/sh
# The GitHub mirror refuses to push a destructive export (mochi-github-sync, shrink).
# A fast-forward can still delete content: a store with no changes exports to git's
# EMPTY tree, and the commit built from it would remove every file on the branch. The
# cove project's timer did exactly that 152 times in a week against an empty store, and
# only an unauthorised deploy key stopped it (C27-R-mirror-guard).
#
# Checked here, against a scratch repository:
#   1. the premise: `mogi export` of a store with no changes is the empty tree
#   2. an empty export against a 60-path branch is REFUSED
#   3. dropping more than a fifth of the paths is REFUSED
#   4. dropping a fifth or less is allowed (a real deletion still mirrors)
#   5. an export that adds and changes but removes nothing is allowed
#   6. the override file makes a refused push go through
#   7. end to end, through the whole script with a stub environment and a local
#      `origin`: an empty store pushes nothing, a destructive export pushes nothing
#      and fails the unit, and an ordinary change does push
# Usage: tools/remote/mirror_guard_test.sh   (after `lake build mochi mogi`)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
SY=$R/tools/site/mochid/mochi-github-sync
export MOCHI_ALLOW_SHRINK_DIR=$T/allow NAME=cove

cd "$T"; git init -q r; cd r
git config user.email t@t; git config user.name t
i=1; while [ $i -le 60 ]; do printf 'f%s\n' $i > "f$i.txt"; i=$((i + 1)); done
chmod +x f1.txt
git add -A; git commit -qm parent; P=$(git rev-parse HEAD)
[ "$(git ls-tree -r "$P" | wc -l)" -eq 60 ] || fail "the fixture branch is not 60 paths"

# shrink TREE: the guard's verdict for TREE against the parent, as its exit code
verdict() { SHRINK_ONLY=1 sh "$SY" "$PWD" "$1" "$P" 2>"$T/why"; }
why() { tr -d '\n' < "$T/why"; }

# 1. the premise: a store with no changes exports to the empty tree
mkdir -p "$T/empty"; (cd "$T/empty" && "$B/mochi" init >/dev/null)
[ "$(cd "$T/empty" && "$B/mochi" log | wc -l)" -eq 0 ] || fail "the empty store has changes"
(cd "$T/empty" && "$B/mogi" export "$T/r" --branch mochi-export >/dev/null) || fail "export of an empty store"
EMPTY=$(git rev-parse 'mochi-export^{tree}')
[ "$EMPTY" = 4b825dc642cb6eb9a060e54bf8d69288fbee4904 ] ||
  fail "an empty store's export is not the empty tree but $EMPTY"

# 2. the empty export is refused
if verdict "$EMPTY"; then fail "the empty export was allowed"; fi
case "$(why)" in *"REFUSED to push"*"no paths at all"*"60"*) ;;
  *) fail "the empty export's refusal does not say why: $(why)" ;; esac

# 3. dropping more than a fifth (13 of 60) is refused
keep_from() { # keep_from N: a tree of the parent minus f1..fN
  git ls-tree -r "$P" | awk -v n="$1" -F'\t' '{ p = $2; sub(/^f/, "", p); sub(/\.txt$/, "", p)
      if (p + 0 > n) print $0 }' |
    GIT_INDEX_FILE="$T/k.index" git update-index --index-info &&
    GIT_INDEX_FILE="$T/k.index" git write-tree
}
rm -f "$T/k.index"; D13=$(keep_from 13)
[ "$(git ls-tree -r "$D13" | wc -l)" -eq 47 ] || fail "the 13-dropped tree is not 47 paths"
if verdict "$D13"; then fail "dropping 13 of 60 was allowed"; fi
case "$(why)" in *"REFUSED to push"*"drops 13 of the branch's 60"*) ;;
  *) fail "the shrink refusal does not say how many: $(why)" ;; esac

# 4. dropping exactly a fifth (12 of 60) is allowed: a real deletion still mirrors
rm -f "$T/k.index"; D12=$(keep_from 12)
[ "$(git ls-tree -r "$D12" | wc -l)" -eq 48 ] || fail "the 12-dropped tree is not 48 paths"
verdict "$D12" || fail "dropping 12 of 60 was refused: $(why)"

# 5. adding and changing, removing nothing, is allowed
printf 'changed\n' > f2.txt; printf 'added\n' > new.txt
git add -A; GROW=$(git write-tree); git checkout -q -- . ; rm -f new.txt
verdict "$GROW" || fail "an export that removes nothing was refused: $(why)"

# 6. the override file lets a refused push through, and says so
mkdir -p "$MOCHI_ALLOW_SHRINK_DIR"; : > "$MOCHI_ALLOW_SHRINK_DIR/$NAME"
verdict "$EMPTY" || fail "the override did not allow the empty export: $(why)"
case "$(why)" in *"pushing it anyway"*) ;;
  *) fail "the override does not log that it overrode: $(why)" ;; esac
rm -f "$MOCHI_ALLOW_SHRINK_DIR/$NAME"
if verdict "$EMPTY"; then fail "removing the override did not restore the refusal"; fi

# ---- 7. the whole script, with a stub environment and a local origin -------------
# The box-side parts (the registry, the snapshot, the deploy key) are stubbed; the
# guards, their order, and the push decision are the real ones.
cd "$T"
git init -q --bare origin.git
git -C r remote add origin "$T/origin.git"
git -C r push -q origin "$P:refs/heads/cove"
git clone -q "$T/origin.git" mirror
cat > env.sh <<STUB
BIN=$B
project() { NAME=cove PORT=7879 STORE=\$STORE MIRROR=$T/mirror REPO=local BRANCH=cove; }
snapshot() { mkdir -p "\$1"; cp -R "\$STORE/.mochi" "\$1/.mochi"; : > "\$1/.mochi/lock"; }
STUB
run() { STORE=$1 MOCHI_ENV=$T/env.sh sh "$SY" cove 2>"$T/e7"; }
tip() { git -C "$T/origin.git" rev-parse refs/heads/cove; }
before=$(tip)

# an empty store: nothing is pushed, and the unit does not fail
run "$T/empty" || fail "the empty store made the unit fail: $(tr -d '\n' < "$T/e7")"
[ "$(tip)" = "$before" ] || fail "the empty store pushed a commit"
case "$(tr -d '\n' < "$T/e7")" in *"no changes"*) ;;
  *) fail "the empty store did not log why: $(tr -d '\n' < "$T/e7")" ;; esac

# a store that would delete most of the branch: nothing is pushed, and the unit fails
mkdir -p "$T/small/src"; printf 'only\n' > "$T/small/src/f1.txt"
(cd "$T/small" && "$B/mochi" init >/dev/null && "$B/mochi" snapshot --agent t src >/dev/null)
if run "$T/small"; then fail "a 1-path store against a 60-path branch was allowed"; fi
[ "$(tip)" = "$before" ] || fail "the destructive export pushed a commit"
case "$(tr -d '\n' < "$T/e7")" in *"REFUSED to push"*) ;;
  *) fail "the destructive export did not log a refusal: $(tr -d '\n' < "$T/e7")" ;; esac

# an ordinary change does push: the same 60 paths with one edited
mkdir -p "$T/ok/src"; i=1
while [ $i -le 60 ]; do printf 'f%s\n' $i > "$T/ok/src/f$i.txt"; i=$((i + 1)); done
printf 'edited by mochi\n' > "$T/ok/src/f2.txt"
(cd "$T/ok" && "$B/mochi" init >/dev/null && "$B/mochi" snapshot --agent t src >/dev/null)
run "$T/ok" || fail "an ordinary change was refused: $(tr -d '\n' < "$T/e7")"
[ "$(tip)" != "$before" ] || fail "an ordinary change pushed nothing"
[ "$(git -C "$T/origin.git" rev-parse "$(tip)^")" = "$before" ] ||
  fail "the pushed commit is not a fast-forward of the old tip"
[ "$(git -C "$T/origin.git" show "$(tip):f2.txt")" = "edited by mochi" ] ||
  fail "the pushed commit does not carry the edit"

echo PASS
