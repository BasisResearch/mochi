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
#   8. a run whose store has not moved since the last mirror does nothing at all, a
#      landing makes the next run mirror it, and a REFUSED run leaves the stamp alone
#      so the next run tries again (the export is this unit's whole cost)
# Usage: tools/remote/mirror_guard_test.sh   (after `lake build mochi mogi`)
. "$(dirname "$0")/../fuzz/checked_store.sh"
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
SY=$R/tools/site/mochid/mochi-github-sync
export MOCHI_ALLOW_SHRINK_DIR=$T/allow MOCHI_MIRROR_STAMP_DIR=$T/stamps NAME=cove
export MOCHI_MIRROR_HOLD_DIR=$T/holds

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
[ ! -s "$T/empty/.mochi/objects" ] || fail "the empty store has changes"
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
snapshot() {
  echo snapshot >> "$T/snapshots"
  if [ "\${MAKE_HOLD_DURING_SNAPSHOT:-}" = 1 ]; then : > "$MOCHI_MIRROR_HOLD_DIR/cove"; fi
  mkdir -p "\$1"; cp -R "\$STORE/.mochi" "\$1/.mochi"; : > "\$1/.mochi/lock"
}
STUB
run() { STORE=$1 MOCHI_ENV=$T/env.sh sh "$SY" cove 2>"$T/e7"; }
tip() { git -C "$T/origin.git" rev-parse refs/heads/cove; }
before=$(tip)

# The store holds the branch's 60 paths (and the policy its genesis adds).
mkdir -p "$T/ok" "$T/src"; i=1
while [ $i -le 60 ]; do printf 'f%s\n' $i > "$T/src/f$i.txt"; i=$((i + 1)); done
checked_store "$B/mochi" "$T/ok" "$T/src" || fail "genesis"
(cd "$T/ok" && "$B/mochi" workspace new w --base head >/dev/null)
land_ok() { printf '%s\n' "$2" > "$T/ok/ws/w/$1"; (cd "$T/ok" && "$B/mochi" land w >/dev/null); }

# an empty store: nothing is pushed, and the unit does not fail
run "$T/empty" || fail "the empty store made the unit fail: $(tr -d '\n' < "$T/e7")"
[ "$(tip)" = "$before" ] || fail "the empty store pushed a commit"
case "$(tr -d '\n' < "$T/e7")" in *"no changes"*) ;;
  *) fail "the empty store did not log why: $(tr -d '\n' < "$T/e7")" ;; esac

# a store that would delete most of the branch: nothing is pushed, and the unit fails
mkdir "$T/small"; cp -R "$T/ok/.mochi" "$T/small/.mochi"
(cd "$T/small" && "$B/mochi" workspace new cut --base head >/dev/null && rm ws/cut/f?.txt ws/cut/f??.txt &&
  printf 'only\n' > ws/cut/f1.txt && "$B/mochi" land cut >/dev/null) || fail "the landing that deletes most of the store"
if run "$T/small"; then fail "a store with one of the 60 paths against a 60-path branch was allowed"; fi
[ "$(tip)" = "$before" ] || fail "the destructive export pushed a commit"
case "$(tr -d '\n' < "$T/e7")" in *"REFUSED to push"*) ;;
  *) fail "the destructive export did not log a refusal: $(tr -d '\n' < "$T/e7")" ;; esac

# an ordinary change does push: the same 60 paths with one edited
land_ok f2.txt 'edited by mochi' || fail "the ordinary landing"
run "$T/ok" || fail "an ordinary change was refused: $(tr -d '\n' < "$T/e7")"
[ "$(tip)" != "$before" ] || fail "an ordinary change pushed nothing"
[ "$(git -C "$T/origin.git" rev-parse "$(tip)^")" = "$before" ] ||
  fail "the pushed commit is not a fast-forward of the old tip"
[ "$(git -C "$T/origin.git" show "$(tip):f2.txt")" = "edited by mochi" ] ||
  fail "the pushed commit does not carry the edit"


# ---- 8. nothing to mirror when nothing has landed ------------------------------
# The export costs about 21 CPU-minutes and 5.3 GB on the cove store, which is what
# killed cove's hourly run at TimeoutStartSec=30min. A run whose store has not moved
# since the last run that reached GitHub does nothing at all.
nocommits() { git -C "$T/origin.git" rev-list --count refs/heads/cove; }
n8=$(nocommits); tip8=$(tip)
run "$T/ok" || fail "the repeat run failed: $(tr -d '\n' < "$T/e7")"
case "$(tr -d '\n' < "$T/e7")" in *"nothing has landed"*) ;;
  *) fail "the repeat run did not skip: $(tr -d '\n' < "$T/e7")" ;; esac
[ "$(tip)" = "$tip8" ] || fail "the repeat run pushed a commit"
[ "$(nocommits)" = "$n8" ] || fail "the repeat run added a commit"
[ -s "$MOCHI_MIRROR_STAMP_DIR/cove.at" ] || fail "the pushing run wrote no stamp"

# a landing moves the log, so the next run mirrors it
land_ok f3.txt 'landed after the mirror' || fail "the landing after the mirror"
run "$T/ok" || fail "the run after a landing failed: $(tr -d '\n' < "$T/e7")"
[ "$(tip)" != "$tip8" ] || fail "the run after a landing pushed nothing"
[ "$(git -C "$T/origin.git" show "$(tip):f3.txt")" = "landed after the mirror" ] ||
  fail "the run after a landing did not carry the new content"

# a REFUSED run leaves the stamp alone, so the next run tries again rather than
# reporting success for a state GitHub never got
if run "$T/small"; then fail "the destructive export was allowed on the retry"; fi
case "$(tr -d '\n' < "$T/e7")" in *"REFUSED to push"*) ;;
  *) fail "a refused run skipped instead of refusing again: $(tr -d '\n' < "$T/e7")" ;; esac

# A held project exits before even the unchanged-log shortcut or snapshot.
mkdir -p "$MOCHI_MIRROR_HOLD_DIR"; : > "$MOCHI_MIRROR_HOLD_DIR/cove"
held_tip=$(tip); held_stamp=$(cat "$MOCHI_MIRROR_STAMP_DIR/cove.at")
held_snapshots=$(wc -l < "$T/snapshots")
run "$T/ok" || fail "a held mirror failed"
case "$(cat "$T/e7")" in *"mirror held by"*"nothing was pushed"*) ;;
  *) fail "a held mirror did not log the hold" ;; esac
[ "$(tip)" = "$held_tip" ] || fail "a held mirror pushed"
[ "$(cat "$MOCHI_MIRROR_STAMP_DIR/cove.at")" = "$held_stamp" ] || fail "a held mirror advanced its stamp"
[ "$(wc -l < "$T/snapshots")" = "$held_snapshots" ] || fail "a held mirror took a snapshot"

# A hold created after the early check must still stop a completed export.
rm "$MOCHI_MIRROR_HOLD_DIR/cove"
STORE=$T/ok MOCHI_ENV=$T/env.sh MOCHI_MIRROR_STAMP_DIR=$T/late-stamps \
  MAKE_HOLD_DURING_SNAPSHOT=1 sh "$SY" cove 2>"$T/e7" || fail "a late hold failed"
case "$(cat "$T/e7")" in *"mirror held by"*) ;; *) fail "the late hold was ignored" ;; esac
[ "$(tip)" = "$held_tip" ] || fail "a late hold pushed"
[ ! -e "$T/late-stamps/cove.at" ] || fail "a late hold marked the store mirrored"

# A hold arriving during fetch must also stop an unchanged-tree run marking it.
rm "$MOCHI_MIRROR_HOLD_DIR/cove"; mkdir "$T/git-wrapper"
real_hold_git=$(command -v git)
cat > "$T/git-wrapper/git" <<'WRAPPER'
#!/bin/sh
"$REAL_HOLD_GIT" "$@"; code=$?
if [ "$code" = 0 ] && [ "${1:-}" = -C ] && [ "${3:-}" = fetch ]; then
  : > "$MOCHI_MIRROR_HOLD_DIR/cove"
fi
exit "$code"
WRAPPER
chmod +x "$T/git-wrapper/git"
PATH=$T/git-wrapper:$PATH REAL_HOLD_GIT=$real_hold_git STORE=$T/ok MOCHI_ENV=$T/env.sh \
  MOCHI_MIRROR_STAMP_DIR=$T/fetch-stamps sh "$SY" cove 2>"$T/e7" || fail "a fetch-time hold failed"
case "$(cat "$T/e7")" in *"mirror held by"*) ;; *) fail "the fetch-time hold was ignored" ;; esac
[ "$(tip)" = "$held_tip" ] || fail "a fetch-time hold pushed"
[ ! -e "$T/fetch-stamps/cove.at" ] || fail "a fetch-time hold advanced the stamp"

# Releasing this project's hold allows its next real change to mirror normally.
rm "$MOCHI_MIRROR_HOLD_DIR/cove"
land_ok f4.txt 'after release' || fail "the landing after the release"
run "$T/ok" || fail "releasing the hold did not restore the mirror"
[ "$(tip)" != "$held_tip" ] || fail "the released mirror pushed nothing"
[ "$(git -C "$T/origin.git" show "$(tip):f4.txt")" = 'after release' ] || fail "the released mirror lost the new content"

echo PASS
