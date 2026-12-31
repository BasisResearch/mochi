#!/bin/sh
# The local source-text gate (C31-R-textgate-scope): `mochi land` on a store on
# this disk refuses what the box refuses, on the local path, and the refusal
# changes nothing. Before this the gate lived only in `Mochi.Remote`, so the
# text rule reached a local project only by an agent running
# tools/no_sorry_text.py by hand (tools/fuzz/regress/textgate_local_vs_remote.sh
# found that as a local/remote disagreement on the same bytes).
#
# Usage: tools/textgate_local_test.sh [MOCHI]
. "$(dirname "$0")/fuzz/checked_store.sh"
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
TOK="so""rry"                 # not the literal token, so this file is not flagged
ND="native_""decide"
bad=0
note() { echo "  $*"; }

mkdir -p "$T/seed/src"
printf 'theorem zero : 0 = 0 := rfl\n' > "$T/seed/src/A.lean"
checked_store "$M" "$T/seed" "$T/seed/src" || fail "seed"
seed() {                      # a store with one clean change and a workspace
  rm -rf "$T/s"; mkdir -p "$T/s"
  cp -R "$T/seed/.mochi" "$T/s/" || fail "copy seed"
  (cd "$T/s" && $M workspace new a --base 1 >/dev/null 2>&1) || fail "workspace"
}

# The store's state, so a refusal can be shown to have changed nothing.
state() { (cd "$T/s" && wc -c < .mochi/objects; wc -c < .mochi/log; $M log 2>/dev/null | tail -1); }

# $1 description, $2 expected (refuse|land), $3.. extra land flags
land_is() {
  d=$1; want=$2; shift 2
  before=$(state)
  out=$(cd "$T/s" && $M land --agent a --intent "$d" "$@" a 2>&1); rc=$?
  after=$(state)
  case "$want" in
    refuse)
      if [ "$rc" = 0 ]; then echo "FAIL: $d: exit 0, expected a refusal"; bad=1; return; fi
      case "$out" in
        *"refused: Lean text gate"*) note "ok: $d refused: $(echo "$out" | head -1)" ;;
        *) echo "FAIL: $d: refused with the wrong message: $out"; bad=1; return ;;
      esac
      if [ "$before" != "$after" ]; then
        echo "FAIL: $d: the refusal changed the store"; bad=1; return
      fi ;;
    land)
      if [ "$rc" != 0 ]; then echo "FAIL: $d: exit $rc, expected a landing: $out"; bad=1; return; fi
      case "$out" in
        *landed*) note "ok: $d landed" ;;
        *) echo "FAIL: $d: no landing in: $out"; bad=1 ;;
      esac ;;
  esac
}

echo "1. a dead sorry, on the local path"
seed
printf 'theorem one : 1 = 1 := by\n  rfl\n  all_goals %s\n' "$TOK" > "$T/s/ws/a/D.lean"
land_is "dead sorry" refuse

echo "2. a standalone admit and a dead native_decide"
seed
printf 'theorem one : 1 = 1 := by\n  %s\n' "admit" > "$T/s/ws/a/D.lean"
land_is "standalone admit" refuse
seed
printf 'theorem one : 1 = 1 := by\n  rfl\n  all_goals %s\n' "$ND" > "$T/s/ws/a/D.lean"
land_is "dead native_decide" refuse

echo "3. what the rule permits still lands"
seed
printf -- '-- %s in a comment\ntheorem one : 1 = 1 := by rfl\n' "$TOK" > "$T/s/ws/a/D.lean"
printf 'def f (admit : Nat) : Nat := admit + 1\n' > "$T/s/ws/a/E.lean"
printf 'def s : String := "%s"\n' "$TOK" > "$T/s/ws/a/F.lean"
land_is "comment, identifier and string" land

echo "4. a non-Lean file carrying the token lands"
seed
printf 'a %s in prose\n' "$TOK" > "$T/s/ws/a/notes.md"
land_is "token in a .md file" land

echo "5. the JSON refusal"
seed
printf 'theorem one : 1 = 1 := by\n  rfl\n  all_goals %s\n' "$TOK" > "$T/s/ws/a/D.lean"
out=$(cd "$T/s" && $M land --agent a --intent j --json a 2>&1); rc=$?
case "$out" in
  *'"ok":false'*'text gate'*) note "ok: --json refusal: $out" ;;
  *) echo "FAIL: --json refusal: exit $rc: $out"; bad=1 ;;
esac

echo "6. retired settings cannot exempt an edit"
seed
printf 'theorem one : 1 = 1 := by\n  rfl\n  all_goals %s\n' "$TOK" > "$T/s/ws/a/D.lean"
before_wal=$(cksum "$T/s/.mochi/objects" "$T/s/.mochi/log") || fail "read WAL"
for setting in "gate off" "scope written"; do
  printf '%s\n' "$setting" > "$T/s/.mochi/textgate"
  land_is "$setting" refuse
  test "$before_wal" = "$(cksum "$T/s/.mochi/objects" "$T/s/.mochi/log")" || fail "changed WAL"
done
printf 'theorem one : 1 = 1 := by rfl\n' > "$T/s/ws/a/D.lean"
land_is "repaired edit" land

[ "$bad" = 0 ] && echo "textgate_local_test: PASS"
exit "$bad"
