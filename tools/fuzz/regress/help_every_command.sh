#!/bin/sh
# `mochi COMMAND --help` answers for that command, with no store and without running it, and
# arguments that do not parse get that command's usage. `mochi land --help` used to answer
# "--help is not a workspace", and `mochi log -n x` listed every other command.
set -eu
M=${1:?usage: help_every_command.sh MOCHI [MOCHID]}
case $M in /*) ;; *) M=$PWD/$M ;; esac
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
MOCHI_TELEMETRY=0; export MOCHI_TELEMETRY
unset MOCHI_REMOTE
fail() { echo "FAIL: $*"; exit 1; }
n=0
"$M" --help | sed -n 's/^mochi //p' | sed -E 's/^(workspace [a-z]+|[a-z-]+).*/\1/' | sort -u > all
grep -qx land all || fail "the overview does not list land"
while read -r c; do
  for form in "$c --help" "$c -h" "help $c"; do
    # shellcheck disable=SC2086
    "$M" $form > out 2> err < /dev/null || fail "mochi $form exits $?: $(head -1 err)"
    grep -q "^usage: .*mochi $c" out || fail "mochi $form does not give its usage: $(head -1 out)"
    [ ! -s err ] || fail "mochi $form writes to stderr"
  done
  n=$((n + 1))
done < all
[ "$n" -ge 30 ] || fail "only $n commands listed"
[ "$(ls -A | tr '\n' ' ')" = "all err out " ] || fail "asking for help wrote something: $(ls -A)"
bad() { # bad USAGE ARGS...: exit 2 and only that command's usage
  want=$1; shift; rc=0; "$M" "$@" > out 2> err < /dev/null || rc=$?
  [ $rc = 2 ] || fail "mochi $*: exit $rc, expected 2"
  [ "$(head -c ${#want} err)" = "$want" ] || fail "mochi $*: $(head -1 err)"
  [ "$(grep -c '^usage:' err)" = 1 ] || fail "mochi $*: usage of other commands too"
}
bad 'usage: mochi log [-n N]' log -n x
bad 'usage: mochi show N|PATH' show a b
bad 'usage: mochi log [-n N]' log --frob
bad 'error: no command commit' commit
rc=0; "$M" land --intent --help nows > out 2> err || rc=$?
if [ $rc = 0 ] || grep -q '^usage' out; then fail "an option's value was taken as a request for help"; fi
echo "help_every_command: $n commands, pass"
