#!/bin/sh
# A stale writer must not undo unrelated file modes, including paths absent at its base.
# Usage: sh stale-land-modes.sh [mochi [mochid]]. On macOS put GNU chmod on PATH.
set -eu
bin=$(cd "$(dirname "$0")" && pwd)/../../../spec/.lake/build/bin
absolute() { (cd "$(dirname "$1")" && printf '%s/%s\n' "$PWD" "$(basename "$1")"); }
m=$(absolute "${1:-$bin/mochi}")
d=$(absolute "${2:-$bin/mochid}")
t=$(mktemp -d "${TMPDIR:-/tmp}/stale-land.XXXXXXXX")
t=$(cd "$t" && pwd)
pid=
stop() {
    if [ -n "$pid" ]; then
        kill "$pid" 2>/dev/null || :
        wait "$pid" 2>/dev/null || :
        pid=
    fi
}
trap 'stop; rm -rf "$t"' EXIT
trap 'exit 2' HUP INT TERM
mkdir "$t/home"
run() { env -i PATH="$PATH" HOME="$t/home" LC_ALL=C NO_PROXY=127.0.0.1 "$m" "$@"; }
client() {
    case "$route" in
        loaded) run "$@" --no-mapped ;;
        mapped) run "$@" --mapped ;;
        daemon) run "$@" --remote "http://127.0.0.1:$port" ;;
    esac
}
checkout() { client workspace new "$1" --base head >/dev/null; }
submit() { client land --agent "$1" --intent "mode test $1" "$1" >/dev/null; }
bad=0
check() {
    path=ws/$view/$1
    case "$2" in
        exe) [ -f "$path" ] && [ ! -L "$path" ] && [ -x "$path" ] && cmp -s "$path" "$3" && return 0 ;;
        plain) [ -f "$path" ] && [ ! -L "$path" ] && [ ! -x "$path" ] && cmp -s "$path" "$3" && return 0 ;;
        link) [ -L "$path" ] && [ "$(readlink "$path")" = "$3" ] && return 0 ;;
        gone) [ ! -e "$path" ] && [ ! -L "$path" ] && return 0 ;;
    esac
    echo "FAIL $route $view $1 expected $2" >&2
    bad=1
}
peer_checks() {
    check peer-up exe src/peer-up
    check peer-down plain src/peer-down
    check added exe reference
    check added-link link target
    check target plain src/target
}
for route in loaded mapped daemon; do
    mkdir -p "$t/$route/store" "$t/$route/client" "$t/$route/store/src"
    cd "$t/$route/store"
    for name in up down peer-up peer-down tool target; do printf '%s\n' "$name" > "src/$name"; done
    run init >/dev/null
    run snapshot --agent seed src >/dev/null
    if [ "$route" = daemon ]; then
        port=$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1])')
        env -i PATH="$PATH" HOME="$t/home" LC_ALL=C "$d" serve --hot --footprint --plan-pool 2 --port "$port" >../daemon.log 2>&1 &
        pid=$!
        i=0
        until grep -Fq "ready on 127.0.0.1:$port (footprint;" ../daemon.log; do
            i=$((i+1))
            if [ "$i" -ge 300 ] || ! kill -0 "$pid" 2>/dev/null; then cat ../daemon.log; exit 2; fi
            sleep 0.1
        done
        cd ../client
        ln -s ../store/src src
    fi
    checkout initial
    chmod 755 ws/initial/down ws/initial/peer-down ws/initial/tool
    ln -s target ws/initial/alias
    submit initial
    checkout stale
    # A failed filesystem walk cannot serve as evidence that every file is plain.
    mkdir -p "$t/incomplete"
    printf '#!/bin/sh\nexit 2\n' >"$t/incomplete/find"
    chmod 755 "$t/incomplete/find"
    cp ws/stale/.mochi/base before
    if (PATH="$t/incomplete:$PATH" client land --agent stale --intent incomplete stale) >out 2>err; then
        echo "FAIL $route accepted a failed mode walk" >&2
        exit 1
    fi
    grep -q 'cannot read file modes' err
    cmp before ws/stale/.mochi/base
    checkout peer
    cmp ws/stale/.mochi/base ws/peer/.mochi/base
    view=stale
    check tool exe src/tool
    check alias link target
    check down exe src/down
    check up plain src/up
    chmod 755 ws/peer/peer-up
    chmod 644 ws/peer/peer-down
    printf 'new content\n' > reference
    cp reference ws/peer/added
    chmod 755 ws/peer/added
    ln -s target ws/peer/added-link
    submit peer
    checkout intermediate
    view=intermediate
    peer_checks
    [ "$(cat ws/intermediate/.mochi/base)" -ge "$(( $(cat ws/stale/.mochi/base) + 2 ))" ]
    chmod 755 ws/stale/up
    chmod 644 ws/stale/down
    mv ws/stale/tool ws/stale/moved
    mv ws/stale/alias ws/stale/moved-link
    submit stale
    checkout final
    view=final
    peer_checks
    check up exe src/up
    check down plain src/down
    check moved exe src/tool
    check moved-link link target
    check tool gone
    check alias gone
    chmod 644 ws/stale/up
    chmod 755 ws/stale/down
    client land --agent stale --intent "undo mode edits" stale >/dev/null
    checkout again
    view=again
    peer_checks
    check up plain src/up
    check down exe src/down
    check moved exe src/tool
    check moved-link link target
    stop
    echo "checked $route"
done
exit "$bad"

