#!/bin/sh
# Usage: sh mode-continuation.sh /absolute/path/to/mochi
set -eu
m=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/home"
cli() { env -i PATH="$PATH" HOME="$tmp/home" LC_ALL=C "$m" "$@"; }
failed=0
for route in --no-mapped --mapped; do
  for case_name in resume explicit other-agent intervening; do
    mkdir -p "$tmp/$route/$case_name/src"
    cd "$tmp/$route/$case_name"
    printf 'unchanged\n' >src/run
    cli init >/dev/null
    cli snapshot --agent seed src >/dev/null
    cli workspace new initial --base head "$route" >/dev/null
    chmod 755 ws/initial/run
    cli land --agent author --intent up initial "$route" >/dev/null
    base=$(cat ws/initial/.mochi/base)
    cli workspace new headcheck --base head "$route" >/dev/null
    test -x ws/headcheck/run
    test "$(cat ws/headcheck/.mochi/base)" -eq "$((base+1))"
    if test "$case_name" = intervening; then
      printf 'more\n' >ws/initial/more
      cli land --agent author --intent content initial "$route" >/dev/null
    fi
    agent=author
    case "$case_name" in
      explicit) cli workspace new fresh --base "$base" "$route" >/dev/null
        ws=fresh; expected=exe ;;
      *) ws=initial; chmod 644 ws/initial/run; expected=plain
         if [ "$case_name" = other-agent ]; then agent=second; fi ;;
    esac
    test ! -x "ws/$ws/run"
    printf 'unrelated\n' > "ws/$ws/note"
    cli land --agent "$agent" --intent next "$ws" "$route" >/dev/null
    cli workspace new verify --base head "$route" >/dev/null
    cmp src/run ws/verify/run
    cmp "ws/$ws/note" ws/verify/note
    actual=plain
    if test -x ws/verify/run; then actual=exe; fi
    echo "$route $case_name base=$base expected=$expected actual=$actual"
    if test "$actual" != "$expected"; then failed=1; fi
  done
done
exit "$failed"

