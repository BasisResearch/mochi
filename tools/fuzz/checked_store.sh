# Source from a test before changing directory. All state stays under its scratch store.
# The migrator owns genesis. Later revisions must use workspaces and checked land.
checked_store() {
  fixture_root=$(mktemp -d "$2/.genesis.XXXXXX") || return 1
  fixture_bin=$(CDPATH= cd -- "$(dirname "$1")" && pwd) || return 1
  python3 "$fixture_bin/../../../../tools/fuzz/checked_genesis.py" \
    --mochi "$1" --mochid "$fixture_bin/mochid" --source "$3" \
    --store "$fixture_root/store" --env "$fixture_root/env" >&2 || return 1
  test ! -e "$2/.mochi" || return 1
  mv "$fixture_root/store/.mochi" "$2/.mochi" || return 1
  . "$fixture_root/env"
}

# served_land STORE WS [LAND-ARGS...]: land a workspace of STORE through a daemon that runs
# only for this. For bulk content: the one-shot client holds a large edit many times over.
served_land() {
  served_store=$1 served_ws=$2; shift 2
  served_dir=$(CDPATH= cd -- "$fixture_bin/../../../.." && pwd) || return 1
  served_port=$(python3 "$served_dir/tools/remote/free_port.py") || return 1
  served_log=$(mktemp "$fixture_root/served.XXXXXX") || return 1
  (cd "$served_store" && exec "$fixture_bin/mochid" serve --port "$served_port") >"$served_log" 2>&1 &
  served_pid=$!
  served_i=0
  until grep -q 'ready on' "$served_log"; do
    served_i=$((served_i + 1))
    [ "$served_i" -lt 600 ] && kill -0 "$served_pid" 2>/dev/null || { tail -5 "$served_log" >&2; return 1; }
    sleep .1
  done
  served_rc=0
  (cd "$served_store" && "$fixture_bin/mochi" land "$@" "$served_ws" --remote "http://127.0.0.1:$served_port") || served_rc=$?
  kill "$served_pid"; wait "$served_pid" 2>/dev/null || :
  rm -f "$served_store/ws/$served_ws/.mochi/remote"    # it stays a workspace of the local store
  return "$served_rc"
}

# Run in the client directory. Verify the rejection, not just a nonzero exit.
stale_proposal() {
  stale_cli=$1 stale_store=$2 stale_ws=$3 stale_file=$4
  shift 4
  stale_base=$(cat "ws/$stale_ws/.mochi/base") || return 1
  stale_bytes=$(cksum < "ws/$stale_ws/$stale_file") || return 1
  stale_before=$(cksum "$stale_store/.mochi/objects" "$stale_store/.mochi/log") || return 1
  stale_rc=0
  stale_out=$("$stale_cli" land "$@" "$stale_ws" 2>&1) || stale_rc=$?
  [ "$stale_rc" = 1 ] && printf '%s\n' "$stale_out" | grep -Eq '^refused: (proposal does not extend the checked frontier|stale or flagged edit)\.' ||
    { echo "expected stale refusal, got $stale_rc: $stale_out" >&2; return 1; }
  proposal=$(printf '%s\n' "$stale_out" | awk '/^private proposal P-/{print $3}')
  test -n "$proposal" &&
    [ "$stale_before" = "$(cksum "$stale_store/.mochi/objects" "$stale_store/.mochi/log")" ] &&
    [ "$stale_base" = "$(cat "ws/$stale_ws/.mochi/base")" ] &&
    [ "$stale_bytes" = "$(cksum < "ws/$stale_ws/$stale_file")" ] &&
    "$stale_cli" proposal file "$proposal" "$stale_file" | cmp - "ws/$stale_ws/$stale_file"
}
