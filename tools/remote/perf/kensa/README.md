# Private mapped writer replay

Run on a private machine with a matching version of the CLI and each daemon. Use only a scratch copy of the incident store. Never run a daemon in the source directory. No command targets a shared project. Keep inputs and raw logs private. The harness sends only loopback requests.

The source directory must contain a .mochi store with the complete framed history through 438. The overlay must contain the four captured board files and workspace reads and modes at 429. Use a fresh, owner-only directory for each output. Do not reuse the resulting private workspaces on any real project.

```sh
umask 077
python3 -B prepare.py "$CLIENT" "$STORE_COPY" "$BOARD_OVERLAY" "$WORK/fixtures"
for name in prior fixed loaded
do
    case "$name" in
        prior) server=$BEFORE; set -- ;;
        fixed) server=$AFTER; set -- ;;
        loaded) server=$BEFORE; set -- --loaded ;;
    esac
    python3 -B replay.py "$WORK/fixtures" "$CLIENT" "$server" "$WORK/$name" \
        436-435 436-359 438-359 436-land 438-land 436-new \
        --cap 50 --mb 7500 --maxrss 11000 "$@"
    python3 -B replay.py "$WORK/fixtures" "$CLIENT" "$server" "$WORK/$name-refresh" \
        436-435 436-359 438-359 --cap 14 --mb 7500 --maxrss 11000 "$@"
    python3 -B replay.py "$WORK/fixtures" "$CLIENT" "$server" "$WORK/$name-board" \
        436-land 438-land --repeat --cap 50 --mb 7500 --maxrss 11000 "$@"
    python3 -B replay.py "$WORK/fixtures" "$CLIENT" "$server" "$WORK/$name-race" \
        436-435 436-359 438-359 --race --cap 14 --mb 7500 --maxrss 11000 "$@"
done
python3 -B compare.py "$WORK/loaded" "$WORK/fixed"
python3 -B compare.py "$WORK/loaded-refresh" "$WORK/fixed-refresh"
python3 -B compare.py "$WORK/loaded-board" "$WORK/fixed-board"
```

Use --sample on macOS for separate profiling runs. Add --repeat to an isolated board run to resend the original workspace. Add --keep to inspect the resulting client and store manually. A conflict can be a valid answer. Inspect original edits, resolutions, mode bits, history cardinality and any remaining obligations, including whenever a comparison fails. Race outcomes require checking the actual ordering. A stale plan may be refused if the other client published first. Log and investigate any test guard, missing sample, divergent response or unsynchronized overlap.

The monitor includes the server and its direct children, so shared pages can be counted more than once. Values are in MiB. Sampling is periodic. It cannot establish hard memory bounds. The harness stores result.json, memory.json and private stdout, stderr and server logs per case. Supply only redacted aggregates to reports.
