# Incremental Git import into an existing store

`tools/mogi_incremental.py` appends a pinned first-parent Git range through
ordinary `mochi workspace new` and `mochi land` commands. The Git author name
becomes the agent, and each intent contains the full Git hash. Executable and
symlink modes use the existing atomic content/mode landing batch. Both change
IDs, when present, are recorded. Git is read only; there is no push, refresh,
rebase, direct objects/log write, or production service operation.

Run with a full local store offline and its mirror disabled. The tool starts
only its own authenticated loopback daemon, using the supplied native `mochid`.
That daemon holds `.mochi/lock` for the entire import. A running daemon or local
writer causes refusal. The recorded base and exact log SHA256 are mandatory:
the tool checks the initial log before startup, then checks the same log and
object bytes after its private daemon has acquired the lifetime lock. A writer
winning the startup gap cannot be adopted. A recovery marker is refused before
boot. The random private token is temporary and is never written to the record.
No new client protocol, core definition, theorem statement or spec is needed.

The complete source range is checked before any landing: `--from` must be on
`--to`'s first-parent chain, every author must match `--author` when given, and
all archive paths must be representable. Submodules, reserved workspace paths,
non-UTF-8 names or symlink targets, and paths descending through a file or
symlink are refused. Git archive attributes have their normal semantics,
including `export-ignore` and `export-subst`.

The initial numbered checkout must match `git archive FROM`. After every
ordinary landing, a fresh numbered checkout is compared with that commit's
archive, checking every path's bytes and mode. The JSON record contains the
initial/final log hashes, full Git hashes and author metadata, replies, change
IDs, and per-path size, SHA256 and mode. The tool refuses to overwrite a record.
Mapped mode is the default; `--no-mapped` selects the tested loaded alternative.

For the lead's mode-correct Cove cut-over, with the store offline and a checkout
containing this tool (adjust only the store directory if the cut-over used a
different path):

```sh
fleet-run python3 /srv/mochid-src/tools/mogi_incremental.py \
  --mochi /srv/mochid/bin/mochi \
  --mochid /srv/mochid/bin/mochid \
  --store /srv/projects/cove \
  --git /srv/mirrors/cove \
  --from 5c739eb9f19660c9a2d3d7446bf748ebd89e1b96 \
  --to cf003311186ec40dd650a6c09d61073d4491cff6 \
  --base 125 \
  --expect-log-sha256 68320dd39fdc0a09979353a464b9746360391815749c6d4facf2b4826be5aae4 \
  --author 'Kiran Gopinathan' \
  --record /srv/cove-incremental-import.json
```

This pins the requested 19 commits independently of subsequent Git branch
movement. Success prints `imported 19 commits; mismatches 0`. The daemon log is
saved beside the JSON record with a `.daemon.log` suffix.

Each commit is durable independently; the whole range is not one transaction.
An interruption or verification refusal may leave an imported prefix. Inspect
the progress record and actual main, independently verify the last imported
tree, then explicitly choose its Git commit, Mochi change and exact log hash
as a new import point with a new record. An unacknowledged command may also
have committed. Never blindly rerun, reset, or adopt the current log hash.
Acknowledged replies and log hashes are recorded before subsequent checks.

Run the private integration tests with:

```sh
python3 tools/mogi_incremental_test.py spec/.lake/build/bin/mochi
```

The sibling native `mochid` is used. The mandatory fuzzer gate includes these
tests, covering both readers, byte/mode fidelity, first-parent merges, refusals,
and a rival local write between requests that cannot acquire the daemon lock.
