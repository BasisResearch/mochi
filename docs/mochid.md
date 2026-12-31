# mochid and remote commands (C18)

`mochid` holds the canonical Mochi store and serves it at
`https://mochi.kirancodes.me`. Clients clone, pull and land over HTTPS. Every
landing goes through the proved landing engine (`Agent.runA`, the same core
the local `mochi land` runs) and the crash-safe store protocol (`Crash.wal`).
After each landing the box mirrors `main` to GitHub with `mogi export`.

## Commands

| Command | What it does |
| --- | --- |
| `mochi clone URL [DIR]` | Makes a store in `DIR` (default `.`) that holds the remote's, byte for byte, and records `URL` in `DIR/.mochi/remote`. |
| `mochi pull [URL]` | Appends the remote's changes after the local store's as one batch. It is refused, and nothing changes, if the local store has changes the remote does not. |
| `mochi workspace new NAME --base N\|head --remote URL` | Checks out a workspace from the remote store. No local store is needed. |
| `mochi land [...] WS --remote URL` | Lands the workspace on the remote store. Output, exit codes and JSON are exactly the local command's (`docs/agent-workflow.md`). |
| `mochi conflicts --remote URL`, `mochi resolve ID... --workspace WS --remote URL` | The same, for the other agent commands (`obligations`, `claim`, `release`, `workspace rm` too). |

Landing needs the token, given as `MOCHI_TOKEN` or in `~/.config/mochi/token`.
It lives in `/etc/caddy/mochi-token` on the box. Clone, pull and the forge are
public.

A typical agent loop:

```
mochi workspace new alice --base head --remote https://mochi.kirancodes.me
# edit ws/alice ...
mochi land --intent "fix the parser" alice --remote https://mochi.kirancodes.me --json
```

## Projects

The server hosts several stores, one per project. A project's URL is
`https://mochi.kirancodes.me/NAME`. `mochi` is the default: `https://mochi.kirancodes.me`
and `https://mochi.kirancodes.me/mochi` are the same project, so existing clients and
URLs work unchanged. Every client command takes the project's URL as its remote:

```
mochi workspace new alice --base head --remote https://mochi.kirancodes.me/cove
mochi land --agent alice --intent "..." alice --remote https://mochi.kirancodes.me/cove
mochi clone https://mochi.kirancodes.me/cove cove
```

The registry `tools/site/mochid/projects` (installed as `/etc/mochid/projects`) lists
the projects. Each line is `NAME PORT GITHUB-REPO BRANCH [private|public]`, the fifth
field optional and **defaulting to public**, so every registry written before it existed
parses unchanged (`lineOfP_of_lineOf`), and a malformed row is refused with the message it
always had (`lineOfP_of_lineOf_error`). A typo in the fifth field is refused rather than
read as public: a typo that silently meant public is how a private store gets published. `mochid projects
check|list|caddy|route FILE` reads it (`Remote/Projects.lean`). Each project gets:

| What | Where |
|---|---|
| Store | `/srv/projects/NAME` (mochi: `/srv/mochi`, linked there), seeded by `install.sh` from `/srv/mochi-seeds/NAME/.mochi`, else empty |
| Daemon | `mochid-project@NAME.service` (`mochid-project NAME`: `mochid serve` on its port, in its store); mochi keeps `mochid.service` on 7878 |
| Routes | `/NAME/api/*` to its daemon with `/NAME` stripped, `/NAME/dl/*` to the client downloads (`/etc/caddy/mochi-projects.caddy`, `mochid projects caddy`, imported by the Caddyfile); `/api/*` stays mochi's |
| Token | `/etc/mochid/tokens/NAME` (the daemon checks it; `install.sh` starts it as a copy of mochi's token). The client sends `MOCHI_TOKEN`, else `~/.config/mochi/tokens/NAME`, else `~/.config/mochi/token` |
| Forge | `/NAME/` (`mochi-mirror@NAME.path` runs `mochi-after-land NAME`: that project's pages and the project list, from the others' `summary.json`) |
| GitHub mirror | hourly `mochi-github-sync@NAME.timer`: `mogi export` of a snapshot into `/srv/mirrors/NAME`, pushed to `GITHUB-REPO` `BRANCH` as a fast-forward with the deploy key `/var/lib/mochi/.ssh/mirror-NAME.pub` (mochi: `id_ed25519.pub`), which needs write access to that repository. Two guards stand before the commit, because a fast-forward can still delete content: a store with **no changes** mirrors nothing (its export is git's empty tree), and an export that **drops more than a fifth of the branch's paths** — or drops any path while having none of its own and the branch has 50 or more — is refused and logged, and the unit fails. `/etc/mochid/allow-shrink/NAME` overrides the second for a deletion that is meant. Tests: `tools/remote/mirror_guard_test.sh`, `tools/remote/keepmodes_test.sh` |

### Private projects (board H12)

Kiran, 2026-12-19: "add support for private". A private project **answers nothing without
its token** -- a read as much as a landing -- and **is not published at all**.

The daemon half is one function beside `checkHead`, which asked for the token only for a
landing: `Remote.checkHeadP L tok priv h` asks for it for every class when `priv`.
`checkHead` itself is unchanged, so `checkHead_cap` and `checkHead_auth` hold verbatim and
every proof through them is undisturbed; `checkHeadP_public` proves the two are the same
function on a public project, which is what makes it safe on the request path, and
`checkHeadP_auth` is the one that makes a store private: a private project admits no class
without the token.

The client sends the token on reads as well as landings (`spawnGet`, `Mochi/Shell/RemoteGet.lean`).
`tools/remote/private_test.sh` runs the real client against a private daemon.

The registry half is a wrapper, not an edit: `ProjectP` holds a `Project` plus the flag,
`dropPriv` forgets it, and `parseP` reads the fifth field. `Project`, `Valid`, `parse`,
`route` and `caddy` are untouched, and so are `parse_valid`, `route_default`,
`route_project`, `route_sound` and `route_injective`. `parseP_valid` is what carries them
over: dropping the flags from a registry `parseP` accepts gives a `Valid` list, so all four
routing theorems apply to it unchanged. `ProjectP` holds a `Project` rather than restating
its fields, so the validation lives in `lineOf` only and the two cannot drift.

**Routing deliberately does not change.** A private project still routes to its port;
`checkHeadP` is what refuses it. Privacy is kept out of `route` because `route` is where
those four theorems live, and a flag that altered it would put all of them in scope.

What is not published, for a project whose fifth field is `private`: `caddyP` leaves it out
of the generated Caddy routes entirely, so it has no route under the public host;
`publicNames` is what a public artefact may name, and the forge's project list, the site
build and the health page take their names from it.

A private project is reached over the tailnet, at `http://BOX:7980/NAME`:
`mochi-private.service` on the box runs a second Caddy, bound to the tailnet address
only, that strips `/NAME` and proxies to the project's port (`/etc/caddy/mochi-private.caddy`,
written by hand from `tools/site/mochid/mochi-private.caddy.example`; `install.sh` does not
touch it). It compresses replies as the public door does: a checkout sends every file. The name is in the URL so that the
client finds `~/.config/mochi/tokens/NAME`.

An operator can hold one project's GitHub mirror by creating
`/etc/mochid/mirror-hold/NAME`. Deploys preserve that marker and disable the
project's GitHub timer instead of enabling it. `mochi-github-sync NAME` logs the
hold and exits successfully before exporting; it checks again after export and
before push, without advancing the mirrored-state stamp. Other projects, the
project daemon and its forge keep running. Remove the marker and enable
`mochi-github-sync@NAME.timer` to resume. `MOCHI_MIRROR_HOLD_DIR` changes the
directory for both installer and sync. Tests: `tools/site/mochid/mirror_hold_test.py`
and `tools/remote/mirror_guard_test.sh`.

Each project has its own daemon, so each has its own store lock, crash recovery,
limits and memory cap, and the daemon proofs (one daemon, one store) hold for each.
What is proved about routing (`Remote/Projects.lean`, standard axioms):
- `route_default`: `api/...` goes to mochi's port unchanged.
- `route_project`: `NAME/api/...` goes to `NAME`'s port as `api/...`.
- `route_sound`: nothing else is routed, and every routed path is one of those two.
- `route_injective`: distinct projects have distinct ports.
- `parse_valid`: `parse` accepts only registries with valid, unreserved, unique names,
  unique ports, and `mochi` listed.

Caddy does the routing. `tools/remote/projects_test.sh` runs the generated rules in
a scratch Caddy in front of echo backends and checks that Caddy agrees with `route`
on 400 paths. Caddy collapses repeated slashes when it strips a prefix; no client
sends them. The same script runs two daemons, with different tokens, behind the
router, and checks that workspaces, landings, tokens, clones, pulls and forges stay
per project.

Add a project: add its line to `tools/site/mochid/projects`, put its store in
`/srv/mochi-seeds/NAME/.mochi` on the box (for an import), land, and deploy. Then add
`/var/lib/mochi/.ssh/mirror-NAME.pub` as a write deploy key on its GitHub repository.

## Local commands on the daemon's store

`mochid serve` holds the store lock for its whole life. A local `mochi` command
on that store (`/srv/mochi` on the box) never waits for the lock:

- A command that only prints (`log`, `show`, `search`, `forge ...`, `conflicts`,
  `obligations`) reads the store without the lock and runs as usual. It reads the
  log, the objects, the marker `dirty` and the log again, and uses what it read only
  if the marker was absent and the log did not change (`Crash/LockFree.lean`). A
  read that is refused is retried for about 10 s.
  - `lockFree_clean`: an accepted read is a clean store, what the locked boot reports
    for files holding those bytes, so the command prints what it prints under the lock.
  - `tools/lockfree_check.py`: interleaving the four reads with every step of a
    writer (torn appends, failed appends and `fsync`s, repairs, kills and recovery),
    every accepted read is a state the store was in with the marker absent, and every
    record's object is there. The variants without the marker, without the second
    log read, or with the objects read first each accept a read that is not.
  - `tools/remote/lockfree_test.sh`: 579 local `mochi log` reads during 200 landings
    through the daemon. Each was a prefix of the final log and none blocked.
- A command that writes (`snapshot`, `merge`, a local `workspace new`/`land`, `pull`)
  waits up to `MOCHI_LOCK_WAIT` seconds (default 5) for the lock, then fails with
  "the store is locked by another process ...; run it through the daemon with
  --remote URL". No checkpoint is written without the lock.

## Interrupted system calls

A signal can interrupt a system call before it does anything (`EINTR`). This happened on a
launchd job: `open` of `.mochi/lock` failed. Every system call the store shell makes on
`.mochi` is made again when interrupted:
- the lock (`lockFile`, in C, because Lean's `Handle.tryLock` crashes on `EINTR`);
- reads, renames, removals and existence checks (`retryIntr`);
- writes and appends (`writePath`, which continues a partial write, so the log never
  gets a byte twice);
- `fsync` and `truncate`.

`tools/remote/eintr_test.sh` (needs `cc`) checks this in three ways:
- It preloads a shim that fails a quarter of the `.mochi` system calls with `EINTR` and
  makes some writes partial. Local commands then print the same output and leave the
  same store as without the shim.
- `mochi pull` from a daemon keeps a clone byte-identical to the server's store under
  the same shim.
- `mochid serve` and `mochi` waiting for a lock held by another process get it while a
  real `SIGALRM` (no `SA_RESTART`) arrives every 200 µs.

## Protocol versions

Requests and replies start with a version byte (`Wire.version`). A `.fail` reply is
encoded the same way in every version. So `mochid` answers a request of another version
with a refusal in that request's version: `respFor (replyVersion b)`, and a reply to
a request of this version is unchanged (`respFor_encodeReq`). A client of any
version decodes the refusal (`decodeRespAt_respFor`) and prints "this mochi
client speaks protocol version 1 and the remote 2: upgrade your mochi client".
A client that gets a reply in another version from a server older than this rule
says which side is older (`versionError`, never for its own version:
`versionError_encodeResp`). `tools/remote_test.sh` checks both directions.
Bump `version` whenever `Req`, `Resp` or a codec under them changes.
`deploy-from-mochi.sh` prints a notice when the deployed version differs from the
previous one. Clients no longer need rebuilding by hand: see the next section.

## Client upgrades

At startup, `~/.local/bin/mochi` and `~/mochi-host/bin/mochi` check
`https://mochi.kirancodes.me/dl/current` before opening a workspace or
dispatching a mirror read. The release origin is fixed even inside another
clone. No timer, agent setting or workspace refresh is needed.

The update takes a per-user lock under `~/.cache/mochi/updates` before
fetching a payload. Waiters reread the installed build. Both slots can
reuse the last verified executable. The client checks the compressed
pack's SHA-256, reconstructs the candidate, checks its SHA-256 and probes
its protocol and build before renaming it into place. Running commands
keep their original image.

One M1 index gives four fields separated by spaces. They name the target
digest, full pack digest, previous executable digest and incremental pack
digest. A dash marks each missing prior field. The previous digest must
match the installed bytes to select the incremental pack. Both pack types
use the same decoder. Each gzip stream contains pages of up to 16 KiB,
each prefixed by a four-byte little-endian basis offset. Add the bytes
modulo 256 to the corresponding basis bytes. Offset 0xffffffff denotes
zeroes. Only the final page can be short.

The launcher gives the worker 60 seconds including lock contention and
probes. It reports a failed check on stderr. A verified compatible installed
client may continue after an update failure. An unknown server protocol,
older installed protocol or expired deadline stops dispatch.
See [the model and timing assumptions](../tools/models/update/README.md).
Version probes, the upgrade operation itself and custom paths (including
Lake builds) are outside normal dispatch. There is no environment opt-out.
NixOS selects the store-linked client. Linux elsewhere uses the portable
loader. macOS uses the matching Darwin artifact.

A deploy publishes the clients of the protocol it deploys, beside the forge:

| Path under `https://mochi.kirancodes.me/dl/` | What |
|---|---|
| `current` | Protocol and build separated by a space, published by rename after both legacy pointers |
| `version` | The deployed protocol version |
| `vN/mochi-linux-x86_64-nix` | NixOS build with the original loader |
| `vN/mochi-linux-x86_64`, `vN/mochi-darwin-arm64` | Client binaries of protocol `N` |
| `vN/mochi-PLATFORM.m1` | Content hashes for the platform |
| `vN/packs/mochi-PLATFORM/HASH.gz` | Immutable compressed M1 pack |
| `vN/*.sha256` | Their SHA-256 (`sha256sum` format) |
| `vN/src.tar.gz` (+ `.sha256`) | The source they were built from |
| `vN/head` | The build: the change the clients were built from (`mochi version --build`) |

`deploy-from-mochi.sh` (on the box) publishes the linux client and the source with
`publish-clients.sh`. Run from the MBP, `MOCHI_HOST=<ssh host> tools/site/mochid/deploy.sh` runs that
deploy, builds the macOS client from the published source (starting from
`MOCHI_LAKE_SEED`, default `~/Documents/code/mochi-client/spec/.lake`), adds it with
`publish-clients.sh --add darwin-arm64 N` and upgrades the MBP's `mochi`.

`mochi upgrade [--remote URL] [--from-source] [--output FILE] [--force]` installs
the client matching the remote's protocol over itself (links followed; `--output`
writes elsewhere). It downloads `vN/mochi-PLATFORM`, and replaces itself only if
the bytes hash to the published hash and the new binary's `mochi version` says
protocol `N` (`Remote.accept`, `accept_sound`). The replacement is one rename. With no
binary for its platform it downloads the source, checks its hash and builds it
with `lake` (about a minute; `MOCHI_LAKE_SEED` makes it seconds). The URL defaults to the
store's `.mochi/remote`, then `MOCHI_REMOTE`, then the canonical server.

Client-side changes reach clients without a protocol change. `deploy-from-mochi.sh`
stamps the change it checked out into `Mochi/BuildInfo.lean` (`Mochi.buildChange`)
before it builds. `publish-clients.sh` publishes what the binary says
(`mochi version --build`) as `vN/head`. `mochi upgrade` fetches a client when:
- the remote's protocol is not its own, or
- `vN/head` names a newer build than its own (`Remote.needsFetch`; `needsFetch_build`,
  `needsFetch_sound`, and a brute-force `#guard`).

It installs the client only if that client says the published build
(`acceptBuild_sound`). A build from a workspace says 0, so `mochi upgrade` replaces it
with the published one. When the protocol and build are already current, it says
"up to date" and changes nothing. `mochi version` itself prints only the protocol, as
before, so clients from before builds were published still accept the new binaries.
Such a client sees the same protocol and calls itself up to date: run
`mochi upgrade --force` on it once.

A refused command says what to run:

```
error: this mochi client speaks protocol version 3 and the remote 4: upgrade your mochi client with: mochi upgrade --remote URL ...
to upgrade this client, run: mochi upgrade --remote https://mochi.kirancodes.me
```

For custom installations only, `MOCHI_AUTO_UPGRADE=1` retries the refused command
again with the new client: the same arguments, in the same directory, with
`MOCHI_UPGRADED=1` so it never upgrades twice. The refused request changed nothing
on the remote, and a refused `clone` removes what it made. Agents get this from
`tools/agent/settings.json` (`"env": {"MOCHI_AUTO_UPGRADE": "1"}`), and launchers
that do not use those settings should export it. When a refusal means upgrade is
decided by `Remote.upgradeNeeded`. It is true for every refusal from a newer
remote, whatever its version byte (`upgradeNeeded_refusal`, `upgradeNeeded_newer`,
and a brute-force `#guard` over all 256×256 version pairs). It is false for every
reply the client can use (`upgradeNeeded_encodeResp`). Clients from before
`mochi upgrade` see the remote's refusal text, which says where to download the
binary.

`tools/remote/upgrade_test.sh` (run by `tools/remote_test.sh`) checks this
end to end against a stand-in newer remote:

- the exact command is printed;
- the automatic upgrade and rerun works for `search`, `clone` and `land`, from both
  kinds of refusal;
- a wrong hash, a wrong protocol or a wrong build is refused;
- a newer build of the same protocol is fetched, and the same build is not;
- an up-to-date client is left alone;
- the client builds from the published source when no binary is published.

## HTTP API

Caddy terminates TLS and proxies `/api/*` to `mochid` on `127.0.0.1:7878`.
Static pages (`/` → `forge.html`, `fleet.html`, `experiment.html`) are served
as before.

| Route | Body | Answer |
| --- | --- | --- |
| `POST /api/v1` (token) | encoded `Req` (`Remote/Wire.lean`) | encoded `Resp` |
| `POST /api/v1/read` | encoded `Req`: `pull` or `forge` only | encoded `Resp` |
| `GET /api/forge/changes\|files\|conflicts\|bundle` | | the forge answer as JSON (`docs/forge-api.md`) |
| `GET /api/forge/blame/PATH` | | per-hunk provenance of `PATH` on `main` |
| `GET /api/cli/log-all/N`, `/api/cli/log-json`, `/api/cli/log/N` | | CLI logs, including merge changes (text or JSON); both `serve` and socket activation |
| `GET /api/cli/raw/PATH`, `/api/cli/change/N` | | binary file bytes or CLI change text; both server modes |
| `GET /api/forge/file-at/C/F[?from=A&to=B]` | | file inode `F` in change `C`'s own snapshot: its lines `A` up to `B` with ids and texts, and its line count (`Remote/FileAtR.lean`; the viewer's expand context) |
| `GET /api/forge/histories-path` | | every live path's full history, following the path across delete and re-create (`Remote/HistoriesP.lean`) |

## What is proved (`spec/Mochi/Remote/`, no `sorry`, standard axioms)

- **Remote landing = local landing.**
  - `remote_eq_local`: for every agent command, input and store, `mochid`'s plan for the client's encoded request has the batch the local `mochi` process appends (`batchOf (runA cmd inp o l)`, with the server's clock). The server performs exactly the local messages that are event-log lines, in order. After the reply's round trip, the client receives exactly the other local messages, in order.
  - `client_performs`: the client then performs exactly those messages, provided they stay inside the workspace (`clientOk`).
  - `remote_effect`: in a model with separate server files, client files and output (`World`), the two halves together have the local messages' effect.
  - Because the batch is identical, every theorem about the store files carries over to remote landings: `land_store`, `reportData_spec`, `agent_twin`, `twin_outputs`, the forge's `serve_twin`.
- **Wire format.** `decodeReq_encodeReq` and `decodeResp_encodeResp`: decoding gives back exactly what was encoded. `encodeReq_inj` and `encodeResp_inj`: the encodings are injective. The encodings are built from `Impl/Codec.lean`'s proved codecs, with a version byte.
- **Acknowledged remote landings survive a server crash.**
  - `pNext` is the whole control of one `mochid` process, written as a pure machine over `Crash.walNext`. The shell only interprets it.
  - `proc_run`: every run of the machine is a `Crash.Run` from boot with the same observations. So the server's processes, run one at a time under the store lock with kills and power losses between them, form a `CliTrace`, and `cli_t10` and `cli_t10_stable` apply.
  - `deliver_acked`: the machine delivers a plan with batch `b`, which sends the reply, only immediately after the observations `begin b` and `ack`.
  - `acked_survives` (from `t10`) and `reply_survives`: once the reply to a landing has been sent, every later recovery holds that landing's objects and records whole.
- **Landing twice is landing once** (`Remote/Idem.lean`). The idempotency key is the request itself: agent, intent, base and exact workspace. The landing's own batch records it durably, because the key is the change the landing makes.
  - `Agent.priorLanding` finds the first change on `main` with that key. `land` and `resolve` check for it before anything else and, on a match, reply through `Agent.retryActs`: no batch, the original change id, the base moved to it.
  - `Agent.landChecked` makes a landing only if a retry would find it; otherwise it refuses with no batch.
  - `land_twice`, `resolve_twice`: if a landing appends batch `b`, the same request (at any later time) on the store with `b` appended appends nothing and replies as the retry of the change it made. `remote_land_twice` states the same for `mochid`'s plan.
  - With `reply_survives`, this covers a crash between the durable append and the reply. Every recovery that holds `b` (all later ones, once `b` is acknowledged) answers the retry with the original change. A recovery without `b` means the landing was never acknowledged, and the retry lands normally.
- **Clone and pull.**
  - `pullReply_spec` and `pull_eq`: after a pull reply, the client's files are the server's. This assumes no hash collision between the client's objects and the server's prefix of the same length.
  - `pullApply_batch`: the batch the client appends is exactly the reply's bytes, and the resulting store loads.
  - The append goes through the store protocol, so `cli_t10` covers a crash during a clone or pull.

## Evidence

- `tools/remote_test.sh` (macOS and the box) runs the C13 workflow twice. One run is local: store and workspaces in one directory. The other is remote: `--remote` against `mochid` serving a twin store. The 18 commands cover new/rm, stale, conflicted, resolve, refusals and obligations. Both runs must give identical output and exit codes, identical workspaces, byte-identical `objects` and `log`, and the same event log apart from timestamps. The script also checks that clone and pull are byte-identical to the server, that a diverged pull is refused without changes, that the forge answers over HTTP, and that malformed requests and an unreachable remote are refused.
- `tools/remote/crash_test.sh` makes 150 edits and retries each landing until its reply arrives, while `mochid` processes are SIGKILLed at random points. Every acknowledged landing is on the server afterwards, the store loads, and the log holds exactly one change per edit. Some retries are answered with the original change, after a kill between the durable append and the reply.
- `tools/remote/retry_test.sh` re-sends a landing with the workspace's marker restored. It covers a retry straight away, a stale landing, a conflicted one retried after another landing, a `resolve` retried after main moved, and a retry through `mochid`. In every case the store files are byte-identical, the output and exit code are identical, and the base moves to the original change. A later landing of the same content from a new base is a new change. A kill keeps the page cache, so this tests ordering; power loss is covered by the proof.
- **Live.** The canonical store `/srv/mochi` was seeded from the import of GitHub's `main`. Change 6, a sync of git `main` 9a1a50f, was landed through `https://mochi.kirancodes.me` in 25 s. A public clone's head checkout equals `git archive main` exactly.

## Deployment (`tools/site/mochid/`, `install.sh`)

- `mochid.socket` (`Accept=yes`, inetd style) starts one `mochid@.service` process per connection. The process runs as user `mochi` in `/srv/mochi`, with `ProtectSystem=strict` and write access to the store only. The store lock serialises processes (`lockStore`), which is the protocol's one-process model.
- `mochi-mirror@NAME.path` (was `mochi-mirror.path`) watches a project's `.mochi/log` and runs `mochi-after-land NAME` after each landing, which rebuilds that project's forge pages from a snapshot of its store. The GitHub mirror is `mochi-github-sync@NAME.timer`, hourly (see "Projects"). It exports from a snapshot too: before, `mogi export` waited for the store lock, and since the `mochid` daemon holds that lock for its whole life, the mirror hung. The old `mochi-forge.timer`, which re-imported GitHub's `main`, is disabled.
- `deploy-from-mochi.sh` clones the canonical store read-only and checks out a
  **numbered** revision. With a sole main head it selects that revision, refusing
  a known red statement verdict. With several heads it selects the newest landed
  numbered revision with a completed schema-2 green box verdict. A green verdict
  over several heads cannot certify its largest parent's snapshot. Without an
  eligible revision deployment refuses and names the heads; publish a checked
  merge or wait for a numbered green verdict. Checkout never publishes a merge,
  and the client build stamp is the selected revision rather than a synthetic or
  partial-main ID. The script logs its selection, preserves Lake's failure exit
  status and checks the built client's stamp before changing installed binaries.
  The installed client reads the clone's log with `--mapped`, then checks out
  the numbered revision with `--no-mapped`: cold mapped checkouts in older
  installed clients can stall on a fresh clone (K8g).
  The default verdict file is `/var/www/mochi/statements/mochi.json`, overridable
  with `MOCHI_DEPLOY_STATEMENTS_FILE`. To pin an exact revision, run
  `MOCHI_DEPLOY_REVISION=N sh /root/deploy-from-mochi.sh`; the same sole-head or
  green-numbered eligibility check still applies. An ineligible pin refuses
  before checkout rather than silently selecting another revision.
  Install both `deploy-from-mochi.sh` and its
  matching `head-view.py` in the same directory (including `/root`); an absent or
  old helper refuses before cloning. No deployment grants a merge receipt.
- `deploy.sh` (run on the MBP) runs `deploy-from-mochi.sh` on the box, then builds and
  publishes the macOS client and upgrades the MBP's `mochi`.
- `sync-from-git.sh [REV]` lands a git revision's tree through `mochid`. It is a stopgap until agents land in Mochi directly.

## Pinned statements of `spec/` (Kiran's rule, C27)

No existing theorem statement of `spec/Mochi`, and no definition of `spec/Mochi/Spec`, changes,
weakens or is deleted unless `spec/pinned` approves it (`approve NAME`, with the lead's agreement,
in the landing that makes the change). A remote `mochi land` takes its gate's policy and facts from
the client, so the server checks for itself, after each landing:
`mochi-statements@mochi.path` runs `mochi-statement-check` as `mochi`. It reads
main's frontier and checks out **each numbered head** with `--base N` through
the daemon, then removes the workspace's base marker to make it read only.
It never requests `--base head --view`, copies a live store or builds a merged
view. Each numbered snapshot builds every `Mochi` module in
`/var/lib/mochi/statements/build` (kept between runs; the toolchain is a copy in
`/opt/mochi-lean`). The checker extracts `.olean` statement nodes with
`leanfacts tree-nodes` and compares against the **last green whole-main** nodes
with `leanfacts tree-check`, using that numbered snapshot's `spec/pinned`.
Separate head greens do not attest a joined tree: with several heads the
saved whole-main baseline stays unchanged. Only a successful check of a still
sole numbered head advances it. The auto-merge worker performs the separate
joined-tree gate. A fork without a verified baseline fails closed.
Sources are copied by checksum, including same-size edits made in the same second.
The verdicts are at
`https://mochi.kirancodes.me/statements/mochi.json` (the last 300): `statements_changed` and
`spec_defs_changed` must be empty; `meaning_changed` lists theorems whose statement is the same but
mention a definition whose body changed (a refinement proved equal shows there); `theorems_added`.
Each completed record's `at` and `checked_at` name the exact numbered source,
`heads` is `[N]`, `context` hashes its dependency closure, and `from` names the
saved baseline. `numbered_only: true` means the check did not attest a still
sole main head; such rows cannot become a recovered whole-main baseline.
Main moving during a numbered check does not invalidate that immutable result
or cause an unbounded retry. The next path activation checks the new frontier.
While a check runs, a non-green `checking` row prevents an older green from
certifying that head. An unreadable head records `at: null`, never an invented ID.

The whole invocation has a 30-minute wall-clock deadline, including checkouts,
builds, comparisons and recovery. `MOCHI_STATEMENTS_TIMEOUT_SEC` can shorten it
for tests or operations (positive, at most 1800). On expiry the checker kills
only its own current command group and writes a completed failed row with
`exit: 124` and `timeout: true`, without making another network call. The unit's
`TimeoutStartSec=31min` is an outer cleanup guard. An already-running checker
holds a nonblocking writer lock; another invocation exits without writing.

Only exit 0 **and** `ok: true` at a stable head advance the baseline. Red checks,
build failures, incompatible toolchains and malformed comparator output cannot
rebaseline it. An atomic `green.json` in the statements directory names and hashes
one immutable nodes/declarations pair. Thus a repeat of a red head stays red;
a later head must restore the last green statements or supply pinned approvals.

On upgrade, the checker ignores old `last.nodes`/`last.at`: old versions advanced
them even on a red check. It follows connected green verdicts in the existing
history, rejecting descendants of red or automatic toolchain rebaselines, and
rebuilds the last green reference. The incident recovery anchor is1781, independently
established clean by the direct1781-to1787 audit. This handles the actual truncated
300-record box history without trusting its false post1783 greens. An operator
can select a separately established anchor with `MOCHI_STATEMENTS_LEGACY_GREEN_AT`. Recovery additionally verifies that the
historical main had a single head at that numbered reference. Missing or ambiguous legacy provenance (including truncated history without
the explicit recovery anchor) fails closed with an error for review, rather
than blessing current main. Legacy files and verdicts remain available.

`python3 tools/site/mochid/statement_baseline_test.py` retains P5’s five baseline
cases; `statement_check_test.py` covers actual-head provenance and legacy recovery.
The mandatory fuzz gate runs both, plus `statement_check_integration.py` with
the built CLI, daemon, Lean and LeanFacts on a tiny private repository: separate
verdicts for two concurrent heads, a checked join, repeated statement violation,
restoration and approval. Unit cases also bound a hanging checkout and verify
its child is killed and its saved baseline unchanged.

On the box a cold build takes about 4 minutes, a check after a landing about 30 s, in a 24 GB
cgroup. Before landing, `tools/spec_statements.sh MAIN_SPEC YOUR_SPEC` runs the same check.

`mochi-auto-merge.timer` runs a separate oneshot one minute after its previous
attempt finishes. With several current heads, it selects a previously green
numbered common ancestor from the box's schema-2 history. It checks out and
builds each numbered head and compares its real LeanFacts nodes with that
baseline. Completed independent verdicts are recorded separately in
`/var/www/mochi/statements/mochi-heads.json`; a whole-main merged-view verdict
cannot certify an individual parent. A latest red/unfinished numbered verdict,
missing trusted common ancestor, conflict or failed build prevents publication.
The auto worker never changes the main checker's durable last-green baseline.
Legacy successes never qualify. If no numbered green is available, the worker
can establish one by checking the common ancestor against the existing
checker's saved green nodes, first verifying both node/declaration hashes in
`/var/lib/mochi/statements/green.json`. That comparison must preserve every
statement and meaning of the saved green, including declarations that would
be missing from an older ancestor. Missing/corrupt green data or a failed
comparison refuses; there is no self-comparison or automatic rebaseline.
The worker retains a hashed copy of a green numbered anchor it actually
observed or checked, so trimming the public history does not erase that
reference. A later live red verdict still takes precedence.

Only after every parent is green does the worker run `tools/checked_refresh.py`.
The driver independently checks the actual joined tree against the baseline
and **every** parent, requires empty statement/Spec/approved/meaning deltas,
and runs `sh tools/fuzz/regress/run_all.sh` in that joined checkout. It rereads
the box verdict files before publishing. `--expected-heads` restricts the
operation to the observed frontier; the server validates that same frontier
again with the genuine version-2 receipt at commit. A landing during the
checks or tests refuses the join; the next timer tick starts a fresh attempt.
There is no skip-gate or force option. A regression failure writes no merge.

Install with `SRC=/srv/mochid-src sh tools/site/mochid/install-auto-merge.sh`
from that source checkout after `install-statements.sh` has succeeded. Future
statement-check installs also update the worker and helpers. The service runs
as `mochi` in `fleet.slice`, nice 10, with a 24 GB cap and a 30-minute service
deadline. Failure kills only this worker group and never restarts mochid.
It uses the existing project token through the environment, never logs it,
and removes its temporary checkouts. Reports and the last joined receipt stay
in `/var/lib/mochi/checked-merge`; inspect `journalctl -u mochi-auto-merge`
and `systemctl status mochi-auto-merge.timer`. Concurrent attempts are locked
out, and each failed publisher is attempted only once per tick.

## Validated snapshots (opt in)

`workspace new --base head` is the newest landed state, whether or not it passes anything.
`--base green` takes the revision number in the box's `green.json`, which covers the statement
check only. `tools/validated_snapshot.py` answers a third question: which is the newest landed
change on which **my** required checks passed? It is a separate command, and nothing else calls it.

```sh
python3 tools/validated_snapshot.py check N   --policy P.json --evidence DIR [--remote URL]
python3 tools/validated_snapshot.py select WS --policy P.json --evidence DIR [--remote URL]
```

`check` runs the policy's checks in a fresh checkout of change `N` and writes `DIR/N.json`.
`select` makes workspace `WS` at the newest change with acceptable evidence, and prints how far
behind head it is and why newer evidence was rejected. Neither lands anything. Keep `DIR` outside
every workspace.

```json
{"format": 1,
 "checks": [{"name": "build", "argv": ["lake", "build"], "timeout_sec": 1800}],
 "env": {"PATH": "/opt/mochi-lean/bin:/usr/bin:/bin"},
 "tools": ["/opt/mochi-lean/bin/lean"],
 "box_green": false}
```

Only `format` and `checks` are required. `PATH` defaults to `/usr/bin:/bin`. `box_green` also
requires a completed green row for exactly `N` in `--box-history FILE` (the statement verdicts
above), judged by `checked_merge.numbered_green`, so a later red row wins. Its `context` must
match `N`'s dependency closure in this store.

Evidence is accepted only if all of these hold:

- **State.** The files `select` has just checked out hash to the recorded digest (path, kind,
  executable bit, bytes), and the landed history up to `N` is the recorded one.
- **Integrated.** `N`'s snapshot contains every change landed up to `N`. The later branch of a fork
  does not, so it is refused until a merge joins the branches.
- **Policy.** The policy, the executables it runs from outside the checkout, its `tools` and the
  checker itself hash to the recorded digest.
- **Complete.** Exactly the required checks are recorded, in order, each with exit 0 and no timeout.
  A recheck first replaces the old record with an unfinished one, so an interrupted run is not a pass.
- **Trusted.** The directory and the record belong to the current user and nobody else can write them.

Evidence that fails is skipped, with its reason, in favour of an older change. If the files
themselves do not match, or the evidence changes during the checkout, `select` removes the
workspace and refuses. It never falls back to head. Exit codes: 0 done, 1 a check failed, 4 refused.

The selection rule is tested, not proved, and evidence is unsigned: it is only as good as the
user account that wrote it. No Mochi command, landing or deployment relies on it. `HOME`,
`TMPDIR`, the network and programs a check starts indirectly are not covered unless `tools`
names them.

`tools/validated_snapshot_test.py` holds the tests, and `tools/validated_snapshot_bench.py`
measures latency and peak RSS against the ordinary checkouts.
On a busy MBP (2026-12-22, load average about 60, 1,000 files, 21 changes, 7 rounds), `select` took
a median 0.43 s longer than an unverified checkout of the same change (1.41 s against 0.84 s), and
peak RSS was the same, 123 MB. Single rounds varied by seconds under that load.

## Gaps

- **The GitHub push needs a deploy key (C18-B1).** The box's key, `/var/lib/mochi/.ssh/id_ed25519.pub`, needs write access to BasisResearch/mochi. Until then the mirror commits pile up on `/srv/mochi-mirror` `mochi-main`. The mirror deliberately writes `mochi-main`, not `main`, while agents still push git `main`. Switching it is a decision for the lead.
- **Retried landings are matched by content.** A retry is recognised by agent, intent, base and exact workspace content, so two clients that land identical content under the same workspace name, intent and base count as one landing. A landing whose workspace P4 rewrote (`p4_dropped` not empty) is not matched: its snapshot is not the workspace, so retrying it lands again. A retry's report is recomputed on the store as it was just after the landing. It prints the same lines, and its only event is `land_retry`.
- **Trusted:** Caddy (TLS, token check), systemd (one process per connection), `curl` on the client (only its exit status; its output is decoded and checked by the core), and the shells listed in `docs/TCB.md`. There is no TLS or HTTP in the verified code, matching design §4, which assumes transport encryption from outside.
- `remote_effect`'s `World` keeps the server's and the client's files apart by construction. Locally, both live in one directory, where `Agent.safeWrite` and `validWsName` keep workspace writes out of the store.
- Executable bits are not recorded (C13). The mirror's files are mode `100644`.

## The long-running daemon (`mochid serve`)

Status: **deployed** (`mochid.service` on the box). `tools/site/mochid/switch-daemon.sh` made the switch.

`mochid serve` uses the loaded parent by default. Mapped mode remains opt-in
with `--footprint` or `MOCHID_FOOTPRINT=1`; `--no-mapped` overrides either.
The lower mapped parent memory is measured, but its request latency is currently
5–11 times the loaded reference on Cove. The default will stay loaded until a
matched request-table comparison puts mapped within about1.2 times loaded.
The service command needs no change to preserve the loaded path at head.

Mapped boot performs WAL recovery, rebuilds its auxiliary tables under
`.mochi/footprint`, then maps them before listening. No manual prebuild is
required. Its ready line contains `(footprint;`. `--hot` is independent.
The measurements and remaining compatibility-child costs are recorded in
`coord/C27-S4-P0-default.md`; its default-on deployment instructions are historical.

**The tables are stamped, and a boot keeps them** (C31-G7). Beside the tables,
`prepareFootprint` writes `.mochi/footprint/stamp`: the two store files' lengths
and hashes, how many changes of the store order the tables hold (`base`), the
bucket count, and the owners rows and text-order state over those changes
(`Mochi/Disk/FootStamp.lean`). The next boot (`reuseFootprint`) keeps the tables
when all of that still describes the store: the lengths are still there and the
covered log and objects prefixes still hash the same, the index's first `base`
entries hash as they did, and each of those entries points inside the covered
objects prefix — the last one is checked outright, not assumed. Then
`Disk.reuse_written` says the kept tables are the tables a rebuild would write
now, the changes after `base` are read as the delta (`Disk.KeyLsm`), and the
owners rows and text-order state are extended over those changes only
(`ownRowsScan_split`, `monoState_split`). Anything that does not match, a tail
longer than `footDeltaMax` (4,096 changes), or a damaged stamp: the tables are
rebuilt and stamped again, as before. A damaged *table* is still refused by the
reader's bounds checks (`Disk.Guard`).

On the Cove copy (16,894 changes, 276 MB of objects) the mapped boot was 104.8 s
before this: 25 s store scan, 21 s writer map, 24 s writer cells, 21 s locator,
owners and text order, 6 s text index, 6 s to publish and listen. Two changes:
the locator and the index now come from one pass over the objects file
(`Disk.locsIx`; they hashed it twice), which takes a **rebuild** to 82.1 s, and
a **kept** boot to 63.1 s at 694 MB — the scan, the locator and the index, and
the text index. The parent stays under Kiran's 1 GB bar throughout. What is left
to keep: the locator and the index (21 s), which needs the locator's own
extension lemma, and the text index (8 s), which needs the same stamp treatment
for `TextIndexWritten`. `tools/foot_reuse_test.sh` checks the daemon end to end:
every forge read a client can ask for comes back byte for byte the same from a
rebuilt boot, a kept boot, a kept boot with landings in between, and a boot whose
footprint directory was deleted.

### Shape

- **One process.** `mochid serve` listens on 127.0.0.1:7878 (`Std.Async.TCP`; Caddy still terminates TLS and proxies `/api/*`). systemd runs it as `Type=simple` with `Restart=on-failure`, replacing the per-connection socket units. It holds the store lock for its whole life, so no other process writes the store.
- **Boot** is the store protocol's boot, unchanged (`Crash.walNext` from `bootO`). Recovery reports the objects and records. The default loads `FState.load` and builds read indexes before listening; opt-in mapped mode prepares tables and `Rd` without retaining the loaded store.
- **The cache** in opt-in mapped mode is an `RdMachine` snapshot with mapped reads; `opsCachedRepairedPrepared_sound` connects its operations to the loaded semantics under the documented load, invariant and table-writing premises. In loaded mode the cache is a value `Snap` = the objects bytes `o`, the log bytes `l`, `st = FState.load o l`, the forge source `srcOfF st` with its blame index, and the search index. The current snapshot sits in one reference. A reader takes the value and never sees a half-updated one.
- **Reads** (pull/clone, forge, search) use a pinned snapshot and run in parallel with each other and with a landing. The default supplies a loaded `Snap`; mapped mode supplies `Rd` reads.
- **Per-generation read memos.** A publication is one atomic bundle (`FootPublication`: its generation, snapshot, flag rows and flat table), so a read whose answer is a function of the bundle has the same answer for every request of that generation. `mochi conflicts` is one: `ConflictsDrops.itemsOf` reads the key tables, the head source, the conflicted and dropped files, and the rows pinned with the publication, and nothing else. The daemon keeps one generation's items in `Daemon.confAt` and renders either reply mode from them (`ConflictsDrops.planWith`; `planWith_itemsOf` proves the rendering is the plan `ConflictsDrops.plan` would have produced), and `startConfItems` builds them in the background at every publication so no reader pays for them. Before this, every request rebuilt the lot: on a clone of production at 2,118 changes, 13.4–16.1 s and 3.0 GB of churn per `mochi conflicts`, of which 6.8 s was spent before a single flag row was looked at. After: 0.18 s and 23 MB, a request right after a landing included, with byte-identical output. The memo has its own mutex (`confM`) rather than sharing `rowsM`, so a build in the background never queues behind the commit lane and the lane never queues behind a build, and a background build of an older generation cannot replace a newer entry. `MOCHID_CONFLICTS_PHASES=1` times each table on its own (board `SPEED-conflicts-read`).

  The phase lines mean what they say only because the plan is forced with a branch before the clock is read: `logD s!"... bytes={wire.size} ms={(← IO.monoMsNow)-t}"` lifts the clock read out of the interpolation ahead of the string, so the only strict use of the plan is paid *after* the measurement. That is why these stages read 0 ms for weeks while the request took ten seconds, and why the cost was recorded as the send path's.
- **Landings** go through a single landing worker, in arrival order. For each, the worker:
  1. computes the plan from the current snapshot with the proved engine (`runAOn st` by default; mapped `RdMachine` operations with the opt-in);
  2. hands its batch to the protocol's serve loop (`begin`, append objects, `fsync`, append records, `fsync`, `ack`), the same steps `walNext` already takes for many batches after one boot;
  3. after `ack` only, extends and publishes the snapshot and sends the reply (`FState.extend` by default, a mapped per-key overlay with the opt-in).
  A failed append or repair stops the daemon, as it stops a process today. systemd restarts it and boot recovers.

### What is proved (no `sorry` or `native_decide`; standard axioms only)

1. **`load_append`** (`Impl/Fast/LoadAppend.lean`, incremental load): if `FState.load o l = ok st`, then `FState.load (o ++ frames xs) (l ++ frames ys) = st.extend xs ys`. `extend` puts the new objects and replays the new records. The key lemma is that `submit`, `land` and `replay` neither read nor write `objs` beyond lookups that already succeed. The daemon updates its cache with `extend`, at a cost proportional to the batch, and `landChecked` uses it instead of a full reload.
2. **`daemon_run`** (`Remote/Daemon.lean`): every run of the daemon's control machine `dNext` is a `Crash.Run` of `walNext` from boot with the same observations. So the daemon's life, with kills and power losses and restarts, is a `CliTrace`, and **T10 (`cli_t10`, `cli_t10_stable`) holds unchanged**. Also `daemon_acked`: a reply to a landing is sent only right after that landing's `begin b; ack`, so `reply_survives` carries over.
3. **`daemon_snaps`**: the first snapshot the daemon publishes is the load of the bytes recovery reported. Each delivery publishes the previous snapshot extended by the batch just acknowledged (none for a plan without a batch), and that plan was made on the previous snapshot. Every snapshot is `SnapOK` (`st = FState.load o l`, by 1). So the in-memory state is a cache of the durable log.
4. **`restart_extends`** (proved): if the next boot recovers the cache's bytes followed by whole frames, the rebuilt state is the cache's state extended by them, which is the cached state itself when there are none. **Checked, not proved:** that nothing but a prefix of the one batch in flight comes after the cache's bytes. `t10` constrains each recovery separately, and proving this would need the ghost-state invariant of `Crash/Main.lean` (`T10Inv`) extended to the daemon. `daemon_crash_test.sh` checks it: killed at quiet points, the restarted daemon answers byte-for-byte as before. A landing in flight was never acknowledged; when it is whole in the store, its retry is answered by `land_twice`.
5. **Same answers as from disk** (`planOn_agent`, `planOn_pull`, `planOn_search`, `planOn_forge`): on a `SnapOK` snapshot, the daemon's plan is the one-shot server's `plan` on the snapshot's bytes. Forge answers are `Forge.Api.serve`. `planOn_error`: a snapshot that does not load plans no batch. With `remote_eq_local` and `land_twice`, a landing through the daemon has the same effect as a local one, and a retried one is answered with the original change.
6. **Limits** (`Remote/Limits.lean`): `admit_bounded`/`admitConn_bounded`/`release_bounded` (connections, reads and landings stay within their bounds), `landing_reserved` (a landing is admitted whenever fewer than `lands` are queued, however many reads run), `read_keeps_lands`, `checkHead_cap` (a declared body over its class's cap is refused before any body byte), `checkHead_auth` (a landing request passes only with the bearer token).

### DoS limits (defaults; all in one place, `Limits.default`)

| limit | read (public) | landing (token) |
|---|---|---|
| concurrent | 16 | 1 running + 8 queued, reserved (reads never use these slots) |
| connections in flight | 64 in all; more get `503` at once | |
| request head | 64 KiB, within 10 s | same |
| request body | 64 KiB | 512 MiB, at least 1 MiB/s after 30 s |
| time | `503` at 30 s; the daemon stops at 120 s | a plan past `landHardMs` (600 s) is refused alone, as for memory below |
| memory | bounded by concurrency and response size | a landing is planned in a forked child limited to the daemon's size plus 8 GiB (`--land-mem-mb`); past it, or past the time cap, that landing alone is refused and the daemon keeps serving (C27-D-overcap). With `--plan-in-process`, the daemon stops instead, as before |
| response | a clone streams the store bytes, so no extra copy | |

- **Why "the daemon stops".** Lean cannot interrupt a pure computation, so a per-request cap on time or memory can only be enforced by stopping the process (fail-stop). That is safe because of T10.
  - A landing over its cap has not begun its batch: the watchdog never stops the daemon once `begin` has been observed. So the client is sent `503 … not landed` before the exit, and nothing is in the store.
  - Every acknowledged landing survives the restart (`reply_survives`), and the restart rebuilds the cache (4).
  - A reply lost to the stop is answered by a retry (`land_twice`).
  - Reads are answered from indexes built once per landing, so a read costs about the size of its answer, and the 120 s stop exists only as a backstop.
- **An over-cap landing fails alone (C27-D-overcap).** The plan is computed in a forked child under its own address-space limit (Linux `RLIMIT_AS`: the daemon's size plus `landMemBytes`) and the time cap; the child sends the encoded plan back over a pipe, and the daemon steps its proved machine with it (`waitStep_const`, `decodePlan_encodePlan`; the fork wrapper is in docs/TCB.md). A child past a cap is killed: the client gets the cap refusal with "(the server kept running)", nothing is written, and the next request is served. `--plan-in-process` keeps the fail-stop above. Checked by `tools/remote/limits_test.sh`; on a scratch daemon on the box, the resolve that stopped production twice on 2026-12-11 (`resolve F433476 F430390`, 12.2 GB in the child) was refused in 4 s and the daemon went on serving.
  - **Cost, measured** (box, a copy of the production store of 2026-12-12, production's flags `--hot --land-mem-mb 40000 --land-hard-ms 1800000`, a one-line landing, 10 landings each way in two alternating rounds): planned in a child 44.7 to 51.8 s (mean 47.4 s), in-process 30.7 to 37.1 s (mean 33.2 s), so about 14 s more a landing. Peak resident memory of the daemon and its child together 3.76 GB, against 2.1 GB in-process (the daemon 1.78 GB before; the child's figure counts pages it shares with the daemon). The likely cause: Lean's reference counts write to every object the child reads, so each page of the snapshot the plan touches is copied in the child. Not yet tried: making the snapshot persistent before the fork so its objects take no reference-count writes.
- **Planning still grows with history (board D12, D13).** Landings, `conflicts` and `resolve` replay the whole store through the engine, on the store expanded with every op's past (about 2.7 GB on Mochi's own 220-record store). `conflicts` used to expand it once more for its conflicted files and twice per flagged landing, and `resolve` expanded it again for its reply: `conflicts` peaked at 9.6 GB on the box and stopped the daemon. `Agent.itemsWith` expands it once (`items_eq_itemsF`; the reply's store is passed to `resolveExtra`). Locally, `conflicts` on main went from 92 s and 5.6 GB to 23 s and 3.4 GB, and `resolve F417` from 4.9 GB to 3.6 GB, with byte-identical output. Bounding planning by the change and its read set rather than the history is the open D13 work.
- **C27-R step 1: reads without the store** (landspeed). `Forge.LogF.serveR`, used by the daemon's `forgeOn`, answers the change list from the compact objects (`changesF`: the merge edges and the sets of merge ids and of `main` built once, no change expanded), a path's history from it (`historyF`), and files, a directory, a file's bytes and every file's bytes from a source with no store (`srcH`); the other queries go to `Fast.serveSt` as before. `changesF_eq`, `historyF_eq`, `answer_srcH`, `serveR_eq` (it prints what `serveSt` prints) and `planOn_forge` reproved. On the Cove import (box, scratch daemon): changes 16.4 s / +750 MB to 0.75 s / +143 MB; files 2.0 s / +319 MB to 1.4 s / +7 MB; a directory, a raw file and a file's history 0.1 to 0.5 s and under 15 MB. Still slow: conflicts (4 s), blame (5 s), clone and workspace new (board C27-R).
- **C27-R step 2: workspace new without a per-file tree check** (landspeed). `checkoutActs` computed the tree's conflicts (`treeConflicts`, quadratic in the tree's ops) once per file; `Agent.checkoutActsF` computes them once, and `@[csimp] checkoutActs_eq` (by `rfl`) makes compiled code use it. Cove: `workspace new --remote` 209 s to 8.3 s (the one-shot local command 222 s to 73 s, 60 s of it the store load), the same 1,271 files byte for byte. The reply still holds every file's bytes as a list (+1.5 GB on the daemon).
- **C27-R step 3: blame from the file's writers, conflicts from the live inodes** (landspeed). `Forge.BlameF.serveB` (the daemon's `forgeOn`): blame indexes only the landed changes that wrote the file's key (`owner_writers`: only a writer can have inserted a line there, so the first writer inserting it is `Repo.owner`; `blameF_eq`), not every line of every landed change; conflicts test liveness before flattening an inode and take the id bound from the compact objects without the store or the range of ids (`conflictsF_eq`). `serveB_eq`, `planOn_forge` reproved. Cove: blame 5.0 s / +120 MB to 0.43 s / +6 MB (`kitty/screen.c`, 884 kB of blame, 0.96 s / +55 MB); conflicts 3.95 s / +720 MB to 1.81 s / +29 MB, the same answers byte for byte. Conflicts and files still flatten every live file per request (about 1.4 s), which the hot state's per-key graggles remove.
- **C27-R step 4: replies written straight into a `ByteArray`** (landspeed). A protocol reply was encoded as a list of bytes (`encodeResp`, `Http.render`), about 24 bytes of memory a byte, then copied into an array to send. `Remote.renderB` encodes into the array through the `BCodec` encoders (`actionEncB_ok`, `respEncB_ok`) and adds the header from the body's size; `renderB_eq`: its bytes are `Http.render`'s. The daemon (`Mochid.lean`) sends `renderB` for reads and landings (`sendCloseB`, a job's answer as an array); the shell's claim in docs/TCB.md is unchanged, since the bytes are. Cove: clone grows the daemon by 718 MB (was 13 GB), `workspace new` by 1.07 GB (1.5 GB; the actions still hold each file's bytes as a list), the same files and store byte for byte. A clone still replays the whole store on the client (102 s, 29.6 GB peak).
- **C27-R step 5: `workspace new`'s reply without the list of actions** (landspeed; board C27-R-wsnew). `Remote.WsNewB.planOnB now rt req S` gives the batch, the server messages and the reply's bytes. For `workspace new NAME --base head` on a store with one head it describes the checkout as items, a clean file being its path and its line texts as the stored arrays (`fileTexts`, `joinB`), and writes them straight into the reply (`Item.encB_ok`, `writeEncB_ok`); the `workspace_new` event line stays a server message (`checkoutActs_server`) and nothing is appended to the store (`checkoutActs_notAppend`, `batchOf_noAppend`). `planOnB_eq`: on every request and snapshot it is `planOn`'s batch and server messages and `renderB` of its reply. Not wired in: mochid2 wires it into the landing worker with the hot paths. On Cove the actions' lists are about 750 MB of the 1.06 GB the daemon grows by (a 31 MB checkout).
- **C27-R step 6: the change list and history from a read index** (landspeed). `Remote.Rix.Rix.of st` holds the change rows (`changesF`), the live files and the change list's answer already encoded; `readIx` answers the change list with those bytes and a path's history by filtering the rows with the path's file keys in a hash set (`historyIx_eq`), and writes the reply straight into the array (`sayB_eq`). `readIx_eq`: for every request it is `renderB rt (planOn now req S).reply` when the index is `Rix.of` the snapshot's state (`readIx_other`: any index for the other requests). The daemon's read path (`rixFor`) keeps the index of the last snapshot a read used and builds it again when the store order or the landing log has grown (the snapshots only grow), so the first read after a landing pays for it. Box, scratch daemon, prefixes of the Cove import after 1,000 / 4,000 / 16,936 landings: the change list 0.6 / 1.0 / 12 ms by curl (the first read after a load or landing 0.11 / 0.22 / 0.64-0.91 s, +0 / 13 / 32 MB; was 0.75 s / +164 MB on every read), a file's history 1.0 / 2.1 / 34 ms, `kitty/` 4 / 16 / 132 ms, each under 5 MB, the same bytes as before. Kept in memory; the file `.mochi/rix` comes with the hot state (board C27-R).
- **C27-R step 7: files and conflicts from each live file's flattened lines** (landspeed). `Remote.Flat.Flat.of st` flattens each live file once (`docs`: inode to its lines) and keeps the conflicted inodes with their paths; `readFl` answers files from `docs` (`filesFl_eq`) and conflicts from the kept list (`conflictsFl_eq`: it is `conflictsF`). `readFl_eq`: for every request it is `renderB rt (planOn now req S).reply` when the structure is `Flat.of` the snapshot's state. The daemon's read path (`flatFor`, `readReply`) keeps it as it keeps the change list's index. Box, prefixes after 1,000 / 4,000 / 16,936 landings: files 0.8 / 1.1 / 3.8 ms by curl, conflicts 0.7 / 0.6 / 0.7 ms (was 1.4-1.6 s and 1.8-2.3 s on Cove), the same bytes; the first files or conflicts read after a load or landing builds it (0.11 / 0.96 / 2.36 s, +0 / 65 / 43 MB). Updating only the keys a landing writes is the hot state's (board C27-R-flat).
- **C27-R step 8: `mochi clone --head`, main without history** (landspeed; board C27-R-clone, C1-C4). `Remote.HeadCk.HeadCk` is main's content: the tree's ops, each live file's path and lines, the texts of those lines, `main`, the id counters and a fingerprint (changes held, changes landed). `ckOf st fp` takes it from a loaded state; `answer_ckSrc`: the source it gives answers files, a directory, a file's bytes and every file's bytes as the loaded state does. `HeadCkW`: its codec (`ckB`, `ckB_roundtrip`); the daemon's `GET /api/headck` builds it from the flattened lines it keeps (`ckOfFl_eq`), and `ckBody_ok`: the reply decodes to `ckOf st`; the client writes `cloneFiles` of it, which are main's bytes (`cloneFiles_eq`: `Views.raws (srcH st)`), refusing any path with an empty, `.` or `..` component or under `.mochi` (`safePath`), and keeps the checkpoint as `.mochi/headck`. Plain `mochi clone` is unchanged. Box, prefixes after 1,000 / 4,000 / 16,936 landings: 0.12 / 0.12 / 0.54 s, client peak 39 / 113 / 355 MB, checkpoint 2.3 / 13 / 45 MB, the daemon +4 / 0 / 192 MB (the first after a load or landing also builds the flattened lines: 0.12 / 1.08 / 2.46 s); the full clone of Cove took 102-120 s and 29.6 GB. The same files as `workspace new`. Pull onto a checkpoint by per-key versions (C5) is the hot state's (mochid2).
- **C27-R step 9: the head clone as a stream of files** (landspeed). `Remote.HeadCkS`: `GET /api/headck?stream` sends frames (`BCodec.barr`): a header (fingerprint, `main`, id counters, file count), the tree's ops, then one frame per live file with its lines and their texts (`streamB_toList`, `unframes_frames`, `hdr_roundtrip`, `rec_roundtrip`). `mochi clone --head` reads each frame's length and then exactly its bytes, writes the file (`fileOfRecB`, into an array of its final size: `fileOfRecB_eq`), keeps the stream as `.mochi/headck` and does not decode the tree's frame (11 MB of ops with their pasts on Cove); it checks the file count at the end. `streamFiles_eq`: the files are `cloneFiles` of the checkpoint, so main's bytes. Box, prefixes after 1,000 / 4,000 / 16,936 landings: client peak 19 / 41 / 31 MB (was 39 / 113 / 355 MB; git clone of Cove 45 MB), 0.02 / 0.08 / 0.26 s, the same files as `workspace new`. The largest frame sets the peak (Cove: 4.7 MB for its largest file; the 4,000 prefix has a larger file relative to its size).
- **C27-T1: `tools/remote_test.sh` "forge changes"** (landspeed). The step asserted at least 8 changes; the workflow's store holds 7 that are not merges (the change list leaves merges out, as `Repo.changes` does), and the list served was already the same as the local one (`readIx_eq`, `serveR_eq`). It now checks that the list served is byte for byte the one `mochi forge changes` prints for a fresh clone of the server (and holds at least 7). Green in both modes (`DAEMON=1` and the per-connection server).
- **C27-R step 10: a directory, a file's bytes, one change and blame without re-flattening** (landspeed). `Remote.FlatReads.readFl2`: a directory's entries, a path's resolution and a file's bytes read the live files and lines `Flat` keeps (`entriesFl_eq`, `resolveFl_eq`, `rawFl_eq`); one change is found among the compact objects and only it is expanded (`changeAtF_eq`, `changeFl_eq`; it built the whole thin store and the owner index, +450 MB). `Remote.Bix`: the compact objects grouped by the keys they write, once per snapshot (`writersOf_get`), and a file's blame from its landed writers' ops at its key alone (`ownerAt_eq`) and its lines kept (`blameP_eq`). `readFl2_eq`, `readBl_eq`: the reply is `renderB` of `planOn`'s. Box, after the first read built them: prefixes 1,000 / 4,000 / 16,936 landings, by curl: `tree/kitty` 0.9 / 1.2 / 2.6 ms (Cove was 0.68 s), `raw/kitty/screen.c` 5.5 / 8.8 / 24 ms (0.16 s), `change/900` 0.8 / 1.2 / 2.8 ms (0.71 s, +450 MB), blame of `setup.py` 2.9 / 34 / 72 ms and of `kitty/screen.c` 8 / 20 / 122 ms (0.9 and 0.96 s; git blame 0.07 s), each the same bytes as before and as `mochi forge` on the store. Building the writers index costs the first blame after a landing (Cove 0.5 s).
- **C27-R step 11: search from the flattened lines** (landspeed). `Remote.SearchFl.searchFl`: each live file's lines come from `Flat`, a line's text is decoded from the stored bytes without a list of them (`lineTextF_eq`), matching is core's `String.contains` (`occursF_eq`, from `String.contains_string_eq_internal`) instead of two character lists a line, and owners are built only for files with a hit, from that key's landed writers (`Bix`, `ownerAt`). `searchFl_eq`: it is `answer`'s search; `readSr_eq`: the reply is `renderB` of `planOn`'s. Box, prefixes 1,000 / 4,000 / 16,936 landings, by curl, after the first read built the lines and the writers index: a needle with no hit 48 / 148 / 553 ms, `screen_reset` 52 / 161 / 737 ms, `TODO` 51 / 388 / 794 ms; Cove was 8.5 s. A needle on nearly every line (`def`, 2.5 MB reply) 74 ms / 1.6 s / 6.2 s. git grep on a kitty checkout: 10 ms (it names no inserting change). Each reply the same bytes as before and as `mochi forge search` on the store.
- **C27-R step 12: search owners without expanding the writers** (landspeed). A needle on most lines spent its time building each hit file's owners from its writers expanded whole: the import change writes every file, so it was expanded, then scanned, once per file. `Remote.SearchOwn`: `lopsC o p` reads a compact change's line ops at `p` (`lopsC_eq`: `lopsAt (expandT o) p`) and owners keep the compact object (`ownerAtC_eq`). `Remote.SearchG`: `groupC o` groups a change's ops by key in one pass (`groupC_get`), and `BixG` keeps each key's writers with their groups, built once per snapshot (`writersOfG_get`). `readSrG_eq`: the reply is `renderB` of `planOn`'s. Box, prefixes 1,000 / 4,000 / 16,936 landings, by curl, after the first search built the index (Cove 1.8 s, +243 MB): `def` (2.5 MB reply on Cove) 55 ms / 254 ms / 0.71 s (was 6.2 s), `e` (64 MB reply) 0.16 / 0.80 / 2.5 s, `screen_reset` 47 / 146 / 525 ms; each the same bytes as step 11's.
- **C27-R step 13: histories and the bundle from the read indexes** (landspeed). `Remote.Histories`: `keyRows` lists, per file key, the landed change rows writing it in one pass (`keyRows_get`); a path with one file under it reads its history there, a directory filters the rows as `Rix.historyIx` does (`historyK_eq`); `readHs_eq`. `Remote.Bundle`: the change rows from `Rix`, files, conflicts and directories from `Flat` (`filesOutFl_eq`, `dirsG_eq`), each live file's blame from its key's grouped writers, lines grouped by the compact change (`groupO_eq`, `blameG_eq`), line texts from the stored bytes (`hunkOutF_eq`); `bundleG_eq`, `readBd_eq`. Box, prefixes 1,000 / 4,000 / 16,936 landings, by curl, after the first reads built the indexes: histories 2 / 18 / 290-445 ms (0.5 MB on Cove; was refused at 30 s), bundle 0.17 / 0.86 / 2.6 s (95 MB on Cove; was refused at 30 s). At 1,000 each the same bytes as `mochi forge`; at 4,000 the local command did not finish in 10 minutes.
- **C27-R step 14: every file's bytes written straight into the reply** (landspeed). `Remote.Raws.rawsS` walks the live files of `Flat`, reads each file's lines (`rawFl`, `rawFl_live`) and prints its bytes as decimals as it goes (`numsS_eq`: `Json.encS` of `natsJ (bytesOut b)`; `rawEntS_eq`, `entsS_eq`), so one file's bytes are live at a time and no JSON node is built per byte. `rawsS_eq`: it is `encode` of `answer`'s raws; `readRw_eq`. Box, prefixes 1,000 / 4,000 / 16,936 landings, by curl, after the first read built the lines: 0.14 / 0.73 / 2.1 s (7 / 38 / 103 MB), +55 / +220 / +294 MB at most (Cove was 6.5 s, +3.3 GB; the local `mochi forge raws` on Cove 72 s, 20 GB). Same bytes as `mochi forge raws` at 1,000 and on Cove.
- **C27 M1: no reload while planning a landing.** A landing used to reload the store from its bytes for the snapshot, the merge, P4 and the report (15-19 GB each on Cove). `Agent.landCheckedOn` plans it on the daemon's loaded state and gets each next state by `FState.extend` of the batch (`afterOn`, checked to be whole frames, by `load_append`). `landCheckedOn_eq` and `runA_eq_runAF`: the same actions as `landChecked` whenever the state is the load of the bytes. The report still expands the store with every op's past, which on Cove passes 54 GB (board C27, M2).
- **The token.** The daemon also checks the bearer token itself for the landing route, from a file named in the unit, in addition to Caddy. A local process on the box cannot use the reserved landing slots without the token either.

### Capacity at deploy and boot (C27-R-planlane)

`install.sh` (also called by `deploy-from-mochi.sh`) writes `mochid.service`'s
`MemoryMax` as 40% of the target box's `/proc/meminfo` `MemTotal`, in bytes,
rounded down, with a 16 GiB minimum. If `MemTotal` cannot be read, it keeps the
16 GiB fallback. The generated value is logged before `daemon-reload`.
A temporary `MemoryMax=48G` drop-in can be removed when deploying this change;
other systemd overrides still take precedence. The source unit keeps its 16 GiB
fallback for a manual installation.

Once the store has loaded and the effective planning pool has been selected,
landing admission defaults to `max 9 (4 * pool)`: pool 8 admits 32 landing
requests, rather than 9. `--lands N` still overrides admission, including zero.
The planning pool itself, connection/read limits and planning caps are unchanged.
The ready line prints both pool and landing capacity. Connection admission still
has its independent `--conns` bound (64 by default).

`limitsForPool_admit` identifies the unchanged admission function with the
selected limit, `limitsForPool_explicit` proves the old configuration is retained
for an explicit override, and `limitsForPool_read` / `limitsForPool_head` preserve
read admission and head checks. `tools/site/mochid/memory_test.sh` checks memory
sizing and generated units. `tools/remote/capacity_test.py` checks actual HTTP
admission, excess refusals, independent reads, slot release and explicit overrides;
its optional `--seed DIR --baseline MOCHID` mode compares full workspace-new
reply bytes on private copies of a production store.

### Trusted (TCB additions, `docs/TCB.md`)

- The accept loop, connection threads, deadlines and the watchdog. This includes reading resident memory from `/proc/self/statm`; on macOS there is no memory watchdog, only the time caps.
- The single reference holding the current `Snap`.
- `Std.Async.TCP` (libuv), and systemd (`Restart=on-failure`, a `MemoryMax` backstop above the per-landing cap).
- Production first on a shared box (board C31-R3): the mochid units have `CPUWeight=1000` and `IOWeight=1000`; fleet jobs run in `fleet.slice` (`CPUWeight=20`, `IOWeight=20`, `MemoryMax=64G`) through `fleet-run`, and `fleet-check.timer` writes a journal warning (`journalctl -t fleet-check`) when the load passes twice the cores or leaked fleet processes pile up (`tools/box/`, installed by `install.sh` through `install-fleet.sh`).
- They decide only *when* to run what the core plans. The order of system calls stays the proved machine's.

### Checked by brute force

- `tools/remote/daemon_crash_test.sh`: SIGKILL the daemon every 0.2–1.5 s during landings, which retry until answered, and restart it. Checked: (a) every acknowledged change is present and no landing is made twice; (b) at quiet points, the daemon's forge `bundle` and `search` answers are byte-identical to `mochi forge bundle`/`mochi search` replaying a copy of the files from scratch, which checks the cache against a full replay; (c) killed at a quiet point, the restarted daemon answers exactly as before.
- `DAEMON=1 tools/remote_test.sh`: the 18-command local-vs-remote differential against the daemon. Stores, events, workspaces and output are identical.
- `tools/foot_table_conflict_test.sh`: a landing from a base carrying an open conflict the landing does not touch, over the mapped daemon (`serve --footprint --hot`) whose land requests go through `planTableLandU`. Checked: the landing is accepted, the conflict stays open on the same inode, a fresh checkout writes every side byte for byte as before, and a landing that does overwrite the conflicted path is still refused naming it. `tools/remote/snapshot_u_mapped_test.py` covers the same route more widely (both modes, the retry, the resolve) but takes `--bin` and a fresh `--out`, so it is run by hand; this one takes no arguments and skips when the binaries are absent, so it runs with the other suites.
- `tools/remote/limits_test.sh` checks:
  - the token (401 without or with a wrong one);
  - size caps from the head (413), chunked bodies (411) and a slow head (400);
  - 60 parallel reads with one read slot: the excess gets `503` while a landing is admitted and lands;
  - the landing time cap: a plan that ended late is refused; a plan still running stops the daemon. Nothing is written in either case, and the restarted daemon lands it.

### Switching the box (done)

Run `tools/site/mochid/switch-daemon.sh`. It installs `mochid.service` and the token for the daemon, disables `mochid.socket` and starts the daemon; Caddy is unchanged. To undo: `systemctl disable --now mochid.service; systemctl enable --now mochid.socket`. `mochid` with no arguments is still the one-shot process.

Landing performance (the 3ba20be sync timing out) belongs to `land-perf`, not this plan. The daemon removes the per-request reload, but not the engine's own cost.

## Per-request journal line (C27)

Every request mochid answers ends with one line on stderr (the journal):

```
mochid: request id=12 kind=agent:land ms=812 rss_start_mb=1100 peak_mb=1450 grow_mb=350 concurrent=1 path=history outcome=answered
```

`kind` is `agent:<command>`, `forge:<query>`, `pull` or `search`. Memory is the
process's resident set (Linux `/proc/self/statm`; 0 elsewhere), sampled every
100 ms while the request runs, so with `concurrent` above 1 the growth is
shared with the other requests in flight. `path` is the engine path of a
landing or resolve: `history` (the replay) until the hot-state engine lands,
then `hot`, and still `history` for a landing from a non-linear `--base N`
(Spec/Version.lean, `Linear`). To find the heavy requests:
`journalctl -u mochid | grep 'mochid: request' | sort -t= -k6 -n`.

The memory cap (`landMemBytes`, 8 GB) now covers a whole read as well as a
landing's planning: a read that grows resident memory past it stops the
daemon (exit 75, as for planning; a read writes nothing), and the line before
the exit names the request. It stands down while a landing is past its plan,
since that landing may be writing its batch.
