# Moving Mochi off the Hetzner box

Kiran's decisions of 2026-12-18: once the E1 evaluation on the Hetzner box finishes,
Mochi's hosting moves to her Framework laptop, `dashboard.kirancodes.me` becomes the
public front door, and every project of hers goes on Mochi. The domain
`https://mochi.kirancodes.me` does not change, and no client learns anything new:
clients only know the URL.

This is the plan. Nothing in it has been done yet. Sections 1 and 2 are what is
there today and what the two machines are; 3 to 8 are the pieces to build, in the
order they are built; 9 is the cutover and the way back; 10 lists what only Kiran
can decide, each of which is also its own board item.

## 1. What the box runs today

Read from `tools/site/mochid/` and `docs/mochid.md` at change 1882. Marked (?) is what
the source says the installer does and nobody has confirmed on the live box, because no
agent on the Framework has a login there (board `H0-ssh-access`).

| Piece | What it is |
|---|---|
| Caddy | TLS for `mochi.kirancodes.me`, `/api/*` to `127.0.0.1:7878` with the token check (`mochi-auth.caddy`), `/NAME/api/*` to each project's port, everything else static from `/var/www/mochi` |
| `mochid.service` | the `mochi` project's daemon in `/srv/mochi`, `--hot`, `MemoryMax` 40% of MemTotal with a 16 GiB floor, `CPUWeight`/`IOWeight` 1000 |
| `mochid-project@NAME` | one daemon per other project in `/srv/projects/NAME`, `MemoryMax` 16G; `cove` and `kensa` run `--hot` |
| `/etc/mochid/projects` | the registry: `mochi 7878`, `cove 7879`, `kensa 7880`, with the GitHub repo and branch |
| `/etc/mochid/token`, `/etc/mochid/tokens/NAME` | the landing tokens (the daemon checks them as well as Caddy) |
| `mochi-mirror@NAME.path` | watches `.mochi/log`; after each landing runs `mochi-after-land NAME`, which rebuilds that project's static forge pages into `/var/www/mochi/NAME/` from a snapshot of the store |
| `mochi-github-sync@NAME.timer` | hourly `mogi export` of a snapshot into `/srv/mirrors/NAME`, pushed to GitHub as a fast-forward with a per-project deploy key, behind the two shrink guards and the `/etc/mochid/mirror-hold/NAME` marker |
| `mochi-statements@mochi.path` | after each landing, `mochi-statement-check`: checks out each numbered head, builds every `Mochi` module in `/var/lib/mochi/statements/build` with the pinned toolchain in `/opt/mochi-lean`, compares LeanFacts nodes with the last green whole-main baseline, writes `/var/www/mochi/statements/mochi.json` and the immutable `green.json`. 30-minute deadline, 24 GB cgroup |
| `mochi-auto-merge.timer` | a oneshot a minute after the last finished; with several heads, checks each numbered head green against a trusted numbered common ancestor, then runs `tools/checked_refresh.py` (joined tree against baseline and every parent, empty statement/Spec/approved/meaning deltas, `tools/fuzz/regress/run_all.sh`) and publishes a checked merge. 24 GB, 30-minute deadline, `fleet.slice`, nice 10 |
| `mochi-build-cache@mochi.path` | after landings on `mochi`, `mochi-build-cache-fill` builds with `/opt/mochi-lean` and publishes the Lake outputs under `/var/www/mochi/build-cache` |
| `mochi-lean-versions@NAME.timer` | the nightly Lean-version check |
| `fleet.slice`, `fleet-run`, `fleet-check.timer` | box hygiene (board C31-R3): low CPU/IO weight for fleet jobs, a journal warning on overload or leaked processes |
| `/dl/` | the published clients: `version`, `vN/mochi-linux-x86_64`, `vN/mochi-darwin-arm64`, hashes, `src.tar.gz`, `head` |
| `deploy-from-mochi.sh` | the deploy: clone the canonical store read-only, select a numbered revision with a green statement verdict, build, install, publish the Linux client |

Hardware (`docs/linux.md`): Ubuntu 26.04.1, kernel 7.0, Ryzen 7950X3D, 32 threads,
125 GB, `/` ext4 on md RAID1 over two NVMe drives, `data=ordered`, barriers on.

## 2. The two machines it moves to

|  | Hetzner box (today) | Framework (`vibux`) | dashboard.kirancodes.me |
|---|---|---|---|
| CPU | 7950X3D, 32 threads | Ryzen AI 9 HX 370, 12 | 4 cores |
| RAM | 125 GB | 93 GB (51 GB in use by the fleet when this was written) | 7 GB |
| Disk | NVMe RAID1, ext4 | 1.5 TB free | ~7.8 GB free |
| Filesystem | ext4 `data=ordered` on md RAID1 | **btrfs** on LUKS2, `compress=zstd:3` | (not checked; no login) |
| Network | public IPv4 | work tailnet only, no public address | public IPv4, nginx |

Two differences matter and neither is cosmetic.

**Threads: 32 to 24.** (This said "32 to 12" before I measured it. `lscpu` says 12
cores, 2 threads per core, 24 CPUs, and the daemon's own boot line says "24 cpus from
/proc/cpuinfo". A quarter less, not two thirds. Note that `nproc` returns **12** in an
agent's shell while `nproc --all` returns 24, and the agent environment sets
`MAKEFLAGS=-j6` — anything sized from `nproc` here uses half the machine.) Everything
slow on the box is a Lean build: the statement checker (about 4 minutes cold, 30 s after
a landing), the auto-merge worker, and the build-cache fill, all on the machine Kiran is
also using. They go in `fleet.slice` at nice 10 so production keeps priority, but the
statement check's 30-minute deadline was sized for the box, and that is the one number
still unmeasured: when I came to take it the fleet had 31 `lean` processes running at
load 40, and a build measured in that is a number about the fleet. See
`coord/H15-framework-measurements.md` §5.

**The disk is not as free as it looks.** `df` says 1.5 TB free, and board
`C31-R-vibux-disk` says this same filesystem hit 100% on 2026-12-16, two days before
this plan, with 8 GB free, while agents wrote about 49 GB in twenty minutes. It is at
14% now. Underneath, `btrfs filesystem usage` says 1.80 TiB of 1.82 TiB is **allocated**
to chunks holding 226 GiB, with 19 GiB unallocated. That is btrfs allocation exhaustion:
`df` counts the free space inside allocated chunks, but a new metadata chunk has only
19 GiB to come from, and that is the state in which a filesystem with a terabyte
"free" returns ENOSPC. A `btrfs balance -dusage=50` returns the empty chunks, and this
wants doing before the Framework holds the canonical store, not after
(board `H10-framework-disk`). A store that cannot append is a store that cannot land.

**ext4 to btrfs.** The crash model in `spec/Mochi/Swap/FS.lean` is written for two
kinds, `ext4` and `macos`, and is trusted, not checked against a kernel. `docs/linux.md`
says plainly: keep stores on ext4. The Framework has no ext4 filesystem at all. Putting
the canonical store on btrfs puts it outside the model as written, which is a change to
what Mochi trusts, so it is Kiran's to decide and not mine (board `H2-btrfs`). What I can
say now:

* btrfs never overwrites a data block in place, so an interrupted append leaves the
  file at its old length or at a prefix of the new one, which is what the model asks of
  a torn write.
* `RENAME_NOREPLACE`, which the swap protocol needs, is supported.
* The disk work already treats btrfs as first class: `FICLONE` is how
  `Cas.materialize` places workspace files (`docs/disk.md`), so workspaces on btrfs
  are better off than on ext4, where they fall back to full copies.
* What is genuinely different is `compress=zstd:3` and the CoW/`discard=async` path,
  on which I have no argument either way, and the LUKS layer below.

Three ways out, in the order I would take them:

1. Give `/srv` its own ext4 filesystem on the Framework, so the modelled stack is the
   one in use. There is no free raw partition, so this means an ext4 image on a btrfs
   subvolume with `chattr +C`, which keeps ext4's journal and barriers but still sits on
   CoW underneath. Honest, cheap, and not actually the modelled stack.
2. Run on btrfs and extend the model with a `btrfs` kind, argued the way `ext4` and
   `macos` are argued, with a `tools/linux/btrfs_check.sh` beside `ext4_check.sh` for
   what is checkable here (barriers, `fsync` of a file and of a directory,
   `RENAME_NOREPLACE`, no `nobarrier`). This grows `docs/TCB.md`, which needs the lead's
   agreement.
3. A second NVMe in the Framework's expansion slot, formatted ext4. The only option
   that needs no argument at all, and the only one that needs hardware.

I recommend 2, with `ext4_check.sh` generalised, and 1 as the fallback if Kiran would
rather not touch the trusted base during a move. Either way this is settled before
anything lands on the Framework's store, not after.

## 3. The Framework becomes the primary

Built in parallel with production, on **copies** of the stores. Nothing on the Hetzner
box changes while this happens.

The copies do not need the lead to make them: `mochi clone` and `mochi pull` are public
and proved byte-identical to the server (`pullReply_spec`, `pull_eq`, and the live check
in `docs/mochid.md` that a public clone's head checkout equals `git archive main`
exactly). So:

```sh
mochi clone https://mochi.kirancodes.me       /srv/mochi
mochi clone https://mochi.kirancodes.me/cove  /srv/projects/cove
mochi clone https://mochi.kirancodes.me/kensa /srv/projects/kensa
```

and `mochi pull` keeps them current while the box is still live. This is better than a
copy of `/srv` for the same reason the mirror below is: the clone is checked against
the server's bytes by the client, where a `cp -a` is checked by nothing.

Then, on the Framework, exactly the box's shape:

* `tools/site/mochid/install.sh` with its registry, so `mochid.service` serves `mochi`
  and `mochid-project@cove`/`@kensa` serve theirs. `memory-max.sh` gives
  `MemoryMax` = 40% of 93 GB = 37 GB, which is above the box's floor and fine, but the
  Framework is also Kiran's laptop with 42 GB free right now, so this is the number to
  watch first.
* `install-statements.sh`, `install-auto-merge.sh`, `install-build-cache.sh`,
  `install-lean-versions.sh`, `tools/box/install-fleet.sh`.
* The local reverse proxy, and the units, and the `mochi` user. None of that can be
  installed the way the box installs it: see section 3b, which is the real size of this
  step.
* No `nixos-rebuild switch` and no `sudo`: every change to this machine is a commit to
  `~/vibux` `main` and a `vibux-rebuild`, which Kiran approves from her Mac or phone.

**Measured, on clones, with production untouched** —
`coord/H15-framework-measurements.md`. All three stores are 446 MB on disk; the `mochi`
store mapped with a kept footprint stamp boots in 18.2 s at 538 MB resident, against
32.1 s and 7,134 MB loaded; all three mapped fit in 1.19 GB, which is what makes the 7 GB
dashboard viable for the mirror and a loaded daemon there impossible. And a one-line
landing needs `--hot`: without it, planning that edit took 8.3 GB and hit the 8 GiB
per-landing cap; with it, 78 MB. That last one is a defect for this whole project and is
`H16-hot-new-projects`.

**What is still to measure.** On copies, with production untouched, record: a cold
statement check, a check after a landing, an auto-merge attempt, a build-cache fill, a
`workspace new --base head`, and a landing of a realistic size. If the statement check
goes past its 30-minute deadline on 12 threads, `MOCHI_STATEMENTS_TIMEOUT_SEC` is the
wrong lever (it only shortens); the unit's `TimeoutStartSec` and the deadline constant
move together, and that is a landing, not a configuration change.

The store lives at `/srv/mochi` and `/srv/projects/NAME` as on the box, so every
server-side script keeps its paths. Nothing in anything landed names a machine: the
rule is the URL in clients and config, the machine from the environment.

## 3b. The box's install model does not exist on NixOS

This is the biggest piece of work in the move and the one I underestimated when I wrote
section 3. `install.sh` is a root shell script for Ubuntu: it adds a user, writes unit
files into `/etc/systemd/system`, runs `systemctl enable --now`, and installs a
Caddyfile. On NixOS **`/etc/systemd/system` is a symlink into `/nix/store`**, so the
unit-installing half of that script cannot run here at all. Measured on the Framework,
not assumed:

| What `install.sh` does | On NixOS |
|---|---|
| `useradd --system mochi` | declarative: `users.users.mochi`. The script's `id mochi \|\| useradd` then succeeds and does nothing, so it stays idempotent |
| binaries into `/srv/mochid/bin` | **works unchanged**: `/srv` exists, is root-owned and unmanaged |
| `/etc/mochid/{projects,tokens,mirror-hold}` | **works unchanged**: `/etc` is a real root-writable directory (`/etc/ssh` and `/etc/nixos` are real directories beside the store symlinks), and an unmanaged file there survives a rebuild |
| `/etc/caddy/Caddyfile`, `/etc/caddy/mochi-projects.caddy` | the directory can be created, but the Caddyfile has to be the module's, or the two will drift |
| `install -m 644 $D/$u /etc/systemd/system/` (8 units) | **refused**: that path is `/etc/static/systemd/system`, read-only in the store |
| `systemctl daemon-reload`, `systemctl enable --now` | refused for the same reason: `enable` writes `.wants` symlinks under that path |
| `sed -i s/^MemoryMax=/` on the installed unit | nothing to sed; the number belongs in the module |
| `install-fleet.sh` → `/usr/local/bin/fleet-run` | **`/usr/local` does not exist** and is on no PATH |
| `install-lean-versions.sh` → `/opt/mochi-lean` | **`/opt` does not exist**; it can be created, but it is another unmanaged root path |
| `install-statements.sh`, `install-auto-merge.sh`, `install-build-cache.sh` | each installs units, so each is blocked on the same thing |

The split that falls out of the table is clean, and it is the proposal:

**`/srv` stays imperative. `/etc/systemd` and Caddy become declarative.** Binaries,
stores, mirrors, build caches and the statements build directory all live under `/srv`
and `/var/lib` and keep working exactly as they do on the box, which means
`deploy-from-mochi.sh` keeps working as the deploy. The units, the `mochi` user, the
slice and the Caddy config move into a `modules/mochid.nix` in `~/vibux`, built from the
same unit files in `tools/site/mochid/` so the two cannot drift — the module reads them
rather than restating them.

`install.sh` grows one branch, not a fork: with `MOCHI_DECLARATIVE=1` it skips the unit
installs, the `sed`, the `daemon-reload` and the `systemctl enable`, does everything else
unchanged, and prints which units the operator must have in the module. The box's own
install path is untouched, which matters because the box stays as the fallback for a week
after cutover and must keep deploying.

Four details the table does not show, each of which would otherwise be found at 3am:

* **Unit PATH.** On the box these scripts run with a distribution's PATH. A NixOS unit
  gets almost nothing. `mochi-after-land` needs `python3` (and Pygments, or the forge
  loses its colours), `mktemp`, `flock` and GNU `stat -c`; `mochi-github-sync` needs
  `git` and `ssh`; `mochi-statement-check` needs the Lean toolchain and `leanfacts`. Each
  service needs its own `path = [ ... ]`, and the first symptom of getting it wrong is a
  forge page that stops updating rather than an error anybody sees.
* **Template and path units.** `mochid-project@`, `mochi-mirror@.path`,
  `mochi-github-sync@.timer`, `mochi-statements@.path`, `mochi-build-cache@.path` and
  `mochi-lean-versions@.timer` are all templates or `.path`/`.timer` units. NixOS does
  these (`systemd.services."mochid-project@"`, `systemd.paths`), but the instance names
  come from the registry, which is imperative — so the module declares the templates and
  the script still does the per-project `enable`. That one `systemctl enable --now
  mochid-project@NAME` is the one imperative systemd call that has to keep working;
  enabling a template instance writes a `.wants` symlink, which needs
  `/etc/systemd/system` to be writable. **It is not.** So instance enabling has to become
  declarative too, which means a new project needs a `vibux-rebuild`, which means
  `mochi-new-project` from section 7 is a two-step on this machine: land the registry
  line, then rebuild. That is worth knowing before writing the script, and it is the one
  place where "one command" becomes two.
* **The Caddyfile import.** Keep the generated `/etc/caddy/mochi-projects.caddy`
  imperative so adding a project does not need a rebuild, and have the declarative
  Caddyfile `import` it. NixOS validates Caddy's config at build time, so the module must
  also create an empty `mochi-projects.caddy` via `systemd.tmpfiles` when it is absent,
  or the first build fails on an import of a file that does not exist yet.
* **The token.** `/etc/mochid/token` cannot live in the Nix store: the store is
  world-readable. It stays an imperative 0640 file owned by group `mochi`, placed by
  hand, which is what the box does anyway — and it is a secret on a machine
  `~/vibux/CLAUDE.md` says should not hold secrets. That is the same decision as the
  tunnel key (`H4-tunnel-key`) and should be answered with it.

**One thing that is not a problem, checked rather than feared.** I expected the Lean
toolchain to be the blocker, because elan downloads prebuilt binaries dynamically linked
against `/lib64/ld-linux-x86-64.so.2`, which NixOS normally does not have.
The Framework has it, and `~/.elan/toolchains` already holds
`leanprover--lean4---v4.34.1`, the version in `spec/lean-toolchain`: `lean --version`
reports 4.34.1 and `lake --version` 5.0.0 natively. The fleet has been building Mochi's
proofs on this machine all week. So `install-lean-versions.sh` and the statement
checker's pinned toolchain copy work here; only their `/opt` path needs creating.

## 4. The front door: tunnel and nginx

`dashboard.kirancodes.me` (`root@5.78.178.232`) already serves Kiran's dashboard,
plwiki and pldb. **None of those is touched.** What is added is one `server` block for
`mochi.kirancodes.me` and one upstream.

The Framework has no public address and is on the basis.ai work tailnet, which the
dashboard does not join. So the link is a reverse SSH tunnel opened **from** the
Framework:

* On the dashboard: a user `mochi-tunnel`, with `/home/mochi-tunnel/.ssh/authorized_keys`
  holding one key restricted to forwarding and nothing else —
  `restrict,port-forwarding,permitlisten="127.0.0.1:7900"`. `restrict` turns off
  agent and X11 forwarding, a pty, and command execution; `permitlisten` means that key
  can bind that one port and no other. `GatewayPorts no` keeps the listener on loopback.
* On the Framework: a systemd unit (`mochi-tunnel.service`, `Restart=always`,
  `RestartSec=5`) running `ssh -N -T -o ExitOnForwardFailure=yes -o ServerAliveInterval=20
  -o ServerAliveCountMax=3 -R 127.0.0.1:7900:127.0.0.1:<local caddy port> ...`.
  `autossh` adds nothing that `ServerAlive*` plus `Restart=always` does not; one fewer
  package.
* The private key lives only on the Framework. `~/vibux/CLAUDE.md` says not to put
  secrets on this machine, and this is a secret on this machine, so it is a key whose
  only power is to bind one loopback port on one host — which is the point of
  `restrict` plus `permitlisten`, and why it is worth writing out rather than using a
  general key. It is generated on the Framework, and only the public half goes to the
  dashboard. (`H4-tunnel-key`.)

nginx on the dashboard:

```nginx
upstream mochi_primary {
    server 127.0.0.1:7900 max_fails=1 fail_timeout=10s;  # the Framework, through the tunnel
    server 127.0.0.1:7901 backup;                        # the local read-only mirror
}
```

with `proxy_next_upstream error timeout http_502 http_504;`. When the tunnel is up
everything goes to the Framework. When it is down — the laptop is asleep, off the
network, or rebuilding — nginx falls through to the mirror on the same box, which
answers reads and refuses landings. That is exactly the behaviour Kiran asked for, and
it needs no health-checking logic of its own.

Three details that bite:

* **Request size.** A landing's body is large (the C31 work measures requests of tens of
  MB). `client_max_body_size` has to be set high — the box's Caddy has no such limit —
  and `proxy_request_buffering off` keeps nginx from spooling every landing to the
  dashboard's small disk.
* **Timeouts.** A landing can take minutes. `proxy_read_timeout` and
  `proxy_send_timeout` must exceed the daemon's own land deadline (`Limits`, 1800 s),
  or nginx will cut a landing the daemon is about to acknowledge. A landing cut after
  the durable append is not lost — `Idem.lean` makes the retry return the original
  change — but it is a confusing failure and it is avoidable.
* **`proxy_next_upstream` and non-idempotent requests.** `POST /api/v1` is a landing.
  nginx will retry a POST on the backup if the primary fails *before a response*, which
  is safe here only because of idempotency: the retry reaches the mirror, which refuses
  it as a mirror, so it cannot double-land. Worth stating because it is load-bearing.
* Certificates: the dashboard already terminates TLS for its own names, so
  `mochi.kirancodes.me` is one more certificate on a box that is already doing this.

**Test hostname first.** Everything above goes up under a name that is not
`mochi.kirancodes.me` and is proved end to end before any DNS change. Which name, and
the DNS change itself, is Kiran's through the lead (`H5-test-hostname`).

## 5. The read-only mirror on the dashboard

Mochi has no replica mode. It needs one, and the shape of the store makes it cheap:
`.mochi/log` and `.mochi/objects` are append-only, and `Req.pull objLen objHash log`
asks for the bytes after a prefix the client names. Serving a pull is a byte range over
two append-only files. It needs no index, no flags table, no snapshot map — none of the
machinery that makes a daemon large.

So the mirror is two things, and only one of them is a process:

**Static pages.** `/var/www/mochi` on the Framework is already the whole forge:
`mochi-after-land` builds static HTML and JSON there after each landing, and Caddy
serves it as files. Rsync that tree to the dashboard after each build and nginx serves
every GET — the forge, the project list, blames, raws, `statements/`, `/dl/` — out of
files, at zero memory. This is the part that makes the 7 GB machine viable.

**`mochid serve --replica`,** one small process, for the binary POST protocol.

* It answers `pull`, and `forge` reads that need the daemon.
* It refuses `land`, `resolve`, `claim`, `release`, and `workspace new --base head`
  (which can land a merge change) with one message: *"mochi.kirancodes.me is answering
  from its read-only mirror because the primary is offline; this landing was not
  applied. Try again when the primary is back."* Fail fast, say which, and say that
  nothing happened — the same contract the 502 retry hint already has.
* `workspace new --base N` is a read and is allowed, so an agent can still get a
  workspace off a mirror and land it later.

What has to be proved, in Lean, with no changed theorem statement or `spec/` definition
without asking the lead first, and every new function proved equal to the old one:

* `replica_no_append`: for every request, the replica's plan appends nothing to the
  store. By cases on `Req`; the write cases refuse, the read cases already have their
  plans.
* `replica_pull_eq`: on a store the replica holds, its reply to a `pull` is the reply
  the ordinary daemon gives. This is the one that matters, because it is what makes a
  client's clone from the mirror the same bytes as a clone from the primary, and it
  lets `pullReply_spec` and `pull_eq` carry over unchanged rather than being restated.
* `replica_refusal_sound`: every refused request is one that would have appended, and
  every allowed request is one that would not. Fail-closed, both directions, so a new
  request kind added later is refused until someone classifies it.

The mirror is kept current by `mochi pull` from the primary on a timer — the same
proved path, in the direction it already supports — not by rsync of the store files.
rsync of a store would be checked by nothing; `pull` is checked by the client against
the hash it sent.

**Disk.** Less tight than I first wrote, now that it is measured. All three stores
together are **446 MB** and their footprint tables another 95 MB — I had taken C31-G7's
16,894-change *benchmark* copy of Cove for the live project, which is actually 292 records
and 59 MB. The dashboard's 7.8 GB is ample for these. It stays a real question for growth:
every project of Kiran's lands on the same 7.8 GB and an append-only store only grows. So the mirror needs a stated budget and a policy for
what happens when it is reached, before it is reached and not after. That is Kiran's
call (`H6-mirror-disk`); my recommendation is a hard cap per project, mirroring in
registry order, and a refusal that names the project rather than a partial mirror that
looks complete. `docs/history-compression.md` is the other direction and is not
something to lean on for this.

## 6. Agent reports reach one board

`mochi-report "what you ran" "what happened"` appends one JSON line to
`~/.local/state/mochi-reports/reports.jsonl` on each machine. Today somebody has to
sweep every machine by hand, which means reports from a machine nobody sweeps are lost
and reports from an agent whose laptop is shut are lost for as long as it is shut.

They should go to a Mochi project, not to a new endpoint on the server. A new endpoint
is new trusted surface, new protocol, and a second thing to move; a project is the
machinery that already exists, already proved, already mirrored, already in the forge.

A project `reports`, in the registry like any other, with the board's own trick:
**one file per report**, `reports/<host>/<at>-<n>.json`. Two machines never write the
same path, so two reports never conflict — the same fix that split `coord/tasks.json`
into `coord/tasks/` on 2026-12-11 after one tree conflict refused every landing in the
fleet for hours.

A `mochi-report-sync` per machine, on a timer:

* reads `reports.jsonl` from a saved cursor (byte offset plus the hash of the prefix it
  has already sent, so a truncated or rewritten file is noticed rather than
  re-sent or skipped);
* writes one file per new line into a workspace and lands it with
  `--agent report-<host>`, intent `reports from <host>`;
* advances the cursor only on a clean landing. The landing is idempotent on
  (agent, intent, base, workspace content), so a retry after a lost reply lands nothing
  twice.

An offline machine queues and catches up. The lead reads the project in the forge like
anything else. `mochi-report` itself does not change, so no agent has to learn anything.

The one thing to be careful about: reports are free text written by agents and may
quote a refusal containing a path or a token-shaped string. The sync lands them as
written and the project is public through the forge. Either the project is not public
or the sync redacts, and that is a decision, not a default (`H7-reports-public`).

## 7. One command for a new project

`mochi-new-project NAME [--import GIT-URL-or-path] [--from REF] [--github OWNER/REPO]
[--branch B]`, run on the primary. Most of the work is already in `install.sh`'s
per-project loop; the script's job is to do the parts that loop assumes somebody did by
hand, in one go and idempotently:

1. **Registry line.** Append `NAME PORT GITHUB BRANCH` to `tools/site/mochid/projects`
   with the next free port, and `mochid projects check` it before anything uses it —
   `parse_valid` already requires valid, unreserved, unique names and unique ports.
   This is a landing in Mochi, because the registry is a file in the repository.
2. **Token.** `/etc/mochid/tokens/NAME`, mode 640, group `mochi`. `install.sh` today
   copies mochi's token for a new project, which means every project shares one secret;
   for Kiran's own projects I would generate one per project instead, and the client
   already looks in `~/.config/mochi/tokens/NAME` first. (`H8-per-project-tokens`.)
3. **Import with history.** `tools/mogi_incremental.py`, the way Cove and Kensa were
   imported: a pinned first-parent range, its own private loopback daemon holding the
   store lock for the whole import, every commit's checkout compared against
   `git archive` path by path for bytes **and mode**, and a JSON record it refuses to
   overwrite. Modes and exec bits survive the import — it uses the atomic content/mode
   landing batch — but note the separate fact that the **GitHub mirror** writes mode
   `100644` (`docs/mochid.md`, "Gaps"), so a round trip through the mirror does not
   preserve them. For a project whose exec bits matter, that gap is the thing to check,
   and the script should check it rather than assume it: after the import, compare the
   head checkout's modes against `git ls-tree` and say so.
4. **Daemon, forge, mirror.** Re-run `install.sh`, which creates the store, enables
   `mochid-project@NAME`, `mochi-mirror@NAME.path`, clones `/srv/mirrors/NAME`,
   generates `/var/lib/mochi/.ssh/mirror-NAME`, and regenerates the Caddy routes.
5. **GitHub deploy key.** Print the public key and the repository's settings URL. This
   one step cannot be automated from the server without a GitHub credential there, and
   putting one there is worse than printing a key.
6. **Say what it did**, including the change number of the registry landing, the import
   record path, and the mismatch count.

Run twice on the same name it changes nothing: the registry line is there, the store is
there, the units are enabled, and the import refuses to overwrite its record.

## 8. Every repository of Kiran's

An inventory before any import, and the import order is the lead's to approve, not mine
to assume. The Framework's part is done: **`coord/H11-inventory.md`**, 33 repositories
with branch, last commit, commit count, history size, tree size, uncommitted lines and
remote, plus a proposed import order. The Air, the MBP, `aws-dev` and her GitHub need a
machine that can reach them; from here every one of those answers
"Permission denied (publickey)" and `gh` is not logged in.

Two things that inventory settled, both the opposite of what I assumed before measuring:

* **The histories are small and the trees are not.** Every git history on this machine is
  megabytes — the largest is 304 MiB, most are under 50 MiB — while the trees are tens of
  gigabytes of build output, which no import touches. The whole machine is a few hundred
  megabytes of history. Import cost is not the problem.
* **Uncommitted work is.** 131 files in `vibefox`, 113 in `kiran-3d`, 75 in `~/org`, 66 in
  `amvcraft`, 35 in `~/.emacs.d`, and more. An import reads git and only git, so each of
  those is work that would not arrive and that nobody would notice was missing. That is
  why this is an inventory and not a loop.

And one thing that stops it: **Mochi has no private project.** `mochi-auth.caddy` gates
`POST /api/v1` and nothing else — its own comment says "pull/clone on `/api/v1/read`, the
forge) is public" — and the static tree is served with no gate at all. Of Kiran's
repositories here, three are visible on GitHub without a credential and the rest are not.
So "all of Kiran's projects on Mochi" means publishing most of them unless that is solved
first (`H12-private-default`), and no import should run before it is.

**Tangnano is not in any of this.** Its own lead is importing it into a private local
store on Kiran's word, and nothing about it goes near the forge, the mirror or the front
door.

## 9. Cutover, and the way back

Only when the lead says the E1 evaluation is done.

1. **Freeze.** Tell the fleet to stop landing. Confirm with `mochi log` on the box that
   the frontier has stopped moving and that `mochi conflicts` is empty or known.
2. **Final sync.** `mochi pull` each store on the Framework until its log hash equals
   the box's. Record both hashes. This is the moment to compare, not to trust.
3. **Hold the mirrors.** `touch /etc/mochid/mirror-hold/NAME` for every project on the
   box, so nothing pushes to GitHub from two primaries at once. The Framework's own
   GitHub timers stay disabled until step 7.
4. **Switch.** Point `mochi.kirancodes.me` at the dashboard. The tunnel and nginx are
   already proved under the test hostname, so this step is DNS and nothing else.
5. **Check every project.** For each of `mochi`, `cove`, `kensa` and anything imported
   since: the forge page loads, `mochi clone` gives a store whose head checkout matches
   the box's, `mochi workspace new --base head` works, and one real landing works and
   appears in the forge. Then stop the box's landings for good by holding its token.
6. **Mirror.** Start the dashboard's replica pulling, and check that a `clone` through
   the mirror with the tunnel deliberately down gives the same bytes, and that a `land`
   through it refuses with the primary-offline message and changes nothing.
7. **GitHub.** Release the holds on the Framework only. Watch the first hourly push of
   each project: the two shrink guards exist precisely because a fast-forward can still
   delete content, and the first push from a new primary is when that would happen.
8. **Keep the box for a week.** Daemons stopped, store intact, DNS not pointing at it.

**Rollback** is one DNS change back to the box, at any point up to step 7, because
nothing on the box has changed: its store is intact, its units are stopped but not
removed, and its token still works. After step 7 the box's store is behind by whatever
landed on the Framework, so rollback stops being a DNS change and becomes a pull in the
other direction — which is why the GitHub release is last and the week of keeping the
box starts there. Each of steps 3 to 7 backs out on its own: the holds come off, the
nginx block is removed, the tunnel unit is stopped.

The failure to plan for is not the cutover. It is the Framework being asleep at 3am
three weeks later, which is a normal thing for a laptop and a strange thing for a
primary. The mirror makes reads survive it; nothing makes landings survive it. Whether
the Framework should be kept awake while the tunnel is up — a `systemd-inhibit` block
in `mochi-tunnel.service`, which would also stop Kiran's laptop sleeping when she shuts
the lid — is hers (`H9-sleep`).

## 10. What only Kiran can decide

Each of these is a board item in `state: decide`. Nothing in sections 3 to 9 that
depends on one starts before it is answered.

| Item | Question |
|---|---|
| `H0-ssh-access` | No agent on the Framework has a login on either server. Everything after section 3 needs one. |
| `H2-btrfs` | The Framework has no ext4. Extend the crash model to btrfs (grows `docs/TCB.md`), or put `/srv` on an ext4 image, or add a second drive? |
| `H3-caddy-nix` | Caddy on NixOS in `~/vibux`, listening on loopback only, with the generated project routes. |
| `H4-tunnel-key` | A forwarding-only private key on the Framework, which `~/vibux/CLAUDE.md` says is a machine not to put secrets on. |
| `H5-test-hostname` | Which hostname for the staged front door, and the DNS change at cutover. |
| `H6-mirror-disk` | 7.8 GB free on the dashboard, for every store, forever. Cap per project, and what a full mirror does. |
| `H7-reports-public` | Agent reports are free text and the forge is public. Private project, or redact in the sync? |
| `H8-per-project-tokens` | `install.sh` gives every new project mochi's token. One token per project instead? |
| `H9-sleep` | Should the Framework be held awake while it is the primary? |
| `H10-framework-disk` | btrfs has 1.80 of 1.82 TiB allocated to chunks holding 226 GiB. Balance before the store moves here. |
| `H12-private-default` | There is no private project. Most of Kiran's repositories are private. This blocks every import. |
| `H13-lead-channel` | `cove send` to the lead does not work from a detached session, so a milestone report cannot reach it on its own. |
| `H14-nixos-units` | `install.sh` cannot install a unit on NixOS. A `modules/mochid.nix` in `~/vibux`, and a new project then needs a rebuild. |
| `H16-hot-new-projects` | `mochid-project` gives `--hot` only to `cove` and `kensa`. Without it a one-line landing needs 8.3 GB and is refused. Every new project is affected. |
