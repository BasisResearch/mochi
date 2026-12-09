# The Cove link: a native protocol for remote sessions

**Status.** This is revision 2. Kiran reviewed revision 1 (board item D2, change 80) on 2026-12-08. Her answers, and what they changed:

- **Timers, the grace period and real-time bounds** are now in the model.
- **Client crashes and restarts, and host daemon restarts**, are now in the model.
- **Tailnet Lock: on.**
- **Everything in Lean, no Go.** §7 lists what stays outside Lean and why.
- **UDP from the start.** It is not added to a TCP design later.
- **Lifecycle questions.** Her questions about hibernation, sleep, resuming sessions, a killed session and starting a terminal herself are answered in §5.
- **Accepted as proposed:**
  - the hooks;
  - automatic account switching;
  - the grace period;
  - the order of work.

The statements are in `spec/Mochi/Link/Spec.lean`, and since L1 every one of them is proved (definitions in `Defs.lean`; proofs in `Send.lean`, `Life.lean`, `Stream.lean`, `Timed.lean`; standard axioms only). `tools/link_check.py` still runs the statements on random schedules, as the regression check for changes to the model.

## 1. Goals

1. **Roaming sessions.** A session is named by its id, not by a connection. It survives a change of network, the laptop sleeping, the host hibernating, Cove restarting and the host daemon restarting.
2. **One link per host pair.** It is a single UDP flow that carries many sessions, each with its own credit and round-robin turns. A slow viewer stalls only its own session.
3. **Exactly-once, in-order delivery** across drops, duplicates, reorders, delays and restarts, with a bounded buffer and a real-time bound once the network is good. When bytes really are gone, the receiver gets an explicit gap, never a silent skip.
4. **A typed layer for AI agents:**
   - events in place of screen scraping;
   - a send that acknowledges *submission*;
   - typed answers to permission prompts;
   - automatic account switching.
5. **One delivery core shared with `mochid`.** A request carries an idempotency key, and the server records the key together with its effect.
6. **No cryptography in our code**, and **no Go**: the link is written in Lean.

## 2. Threat model and security

The trusted computing base (TCB) for security:
- WireGuard, run by Tailscale;
- the OS on each host;
- Tailscale's control plane, but only for the first enrolment of each node, because **Tailnet Lock is on**. With Tailnet Lock, a node's key counts only once a trusted node has signed it, so the control plane cannot introduce a rogue peer. Turning it on is a one-time step on Kiran's devices (board item L5).

How the link protects itself:
- It binds only to the host's tailnet address.
- It authorizes each new peer address with `tailscale whois --json`, then caches the answer. The address must belong to Kiran's user and to a node on the allowlist.
- On the host, clients reach the daemon through `0700` Unix sockets, and the daemon checks the peer's uid.

Frames that are replayed, duplicated or reordered are harmless by construction: offsets make them idempotent, and the model proves this. That protects against the network's own mistakes. Against an attacker, the protection is WireGuard, which rejects replayed packets before they reach us.

ssh is used only to bootstrap (installing or upgrading `cove-link` on a host) and as a fallback for a host without Tailscale. In fallback the same frames travel over ssh's stdio.

**Should we write our own handshake?** No. It would mean doing cryptography in our own code, and the research behind revision 1 still holds:
- **Lean-native verified cryptography** covers ML-KEM and SHA-3 (SymCrypt via Aeneas; [MSR, 2026](https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/)). It does not cover the X25519, ChaCha20-Poly1305 and BLAKE2s that a Noise handshake needs.
- **HACL\* and Noise\*** are verified in F\*, not Lean.
- **WireGuard** has a computational proof of the whole protocol ([Lipp, Blanchet, Bhargavan, EuroS&P 2019](https://hal.archives-ouvertes.fr/hal-02396640)).

A Noise handshake we put together ourselves would grow the TCB and come with a weaker argument than WireGuard's.

## 3. Protocol

**Carrier.** UDP, one socket per daemon, on the tailnet.
- **Size.** A datagram carries at most 1200 bytes of frames, inside Tailscale's 1280-byte MTU. Several small frames are packed into one datagram.
- **Header.** Every datagram starts with `[link id u64][seq u32]`. The link id is random and fixed by `HELLO`.
- **Roaming.** Over the tailnet the addresses rarely change, but the host always replies to the newest authorized source address for the link, so roaming needs no extra work.
- **Congestion.** An AIMD (additive increase, multiplicative decrease) window over the whole link, plus pacing. It only delays turns and never changes what is delivered, so no statement depends on it.
- **No TCP.** The ssh fallback carries the same frames over a byte stream.
- **What the model assumes.** That datagrams may be dropped, duplicated, reordered or delayed, which is exactly what UDP does.

**Layers.**
- **Link.** `HELLO {host, daemon incarnation, client incarnation}`. `PING` and `PONG` give the RTT that local echo prediction uses.
- **Session.** Named by its id in the host's durable session table (§5).
- **Streams.** Each session has three:
  - `in`: keystrokes and resizes. Reliable.
  - `ctl`: typed agent events and commands. Reliable, with the host-to-client direction kept on disk (below).
  - `out`: terminal output. Graced.

**Frames.**
- `DATA lo off bytes`: bytes at absolute offset `off`. It also says "nothing before `lo` is buffered any more", so a receiver behind `lo` learns of the gap from the same frame that brings the next bytes.
- `ACK inc next`: client incarnation `inc` holds every byte before `next`. The same frame acts as a keepalive and, on reconnect, as the resume request.
- `CREDIT n`: grants the sender `n` more frames for a session.
- `OPEN`, `CLOSE`, `ATTACH`, `DETACH`, `RESTART`: the session lifecycle.

**Sender.**
- **The ring.** The sender keeps a ring of the last `cap` bytes (8 MiB for `out`).
- **Files.** The ring is a file, so it survives a crash of the daemon process. A daemon restart therefore loses only volatile state:
  - which incarnation is acking;
  - the last ack;
  - the timers.
- **Acks don't shrink the ring.** They say which bytes the sender may trim once the ring is full. That way a fresh attach can still replay the ring's history.
- **When the ring is full and its oldest byte is unacked:**
  - a reliable stream blocks its writer. The daemon stops reading the pty, so the program is held back the way a real terminal holds it back.
  - a graced stream drops the oldest byte, but only once the client has been silent for `grace` (30 s). The client later sees that drop as an explicit gap.

**Receiver.**
1. It first skips to `lo`, delivering a `gap` event if it had to skip.
2. It takes bytes only if they cover `next`.
3. It drops duplicates.

Datagrams that belong to one retransmission are reassembled in the credit window before step 2. In the model, such a burst is one frame. Proving that the reassembly code refines that frame is part of the implementation work (L3).

**Time.**
- **The two timers.** The sender's retransmit timer and the client's ack timer both fire at least every `rto`. The model uses a fixed `rto`, so in the implementation that bound is the cap on the RTO it adapts from measured RTT (1 s). The ack timer doubles as the keepalive.
- **The clocks count sleep:** `CLOCK_BOOTTIME` on Linux and `mach_continuous_time` on macOS. A sleep or a hibernation then shows up as time passing with nothing running, which is the model's `freeze` step.
- **After a freeze**, both timers are overdue, so they fire at once.
- **Statements proved about time** (§8 lists them all):
  - `latency`: once the network delivers within `d`, everything written before is delivered after `2·(rto + d)`.
  - `good_no_loss`: a client that keeps acking never loses output.
  - `no_stall`: a sleeping client never stalls an agent's program for longer than `grace`.

**The `ctl` stream, host to client.** It is an append-only event log on disk on the host, so its retention is disk space, not memory.
- After a week, or past 64 MiB, the log is rotated behind a snapshot of each session's current state: status, the open permission prompts, the usage.
- A client that comes back after a rotation gets a gap, then the snapshot.
- An agent's hooks therefore never block on a Mac that has been asleep for days.

**Scheduling.**
- **Priority.** `in` and `ctl` frames go before `out`.
- **Fairness.** Ready sessions (those with data and credit) take turns round-robin.
- **A session without credit is not ready**, so a viewer that stopped reading holds up nobody.

## 4. The agent layer

**Typed events.** Each harness gets an adapter on the host. It turns that harness's mechanisms into `{session, seq, harness, kind, at, payload}` events on `ctl`, with no screen scraping. The sources:

| Event | Claude Code (hooks) | Codex (app-server) | opencode (server) |
|---|---|---|---|
| turn started / ended | `UserPromptSubmit` / `Stop`, `StopFailure` | `turn/started`, `turn/completed` | `session.execution.*` |
| waiting for input | `Stop`, `Notification{idle_prompt}` | `thread/status/changed` | `session.idle` |
| permission prompt | `PermissionRequest`, answered `allow`/`deny` | `item/*/requestApproval`, `availableDecisions` | `permission.asked`, answered by `…/reply` |
| usage / limits | statusline `context_window`, `rate_limits` | `account/rateLimits/updated` | `session.usage.*` |
| compaction | `PreCompact`, `PostCompact` | `contextCompaction` item | `session.compaction.*` |
| tool calls | `PreToolUse`, `PostToolUse` | `item/*` | `session.tool.*` |

Kiran accepted the hooks as proposed. A hook is one line in the harness's configuration, `cove-link hook <event>`, which reads the hook's JSON from stdin.

**Typed send with a submission acknowledgement.** The Mac sends `SEND {msg_id, text}`. The adapter records `injected` in a table on disk, then submits the text:
- **Codex:** `turn/start`, or `turn/steer` during a turn. The reply is the acknowledgement.
- **opencode:** `POST /api/session/{id}/prompt`.
- **Claude Code:** the adapter types the text into the pty. Here the commit point is the `UserPromptSubmit` hook (`cove-link hook UserPromptSubmit`), which works like this:
  1. It takes the lock on the table.
  2. It matches the prompt to a `msg_id`.
  3. If the message is still `injected`, it writes `submitted`, fsyncs, and lets the prompt through.
  4. If the message is `failed`, it blocks the prompt.
  5. A prompt that matches no live `msg_id`, such as text Kiran typed herself, is always let through.

  The fsync before the hook answers is what makes `submitted` survive a host crash.

  Built in L2: `spec/CoveLink.lean` runs the pure table functions of `Mochi.Link.Adapter` under the table's lock. Their lemmas (`deliver_step`, `hook_step`, `expire_step`) show each function is the matching step of the model in `Spec` §3. `tools/cove_link_test.sh` tests the program end to end.

On timeout, the adapter marks the message `failed{unsubmitted}`, clears the input box, and reports. Every message therefore ends as exactly one of `submitted` or `failed`, and a failed message is never acted on later. A host crash loses the input box but not the table.

**Harness versions: no adapter is pinned to one** (Kiran's rule). Claude Code, Codex and opencode change their hooks, app-server methods and event fields often. Each adapter is split in two:
- **The typed core, in Lean and proved:** the state machine over typed events. This covers the message table, the commit point and the exactly-once statement. It never sees JSON.
- **The mapping from JSON to events, outside the proofs.** All tolerance for version changes lives here.

The mapping follows three rules:
1. **It parses defensively.** An event name it does not know becomes kind `unknown`, with the raw name and payload kept. A field it does not know is passed through in the raw payload. A missing or ill-typed field the core does not need is ignored. Nothing in a harness's output is fatal: a hook always answers, and an unparseable input is recorded as `unknown` and let through. The only case that blocks a prompt is the one the core decides, a `failed` message.
2. **It probes at session start.** It records the harness's version and the shape it speaks:
   - Claude Code: `claude --version`, plus whether the hook payload carries the fields the commit point needs (`prompt`);
   - Codex: `codex --version`, and the app-server's `initialize` reply, including whether `turn/start` and `turn/steer` exist;
   - opencode: the server's version and its routes.

   If the typed path does not match, the session falls back to the plain pty path: typing into the terminal and reading the screen, which is what Cove does today. The fallback is reported as a `ctl` event, `adapter/degraded {harness, version, reason}`, which shows on the board. It is never a failure. On that path a send's status is `typed` rather than `submitted`: the text was typed, but nothing confirmed that the harness took it. The exactly-once statement covers only the typed path, and the board says which path each session is on.
3. **A contract test per harness runs against the installed version.** Each one is run by `tools/adapter_contract.sh <harness>`. It starts the real harness in a scratch directory and checks the things the core depends on:
   - the events it relies on arrive with the fields it reads;
   - a typed send is acknowledged;
   - a blocked prompt stays blocked.

   It runs on every harness upgrade, including automatic upgrades; the census triggers it when the version reported at session start changes. It also runs before an adapter change lands. A break then shows up as a failed test and a `decide` item on the board, not as a stuck agent.

**Automatic account switching** (accepted). Each session runs under a profile:
- Claude Code: `CLAUDE_CONFIG_DIR`;
- Codex: `CODEX_HOME`;
- opencode: a separate server.

When a usage-limit event arrives (`StopFailure{rate_limit}` or `rate_limits`), the census:
1. picks the next profile that has allowance left;
2. restarts the session under that profile, resuming the conversation;
3. sends "continue" through the typed send, which is acknowledged.

Each switch appears as a `ctl` event and on the board. Credentials never cross the link.

## 5. Session lifecycle (Kiran's cases)

The host keeps a durable table of sessions. Each row holds:
- the id;
- the command and cwd;
- the harness and the conversation id, taken from `SessionStart`;
- the profile;
- `run`, the count of program starts;
- `life`: `running`, `exited` or `stopped`;
- `auto`.

A session keeps its id and its stream offsets for its whole life. A restart is a new `run` whose output continues on the same `out` stream after a "restarted" marker, so the scrollback stays in one piece. The Lean statements are in `Spec` §5.

**The Mac sleeps.**
- Nothing on the host stops. After `grace`, the host stops holding programs back: the `out` streams begin dropping their oldest unread bytes, and `ctl` keeps writing to disk.
- On wake:
  1. The client's timers fire.
  2. It sends `ACK inc next` for each stream.
  3. It receives the rest, or a gap followed by the newest output.
- Cove repaints from the ring.

**The host hibernates** (an AWS hibernate, or the MBP sleeping).
- Processes are frozen and come back as they were. In the model this is `freeze`: time passes and nothing runs.
- On resume:
  1. Tailscale reconnects.
  2. The daemon's overdue timers fire.
  3. The streams resume.
- No lifecycle step happens and nothing restarts.

**The host stops or reboots** (an AWS stop/start, a reboot, a power loss). The programs are gone.
- At boot, every session that was running becomes `stopped`.
- Sessions with `auto` set (agents, by default) restart as a new run:
  - Claude Code: `claude --resume <conversation id>`;
  - Codex: `codex resume <id>`;
  - opencode: `opencode --session <id>`;
  - shells: a fresh shell in the same cwd.
- The rings are files, so the scrollback from before the reboot survives up to the last page writeback. Whatever was lost shows up as a gap.

**The program is killed** (`pkill`) or exits while the host is up.
- The session becomes `exited`, and Cove shows its termling as stopped, with a Restart button. `cove restart <session>` on the host does the same.
- Restart resumes the conversation, as above.
- Whether a kill should also restart automatically is a new question for Kiran (board item D5). My proposal is no, because a kill is usually deliberate.

**Cove crashes or restarts on the Mac.**
1. The new client is a new incarnation.
2. It lists the host's sessions over the link and reattaches each one.
3. Each session replays from its ring.

The statements cover this case. The new client sees an explicit gap over whatever only the old client had, then exact bytes.

**The host daemon crashes or is upgraded.**
- The pty holders and the rings survive. Each session's pty is held by its own small process, `cove-link hold`, and the ring is a file.
- The new daemon reattaches to the holders and resumes every stream. The model proves nothing is lost.

**Kiran starts a terminal herself.** Two cases:
- **In a shell she opened on the host:**
  - `cove new [cmd]` starts a session in the table. The board picks it up and shows a termling for it, which counts as adoption.
  - `cove attach <session>` opens any existing session as a viewer.
  - Without `cove new`, a plain `claude` in a plain shell is not under Cove, so Cove cannot type into it. If its hooks find no `COVE_SESSION`, they still report events, as read-only events for an unknown session.
- **Inside a Cove shell termling:** starting `claude`, `codex` or `opencode` turns that same session into an agent session. Its `SessionStart` arrives with `COVE_SESSION`, and the session keeps its id.

## 6. The shared core with `mochid`

Exactly-once delivery covers a connection's whole life, including reconnects and daemon restarts. Effects take one more step: the server records the request's key with its effect, atomically and durably. That step is `Idem.handle_twice`, which is proved. Two things are instances of it:
- **`mochid`'s landing.** `Remote.land_twice` is the instance, with the store as the record.
- **The adapter's message table.** Its durability uses the same proved log (`acked_survives`).

`mochi land --remote` can then travel as a `ctl` request (L4).

## 7. Everything in Lean: what stays outside, and why

The whole link is a single Lean program, `cove-link`, with these subcommands:

| Subcommand | Role |
|---|---|
| `daemon` | the per-host daemon |
| `hold` | the pty holder, one per session |
| `attach` | the client that a termling runs inside kitty; replaces `cove-remote attach` |
| `hook` | the harness hooks |
| `new`, `restart`, `attach`, `ls` | the commands Kiran uses on the host |

The protocol's state machines are the Lean definitions that the statements are about. Echo prediction moves from `predict.go` to Lean.

Lean's runtime already provides UDP, timers, signals and processes, through libuv (`Std.Internal.UV`, Lean 4.34). That API is marked internal, so the link wraps it in a single module.

Outside Lean:
1. **A small C shim** for the system calls Lean does not expose. It is trusted and goes in `docs/TCB.md`, once the lead agrees (board item D6). It covers:
   - creating a pty: `posix_openpt`, `setsid`, `TIOCSCTTY` and `TIOCSWINSZ`;
   - raw terminal mode for `attach`;
   - Unix sockets with peer uid checks;
   - sleep-counting clocks.
   It reuses `mochi_fs.c` for `flock` and `fsync`.
2. **Tailscale and the OS.**
3. **The harnesses:** Claude Code, Codex and opencode.
4. **Cove's renderer**, meaning the Godot app and kitty. Cove itself is unchanged. On the Mac, it runs `cove-link attach` in a termling where it runs `cove-remote attach` today.

Nothing else needs to stay outside. Go leaves entirely once version 1 replaces `cove-remote`.

## 8. What is proved, checked and trusted

**Proved** (L1), with standard axioms only (`lake build MochiLinkSpec`, `#print axioms`):
- **Stream:**
  - `reliable_exact`, `delivered_agrees`, `reliable_no_loss`;
  - `lost_after_grace`, `no_stall`;
  - `ack_sound`, `buffer_bounded`, `out_monotone`, `timers_bounded`;
  - `latency`, `good_no_loss`, `good_live`.
- **Mux:** `rr_wait`, `credit_bounded`.
- **Send:** `submitted_sound`, `failed_sound`, `accepted_nodup`, `no_vanish`.
- **Lifecycle:** `ids_unique`, `reboot_resumes`.
- **Shared core:** `Idem.handle_twice`.
- **Already in Mochi:** `Remote.land_twice` and `acked_survives`.

How the proofs work:
- **Safety** follows from a single inductive invariant (`SInv`). It says every offset below the sender's `lo`, and below the `lo` carried by any data frame on the wire, is *gone*: it was dropped, delivered to this incarnation, or had by an earlier one.
- **`latency`** uses a three-phase invariant (`Lat`):
  - the receiver already has everything; or
  - the sender knows the current incarnation and its retransmission is due in time; or
  - the current incarnation's ack is on its way in time.
- **`good_no_loss`** uses `Hear`: after the first ack of a good period, the next one always arrives within `rto + d`.

**Checked by brute force:** `python3 tools/link_check.py all` runs every statement on random schedules, with good periods interleaved. The good model passes 5,000 schedules of 80 steps for each of three seeds, and each of the fourteen broken designs is rejected. Before the proofs, this check found one mistake in the first draft of `latency`: at the exact deadline instant the urgent retransmit has not yet run, so the bound has to be strict (`<`).

**Trusted:**
- Tailscale/WireGuard with Tailnet Lock;
- the OS, including that a file's writes survive a process crash;
- the C shim;
- Lean's runtime and libuv;
- the harnesses' hooks and APIs. They are not trusted to keep their shape: the JSON mapping tolerates changes, the probe falls back to the pty path, and the contract tests (§4) catch a break;
- matching a prompt to its `msg_id`, by exact text, first in first out.

**Not modelled:**
- congestion control: it delays turns only;
- reassembly of a burst: its refinement is an L3 obligation.
