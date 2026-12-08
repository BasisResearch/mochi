# The Cove link: a native protocol for remote sessions (design, for review)

Status: design only. The statements are in `spec/Mochi/Link/Spec.lean`. Each unproved one is a marked `sorry`, and this is the only file in Mochi where `sorry` is allowed. `tools/link_check.py` runs the statements on random schedules. Nothing is built until Kiran has reviewed this.

## 1. Goals

Today, cove-remote (`kitty/cove/remote`, Go) carries each session over its own ssh connection. It already has absolute byte offsets, a replay ring of 8 MiB and acknowledgements for input. The link replaces ssh for that traffic, and it does this:

1. **Roaming sessions.** A session is named by its session id, not by a connection. It survives Wi-Fi changes, the laptop sleeping and the link dropping, as mosh sessions do.
2. **One link per host.** Each host gets one link that carries many sessions. Every session has its own credit, so a slow viewer stalls only its own session.
3. **Exactly-once, in-order delivery across drops and reconnects, with a bounded buffer.** On reconnect, delivery resumes from the last acknowledged byte. If the bytes are gone, the receiver gets an explicit gap and nothing is skipped silently.
4. **A typed layer for AI agents** (Claude Code, opencode, Codex):
   - typed events in place of screen scraping;
   - a typed send that acknowledges *submission*, so a message never sits unsubmitted and never vanishes;
   - typed answers to permission prompts;
   - account and profile selection.
5. **One delivery core shared with `mochid`.** Every request carries an idempotency key, and a retry is answered from the record of the first attempt.
6. **No cryptography in our code.**

What the link does not try to do: replace Tailscale, run without a tailnet, or change Cove's local prediction (`predict.go` stays on the client).

## 2. Threat model and security

**Trusted computing base (TCB) for security:**
- WireGuard, as run by Tailscale (`tailscaled`);
- Tailscale's control plane, which hands out the peers' public keys;
- each host's OS, for the Unix sockets and for which users may use them.

**What the link does:**
- It listens only on the host's tailnet address.
- It authorizes each connection with Tailscale's LocalAPI `WhoIs`, which maps the peer address to a node and a user. The allowlist contains Kiran's user and the named Cove machines. These are identity checks only, with no cryptography.
- Within a host, the session daemons stay behind `0700` Unix sockets, as they are today.

**What it defends against:**
- Anyone off the tailnet cannot reach the port.
- A device on the tailnet that is not on the allowlist (a shared node, a guest) is refused by `WhoIs`.
- Frames that are replayed, duplicated or reordered are harmless by construction: their offsets make them idempotent, and this is proved in §6. That covers mistakes made by the network, not attacks: WireGuard already rejects replays at its own layer.

**What it does not defend against:**
- A compromised Tailscale control plane could hand out a rogue key. Enabling **Tailnet Lock**, where trusted nodes sign new nodes' keys, takes the control plane out of the TCB. I recommend it (open question 1).
- A compromised host.

**ssh** is used only to bootstrap (install or upgrade `cove-remote` on a host) and as a fallback (a host without Tailscale). In fallback the same frames travel over ssh stdio, as today.

### Should we run our own handshake with verified primitives?

No, for this tool. What exists today:
- **Lean-native verified cryptography.**
  - Microsoft's SymCrypt work verifies Rust ML-KEM and SHA-3 in Lean 4 through Aeneas. It is vendor-backed, current, and used in Windows ([MSR blog, 2026-07](https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/); [Aeneas](https://github.com/AeneasVerif/aeneas), ICFP 2022).
  - It does not cover X25519, ChaCha20-Poly1305 or BLAKE2s, which are the primitives Noise and WireGuard need.
  - The Lean output is a proof model. To run the code we would still call the Rust or C build through FFI.
  - hax ([Cryspen](https://hax.cryspen.com/manual/lean/quick_start/)) has a Lean backend, which the hax manual still calls experimental.
- **Verified primitives through C FFI.** [HACL\*/EverCrypt](https://github.com/hacl-star/hacl-star) (F\*, CCS 2017 and S&P 2020; ships in Firefox and Linux) has the whole Noise set. Its proofs are in F\*, so Lean adds nothing to them. [Noise\*](https://eprint.iacr.org/2022/607) (S&P 2022) produces verified Noise state machines in C, but I could not confirm that it is still maintained.
- **WireGuard's own analyses.**
  - The whole protocol has a computational proof ([Lipp, Blanchet, Bhargavan, CryptoVerif, EuroS&P 2019](https://hal.archives-ouvertes.fr/hal-02396640)) covering key secrecy, forward secrecy, KCI resistance, identity hiding and the cookie mechanism.
  - It also has a [Tamarin model](https://www.wireguard.com/formal-verification/).
  - I found no Lean proofs of Noise or WireGuard.

A Noise handshake over UDP that we put together ourselves would join verified primitives with glue that nobody has proved: nonces, replay windows, rekeying, timers, the FFI boundary, key distribution and NAT traversal. That glue is where real bugs come from. It would *grow* the TCB in exchange for a weaker overall argument than WireGuard's.

So Lean verification is better spent on our protocol's own logic, with the tailnet treated as an authenticated, confidential channel. We should revisit this only if the link must run without a tailnet, and then use Noise\* or HACL\* through FFI rather than a fresh composition.

## 3. Protocol

**Transport.** Version 1 runs one TCP connection per host pair over the tailnet, on one port. Tailscale addresses stay fixed when the underlying network changes, and WireGuard roams the endpoint.

TCP is not trusted for reliability. A connection can die at any time (sleep, NAT timeout, a host restart), and the session layer resumes on the next one. The Lean model assumes only a network that may drop, duplicate and reorder frames, so it also covers a UDP transport like mosh's SSP later (open question 3).

Keystrokes jump the queue: input and control frames are scheduled ahead of bulk output, and output frames are capped at `maxFrame` (16 KiB), which limits TCP head-of-line blocking.

**Layers.**
- **Link.**
  - `HELLO {host, incarnation, proto}`: once per connection.
  - `PING`/`PONG`: for liveness and the RTT that prediction uses.
- **Session.** Named by `session_id`, plus the host daemon's `incarnation`. If the daemon restarts, the incarnation changes and Cove sees an explicit restart.
- **Streams within a session:**
  - `in`: keystrokes and resizes, client to host. Reliable.
  - `out`: terminal output, host to client. Reliable while attached; see the modes below.
  - `ctl`: typed agent events and commands, both ways. Reliable.

**Frames.** Every frame is `[type u8][session u32][stream u8][len u32][payload]`:
- `DATA off bytes`: offsets are absolute in the stream, as cove-remote's `fInput`/`fOutput` are today.
- `ACK next`: "I have everything before `next`". Sent on every (re)connect, where it doubles as the resume request.
- `GAP lo`: "everything before `lo` is gone".
- `CREDIT n`: per-session window, in frames.
- `OPEN`/`CLOSE`/`ATTACH`/`DETACH`: a session's lifecycle. `ATTACH` carries `viewer|controller`, as cove-remote's protocol 3 does.

**Receiver rule** (`Rx.recvData`):
- It accepts a data frame only if the frame covers `next`, and it delivers only the bytes from `next` onward. This is what gives exactly-once delivery under duplication.
- It drops frames that start past `next` (go-back-N). Selective buffering would be an optimisation, and it would have to keep the same theorems.

**Sender rule:**
- The sender retains `[lo, hi)`.
- An ack frees the bytes below it.
- Retransmission is resending any retained range, on a timer or when an ack arrives on reconnect.

**Buffer modes** (`Mode`):
- **Reliable.** A full buffer blocks the writer:
  - `in` and `ctl` block the sender.
  - `out` stops reading the pty, which applies backpressure to the program, as a real terminal does.
- **Lossy.** A full buffer drops its oldest byte, and the receiver later gets `GAP`.
  - `out` switches to lossy only for a client that has been gone longer than a grace period (default: 30 s). A slept laptop then never stalls the agent; the client gets the newest 8 MiB plus "N bytes skipped", and Cove repaints from the screen state.
  - `ctl` is never lossy.

**Fairness.** One frame per turn, round-robin over the sessions that are ready (they have data and credit). A session whose viewer stopped reading has no credit, so it holds up nobody.

**Reconnect and sleep.**
1. The client redials with backoff and resends `HELLO`.
2. For each attached stream it sends `ACK next`.
3. The host resends from `next`, or sends `GAP lo` first if `next < lo`.

Sleep is simply the absence of steps, and resuming afterwards is the `progress` statement.

**Migration from cove-remote.** The daemon, the ring, the input offsets and the cove-dir mirror stay as they are. `bridge` (ssh stdio) becomes one of two carriers for the same frames, and the session header is the only new thing in a frame.

## 4. The agent layer

### Typed events

Each harness gets a host-side adapter that turns that harness's own mechanisms into typed events on `ctl`. The screen is never scraped. Sources, from the current docs (checked 2026-12):

| Event | Claude Code ([hooks](https://code.claude.com/docs/en/hooks)) | Codex ([app-server](https://learn.chatgpt.com/docs/app-server), hooks) | opencode ([server](https://opencode.ai/docs/server/)) |
|---|---|---|---|
| turn started / ended | `UserPromptSubmit` / `Stop`, `StopFailure{error}` | `turn/started`, `turn/completed` | `session.execution.started` / `succeeded` / `failed` |
| waiting for input | `Stop`; `Notification{idle_prompt}` | `thread/status/changed` → `idle` | `session.idle`, `session.status` |
| permission prompt + options | `PermissionRequest{tool_name, tool_input, permission_suggestions}`, answered by returning `allow`/`deny` | `item/*/requestApproval{availableDecisions}`, answered by the reply | `permission.asked`, answered with `POST …/permission/{id}/reply` (`once`/`always`/`reject`) |
| usage / limits | statusline JSON: `context_window.*`, `rate_limits.{five_hour,seven_day}`, `cost` | `account/rateLimits/updated`, `thread/tokenUsage/updated` | `session.usage.*`, `/api/experimental/usage/limits` |
| compaction | `PreCompact`, `PostCompact`, `SessionStart{source:compact}` | `contextCompaction` item, `PreCompact`/`PostCompact` hooks | `session.compaction.started` / `ended` |
| tool calls | `PreToolUse`, `PostToolUse`, `PostToolUseFailure` | `item/started` / `completed`, `PreToolUse`/`PostToolUse` hooks | `session.tool.*` |

Every event is `{session, seq, harness, kind, at, payload}` on the reliable `ctl` stream. That makes the board's view a replay of a log that has no gaps. Today's `cove-activity.sh` and the census's idle and limit detection become consumers of this log.

**Permission prompts.**
- They become typed cards on the board, each with its options.
- An answer is a `ctl` command keyed by the prompt's id. It uses the same idempotent core (§5), so it is applied at most once.
- For Claude Code, the options shown are `allow`/`deny` plus the rule suggestions, because the hook does not expose the dialog's own labels (open question 5).

### Typed send with a submission acknowledgement

**The bug today.** `cove-remote local-send` types text, waits for the daemon's ack that the *pty* received the bytes, pauses, and then types `\r`.

The ack only proves the bytes reached the pty. It says nothing about whether the harness submitted the text. The text can sit in the input box, for example when the `\r` lands during a paste or a modal, or it can be lost when the TUI redraws or another dialog opens.

**The fix: make the harness's submission the commit point.**
1. The Mac sends `SEND {msg_id, text}` on `ctl`.
2. The adapter records `msg_id → injected` in a durable table, then submits the text:
   - **Codex:** `turn/start`, or `turn/steer` mid-turn, on the app-server. The reply carries the turn id: that is the acknowledgement.
   - **opencode:** `POST /api/session/{id}/prompt`, which returns once the message is queued, plus `session.inbox.delivered`.
   - **Claude Code:** no API submits into a running TUI. The adapter types the text into the pty. Claude Code's inbox socket delivers a peer message, not a user prompt, and the docs say channels are not acknowledged.
3. For Claude Code, the commit point is the `UserPromptSubmit` hook:
   - The hook asks the adapter: "is this prompt `msg_id`, and is it still live?"
   - The adapter atomically marks the message `submitted` and allows the prompt.
   - If the message already timed out as `failed`, the hook **blocks** it, so a late `\r` can never act on text Cove has already reported as failed.
   - A hook that cannot reach the adapter allows the prompt, so a person typing at the terminal is never blocked (open question 6).
4. After a timeout with no submission, the adapter:
   - marks the message `failed{unsubmitted}`;
   - clears the input box (best effort; the hook's block is what guarantees it);
   - reports. Cove then shows "not sent: retry?" rather than nothing.

Every message ends as exactly one of `submitted{turn}` or `failed{reason}`. The statements in Spec §3:
- `submitted_sound`;
- `failed_sound` (failed is final: the message is never accepted, now or later);
- `accepted_nodup` (retries never submit twice);
- `no_vanish`.

The checker shows each one is needed. Without the hook's block, `failed_sound` breaks. With an adapter table that does not survive restarts, `accepted_nodup` breaks. Without the timeout, `no_vanish` breaks.

**Matching a hook's prompt to a `msg_id`** is by exact text, first in first out among equal texts. It is trusted, not proved: the model abstracts it away (open question 6).

### Accounts and profiles

A session is launched with a profile, and the profile is part of its `OPEN`:
- Claude Code: `CLAUDE_CONFIG_DIR` (documented for running several accounts side by side), or `CLAUDE_CODE_OAUTH_TOKEN`.
- Codex: `CODEX_HOME`, plus `--profile`.
- opencode: a `--standalone` server per profile.

**Switching** (for example when a usage-limit event arrives) means ending the harness and resuming the same conversation under the new profile. For Claude Code that is `claude --resume <id>`; the id comes from `SessionStart`, as `cove-hello.sh` records it today. Switching is a typed `ctl` command, so the census's "wake on limit" becomes "switch profile, then send" with an acknowledgement.

Credentials never cross the link: profiles live on each host.

## 5. Sharing the delivery core with `mochid`

There are two layers, and the second is already proved once in Mochi:

1. **Transport:** exactly-once, in order, over a lossy network (Spec §1). This covers a connection's lifetime and any number of reconnects, but not a process restart: the buffers are in memory.
2. **Effects:** a request carries an idempotency key, and the server records the key *with* its effect, atomically and durably. A retry is answered from that record (Spec §4, `Idem.handle_twice`, proved).
   - **`mochid`:** `Remote.land_twice` is this, with the store as the record. Its key is the agent, the intent, the base and the workspace, and its durability is the proved durable log (`Remote.acked_survives`).
   - **The adapter:** the `msg_id` table is the same pattern, and it should live in the same kind of durable log rather than a new one.

So `mochi land --remote` can ride the link as a `ctl` request. If the reply is lost, the client retries on the next connection exactly as it retries HTTP today, with the same guarantee. The obligation left is to connect `land_twice` to `Idem.Lawful`: show that the store with its `priorLanding` is a lawful instance.

## 6. What is proved, what is checked, what is trusted

**Proved now:**
- `Idem.handle_twice`.
- `Remote.land_twice`, `Remote.acked_survives` (existing).

**Stated, with `sorry`, and brute-forced** (`python3 tools/link_check.py all`: the good model passes 20,000 random schedules of 120 steps; eight broken designs are each rejected). Each statement holds whatever the drops, duplicates, reorders and reconnects:

| Statement | What it says |
|---|---|
| `reliable_exact` | the receiver's output is exactly the written bytes, up to `next`, once each, in order |
| `delivered_agrees` | every offset below `next` is either the written byte or inside an explicit gap over bytes the sender dropped |
| `reliable_no_gap` | a reliable stream never gaps |
| `ack_sound` | acks never run ahead of delivery |
| `buffer_bounded` | the retained buffer stays within its capacity |
| `out_monotone` | nothing delivered is ever taken back |
| `progress` | once the adversary stops, protocol steps alone deliver everything and free the buffer |
| `rr_wait` | a session that stays ready is served within `n` turns |
| `credit_bounded` | a session's frames in flight stay within its window |
| `submitted_sound`, `failed_sound`, `accepted_nodup`, `no_vanish` | the send statements of §4 |

**Broken designs the checker rejects:**
- `no-dedup`: re-delivers the overlap of a retransmitted frame.
- `jump-ahead`: accepts a frame past `next`, skipping the hole.
- `ack-on-receipt`: acks what it saw rather than what it delivered.
- `silent-gap`: skips to a gap's offset without telling the application.
- `rr-stuck`: the round-robin pointer stays on the session it served.
- `no-hook-block`: the hook lets through a message that already failed.
- `volatile-table`: the adapter's table does not survive a restart.
- `no-timeout`: the adapter never gives up on typed text.

**Trusted (proposed; `docs/TCB.md` grows only with the lead's agreement):**
- Tailscale/WireGuard, the control plane (or Tailnet Lock), and the host OS.
- TCP, but only as a carrier: the model does not depend on its reliability.
- The harnesses' hooks and APIs doing what their docs say.
- Prompt-to-`msg_id` matching.
- The Go implementation of the frame codec and the pty side until it is checked against the model. The plan is to write the state machine in Lean and test the Go against it, as `impl_check` does for Mochi.

**Not modelled:**
- Timing: timers, the grace period, real-time bounds on `progress`.
- A client restart, which loses `Rx`. It reattaches fresh and gets the replay ring.
- A host daemon restart, which loses `Tx`. It shows up as a new incarnation, plus a gap.

## 7. Open questions for Kiran

1. **Tailnet Lock.** Turn it on? Without it, Tailscale's control plane is in the TCB.
2. **Implementation language.** Is the link daemon a Lean program (proofs over the real code, as with `mochid`), or Go (cove-remote today) checked against a Lean model? My proposal: the state machine in Lean, compiled and used through FFI, or ported to Go and differentially tested.
3. **UDP later?** TCP over the tailnet is simplest. A mosh-like UDP carrier would avoid head-of-line blocking on lossy Wi-Fi, and the model already allows it. Is it worth the extra work after version 1?
4. **The lossy grace period for terminal output.** Are 30 s and 8 MiB right? Should agents' `out` streams ever be lossy, given that `ctl` already carries what matters?
5. **Permission answering from the board.** Claude Code's hook can only return allow or deny (plus rules), not the dialog's own labels. Is that enough, or should Cove still show the real dialog?
6. **The hook-as-commit-point design blocks late submissions.**
   - Kiran typing the same text by hand in the terminal must never be blocked. My proposal is that only prompts matched to a live `msg_id` are ever blocked. Agreed?
   - When the hook cannot reach the adapter, it allows the prompt. Agreed?
7. **Profiles.** Should account switching on a usage limit be automatic (the census decides), or always need a click?
8. **Order of work.** My proposal:
   1. prove §1 and §3 (proofs only);
   2. write the Claude Code adapter (hook commit point, typed events) over the current ssh carrier, which fixes the vanishing messages first;
   3. the tailnet carrier and the multiplexed link;
   4. `mochid` over the link.
