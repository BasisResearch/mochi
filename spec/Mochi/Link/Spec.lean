/-!
# The Cove link: statements (design stage, for Kiran's review)

`docs/link-protocol.md` is the design; this file is what it promises, stated
before anything is built. **Every `sorry` here is an open obligation of the
design, and this is the only file where one is allowed.** Nothing imports it:
it is its own library (`lake build MochiLinkSpec`), so no shipped binary
links a `sorry`. `tools/link_check.py` runs each statement on random
schedules (and must fail on the broken variants it lists).

Core Lean only; no Mochi imports.

Sections:
1. **Stream.** One direction of one session: a sender's byte log with a
   bounded retained buffer, a receiver, and a wire the adversary controls
   (drop, duplicate, reorder; a reconnect or a roam is just "the wire lost
   everything"; sleep is "no steps"). Exactly-once in-order delivery, acks
   never run ahead of delivery, explicit gaps in lossy mode, bounded buffer,
   progress once the adversary stops.
2. **Mux.** Many sessions on one link: per-session credit and round-robin
   scheduling. Bounded waiting.
3. **Send.** The agent layer's typed send: every message ends as `submitted`
   (the harness accepted it, exactly once) or `failed` (it never will be),
   never silently lost.
4. **Idem.** The delivery core shared with `mochid`: a request handled twice
   is handled once (`Remote.land_twice` is the store's instance).
-/

namespace Mochi.Link

/-- Reflexive-transitive closure (core Lean has no `ReflTransGen` we rely on). -/
inductive Star {σ : Type} (r : σ → σ → Prop) : σ → σ → Prop
  | refl (s : σ) : Star r s s
  | step {s t u : σ} : r s t → Star r t u → Star r s u

/-! ## 1. One stream -/

/-- `reliable`: the sender's buffer never drops unacked bytes; a full buffer
blocks the writer (backpressure on the program: the daemon stops reading the
pty). `lossy`: a full buffer drops its oldest byte, and the receiver is told
(`Ev.gap`). Agent control streams are `reliable`; a terminal's output is
`reliable` while a viewer is attached and may be `lossy` for one that slept
past the buffer (the design doc says when). -/
inductive Mode | reliable | lossy
  deriving DecidableEq, Repr

/-- What the receiving application sees: bytes, or "`n` bytes are gone". -/
inductive Ev (α : Type) | data (a : α) | gap (n : Nat)
  deriving DecidableEq, Repr

/-- Frames on the wire. Offsets are absolute positions in the sender's log
(as in cove-remote's `fInput`/`fOutput` today). `ack n`: "I have every byte
before `n`"; sent on every (re)connect it is the resume request. `gap l`:
"bytes before `l` are no longer buffered". -/
inductive Frame (α : Type)
  | data (off : Nat) (bs : List α)
  | ack (n : Nat)
  | gap (lo : Nat)
  deriving DecidableEq, Repr

structure Tx (α : Type) where
  /-- Everything the application wrote. Ghost: the implementation keeps only
  `written.drop lo`, the retained buffer. -/
  written : List α := []
  /-- Oldest retained offset. -/
  lo : Nat := 0
  /-- Highest ack received. -/
  acked : Nat := 0
  /-- Ghost: offsets dropped from a full lossy buffer. -/
  lost : List Nat := []
  deriving Repr

def Tx.hi {α} (t : Tx α) : Nat := t.written.length

structure Rx (α : Type) where
  /-- Next offset the receiver wants. -/
  next : Nat := 0
  out : List (Ev α) := []
  deriving Repr

structure Stream (α : Type) where
  mode : Mode
  cap : Nat
  tx : Tx α := {}
  rx : Rx α := {}
  /-- Frames in flight, both directions. -/
  wire : List (Frame α) := []
  deriving Repr

def Stream.init {α} (mode : Mode) (cap : Nat) : Stream α := { mode, cap }

/-- A write: accepted, or `none` (the writer blocks) when a reliable buffer is full. -/
def Tx.write {α} (mode : Mode) (cap : Nat) (t : Tx α) (a : α) : Option (Tx α) :=
  if t.hi - t.lo < cap then some { t with written := t.written ++ [a] }
  else match mode with
    | .reliable => none
    | .lossy => some { t with written := t.written ++ [a], lo := t.lo + 1, lost := t.lost ++ [t.lo] }

/-- Data is taken only if it covers `next`; the part before `next` is a
duplicate and is skipped, so nothing is delivered twice. A frame past `next`
is dropped (go-back-N; selective buffering is an optimisation that must keep
these statements). -/
def Rx.recvData {α} (r : Rx α) (off : Nat) (bs : List α) : Rx α :=
  if off ≤ r.next ∧ r.next < off + bs.length then
    { next := off + bs.length, out := r.out ++ (bs.drop (r.next - off)).map Ev.data }
  else r

def Rx.recvGap {α} (r : Rx α) (l : Nat) : Rx α :=
  if r.next < l then { next := l, out := r.out ++ [Ev.gap (l - r.next)] } else r

/-- An ack frees the buffer below it. An ack beyond what was written is ignored. -/
def Tx.recvAck {α} (t : Tx α) (n : Nat) : Tx α :=
  if n ≤ t.hi then { t with acked := max t.acked n, lo := max t.lo n } else t

def Stream.recv {α} (s : Stream α) : Frame α → Stream α
  | .data off bs => { s with rx := s.rx.recvData off bs }
  | .ack n => { s with tx := s.tx.recvAck n }
  | .gap l => { s with rx := s.rx.recvGap l }

/-- Protocol steps: what the endpoints do. Retransmission is any `send` of
retained bytes; the sender may send anything it still holds, any number of times. -/
inductive Proto {α} (s : Stream α) : Stream α → Prop
  | send (off len : Nat) (h1 : s.tx.lo ≤ off) (h2 : off + len ≤ s.tx.hi) :
      Proto s { s with wire := s.wire ++ [.data off ((s.tx.written.drop off).take len)] }
  | sendGap : Proto s { s with wire := s.wire ++ [.gap s.tx.lo] }
  | sendAck : Proto s { s with wire := s.wire ++ [.ack s.rx.next] }
  | deliver (i : Nat) (h : i < s.wire.length) :
      Proto s { s.recv (s.wire[i]'h) with wire := s.wire.eraseIdx i }

/-- The adversary: the network, reconnects, roaming, a sleeping laptop. -/
inductive Net {α} (s : Stream α) : Stream α → Prop
  | drop (i : Nat) (h : i < s.wire.length) : Net s { s with wire := s.wire.eraseIdx i }
  | dup (i : Nat) (h : i < s.wire.length) : Net s { s with wire := s.wire ++ [s.wire[i]'h] }

inductive Step {α} (s : Stream α) : Stream α → Prop
  | write (a : α) (t : Tx α) (h : Tx.write s.mode s.cap s.tx a = some t) : Step s { s with tx := t }
  | proto {s' : Stream α} : Proto s s' → Step s s'
  | net {s' : Stream α} : Net s s' → Step s s'

def Reachable {α} (s : Stream α) : Prop :=
  0 < s.cap ∧ Star Step (Stream.init s.mode s.cap) s

/-- The receiver's view, one entry per offset: `none` for a gapped byte. -/
def expand {α} : List (Ev α) → List (Option α)
  | [] => []
  | .data a :: r => some a :: expand r
  | .gap n :: r => List.replicate n none ++ expand r

/-- `Agrees lost i v w`: position by position from offset `i`, every byte the
receiver got is the byte written there, and every gapped position is one the
sender dropped. -/
def Agrees {α} (lost : List Nat) : Nat → List (Option α) → List α → Prop
  | _, [], _ => True
  | i, some a :: r, b :: w => a = b ∧ Agrees lost (i + 1) r w
  | i, none :: r, _ :: w => i ∈ lost ∧ Agrees lost (i + 1) r w
  | _, _ :: _, [] => False

-- OBLIGATION (sorry): the headline. Whatever the drops, duplicates,
-- reorders and reconnects, a reliable stream's receiver has received exactly
-- the bytes written, once each, in order, up to `next`.
theorem reliable_exact {α} {s : Stream α} (h : Reachable s) (hm : s.mode = .reliable) :
    s.rx.out = (s.tx.written.take s.rx.next).map Ev.data := by
  sorry

-- OBLIGATION (sorry): in either mode, no byte is skipped silently: the
-- receiver accounts for every offset below `next`, each as the written byte
-- or inside an explicit gap, and a gap covers only bytes the sender dropped.
theorem delivered_agrees {α} {s : Stream α} (h : Reachable s) :
    (expand s.rx.out).length = s.rx.next ∧ Agrees s.tx.lost 0 (expand s.rx.out) s.tx.written := by
  sorry

-- OBLIGATION (sorry): a reliable stream never reports a gap (corollary of
-- `reliable_exact`, stated for the checker).
theorem reliable_no_gap {α} {s : Stream α} (h : Reachable s) (hm : s.mode = .reliable) :
    s.tx.lost = [] ∧ ∀ n, Ev.gap n ∉ s.rx.out := by
  sorry

-- OBLIGATION (sorry): an ack never runs ahead of delivery, so the sender
-- frees only bytes the application has, and "resume from the last ack" is
-- never past anything the receiver lacks. Also `next ≤ hi`.
theorem ack_sound {α} {s : Stream α} (h : Reachable s) :
    s.tx.lo ≤ s.tx.hi ∧ s.tx.acked ≤ s.rx.next ∧ s.rx.next ≤ s.tx.hi ∧
      (s.mode = .reliable → s.tx.lo ≤ s.tx.acked) := by
  sorry

-- OBLIGATION (sorry): the retained buffer never exceeds its capacity.
theorem buffer_bounded {α} {s : Stream α} (h : Reachable s) : s.tx.hi - s.tx.lo ≤ s.cap := by
  sorry

-- OBLIGATION (sorry): the application never sees a delivery retracted.
theorem out_monotone {α} {s s' : Stream α} (h : Reachable s) (hs : Step s s') :
    s.rx.out <+: s'.rx.out := by
  sorry

-- OBLIGATION (sorry): progress. From any reachable state, once the adversary
-- stops (the link is up again), protocol steps alone deliver everything
-- written and free the whole buffer. Paired with a retransmit timer, this is
-- "a reconnect resumes where it left off".
theorem progress {α} {s : Stream α} (h : Reachable s) :
    ∃ s', Star Proto s s' ∧ s'.tx.written = s.tx.written ∧
      s'.rx.next = s'.tx.hi ∧ s'.tx.lo = s'.tx.hi := by
  sorry

/-! ## 2. Many sessions on one link

Each session has its own credit window (frames the receiver will buffer),
granted by the receiver like an ack; a session is *ready* when it has data
and credit. The link sends one frame (at most `maxFrame` bytes) per turn,
round-robin from a pointer. A session with no credit (its viewer stopped
reading) is not ready, so it holds up nobody. -/

/-- The first ready session at or after `rr`, cyclically. -/
def pick (n rr : Nat) (ready : Nat → Bool) : Option Nat :=
  ((List.range n).map (fun k => (rr + k) % n)).find? ready

/-- The scheduler's choices over successive turns; `rs` is what is ready at
each turn (chosen by the environment). The pointer moves past the session served. -/
def schedule (n : Nat) : Nat → List (Nat → Bool) → List (Option Nat)
  | _, [] => []
  | rr, r :: rs =>
    match pick n rr r with
    | some j => some j :: schedule n (j + 1) rs
    | none => none :: schedule n rr rs

-- OBLIGATION (sorry): bounded waiting. A session that stays ready is served
-- within `n` turns, whatever the others do. With frames of at most `maxFrame`
-- bytes, it waits for at most `(n-1)·maxFrame` bytes of other sessions.
theorem rr_wait (n i rr : Nat) (hi : i < n) (rs : List (Nat → Bool))
    (hlen : n ≤ rs.length) (hready : ∀ r ∈ rs, r i = true) :
    some i ∈ (schedule n rr rs).take n := by
  sorry

/-- Per-session credit: frames sent but not yet acked stay within the window. -/
structure Credit where
  win : Nat
  sent : Nat := 0
  acked : Nat := 0
  deriving Repr

inductive CStep (c : Credit) : Credit → Prop
  | send (h : c.sent - c.acked < c.win) : CStep c { c with sent := c.sent + 1 }
  | ack (n : Nat) (h : n ≤ c.sent) : CStep c { c with acked := max c.acked n }

-- OBLIGATION (sorry): a session never holds more than its window in flight,
-- so the link's receive buffer is bounded by the sum of the windows.
theorem credit_bounded (w : Nat) {c : Credit} (h : Star CStep { win := w } c) :
    c.sent - c.acked ≤ w := by
  sorry

/-! ## 3. Typed send with a submission acknowledgement

The Mac sends `Send id text` on the session's reliable control stream. The
host's adapter types it into the harness (or calls the harness's API) and
reports status. The commit point is the harness's own submit hook (Claude
Code's `UserPromptSubmit`, or the API call's reply): the hook asks the
adapter, which atomically marks the message `submitted`, or blocks the
submission if the message already timed out as `failed`. So `failed` is
final and true: the harness will never act on that text. -/

inductive St | queued | injected | submitted | failed
  deriving DecidableEq, Repr

abbrev Tbl := List (Nat × St)

def lookup (m : Tbl) (id : Nat) : Option St := (m.find? (·.1 == id)).map (·.2)
def setSt (m : Tbl) (id : Nat) (st : St) : Tbl := (id, st) :: m.filter (·.1 != id)

structure Agent where
  /-- The status the Mac shows. -/
  client : Tbl := []
  /-- `Send` frames in flight (any order, duplicated by retries). -/
  chan : List Nat := []
  /-- The adapter's table (durable: it survives a daemon restart). -/
  adapter : Tbl := []
  /-- Typed into the harness, not yet submitted. -/
  box : List Nat := []
  /-- Submissions the harness accepted: its own log. -/
  accepted : List Nat := []
  /-- Submissions the hook blocked (the message had already failed). -/
  blocked : List Nat := []
  deriving Repr

/-- Steps that make progress (the endpoints and the harness's timeout). -/
inductive ABenign (s : Agent) : Agent → Prop
  | retry (id : Nat) (h : lookup s.client id = some .queued) : ABenign s { s with chan := s.chan ++ [id] }
  | deliver (i : Nat) (h : i < s.chan.length) :
      ABenign s (let id := s.chan[i]'h
        if lookup s.adapter id = none then
          { s with chan := s.chan.eraseIdx i, adapter := setSt s.adapter id .injected, box := s.box ++ [id] }
        else { s with chan := s.chan.eraseIdx i })
  | timeout (id : Nat) (h : lookup s.adapter id = some .injected) :
      ABenign s { s with adapter := setSt s.adapter id .failed }
  | report (id : Nat) (st : St) (h : lookup s.adapter id = some st) :
      ABenign s { s with client := setSt s.client id st }

inductive AStep (s : Agent) : Agent → Prop
  | send (id : Nat) (h : lookup s.client id = none) :
      AStep s { s with client := setSt s.client id .queued, chan := s.chan ++ [id] }
  | benign {s' : Agent} : ABenign s s' → AStep s s'
  | drop (i : Nat) (h : i < s.chan.length) : AStep s { s with chan := s.chan.eraseIdx i }
  /-- The harness submits typed text; the hook decides. -/
  | submit (i : Nat) (h : i < s.box.length) :
      AStep s (let id := s.box[i]'h
        if lookup s.adapter id = some .injected then
          { s with box := s.box.eraseIdx i, adapter := setSt s.adapter id .submitted, accepted := s.accepted ++ [id] }
        else { s with box := s.box.eraseIdx i, blocked := s.blocked ++ [id] })
  /-- The harness loses typed text (today's "message sat unsubmitted or vanished"). -/
  | lose (i : Nat) (h : i < s.box.length) : AStep s { s with box := s.box.eraseIdx i }

def AReachable (s : Agent) : Prop := Star AStep {} s

-- OBLIGATION (sorry): `submitted` on the Mac means the harness accepted it.
theorem submitted_sound {s : Agent} (h : AReachable s) (id : Nat)
    (hc : lookup s.client id = some .submitted) : id ∈ s.accepted := by
  sorry

-- OBLIGATION (sorry): `failed` means it was not, and never will be, accepted.
theorem failed_sound {s : Agent} (h : AReachable s) (id : Nat)
    (hc : lookup s.client id = some .failed ∨ lookup s.adapter id = some .failed) :
    id ∉ s.accepted ∧ ∀ s', Star AStep s s' → id ∉ s'.accepted := by
  sorry

-- OBLIGATION (sorry): retries and duplicates never submit a message twice.
theorem accepted_nodup {s : Agent} (h : AReachable s) : s.accepted.Nodup := by
  sorry

-- OBLIGATION (sorry): nothing vanishes. Every message the Mac sent reaches a
-- final status through progress steps alone.
theorem no_vanish {s : Agent} (h : AReachable s) (id : Nat) (hs : lookup s.client id ≠ none) :
    ∃ s', Star ABenign s s' ∧ (lookup s'.client id = some .submitted ∨ lookup s'.client id = some .failed) := by
  sorry

/-! ## 4. The shared core: idempotent requests

A request carries its idempotency key; the server records the key with the
request's effect, atomically. `mochid`'s landing is the store's instance
(`Remote.land_twice`: the key is the agent, intent, base and workspace, and
the record is the landing's own batch); the adapter's table is the `Send`
instance (the key is the message id). Over the link, a retried request (after
a dropped reply or a daemon restart) is answered from the record. -/

structure Idem (K S R : Type) where
  find : S → K → Option R
  run : K → S → S × R

def Idem.handle {K S R} (I : Idem K S R) (k : K) (s : S) : S × R :=
  match I.find s k with
  | some r => (s, r)
  | none => I.run k s

/-- Running a request records its reply under its key. -/
def Idem.Lawful {K S R} (I : Idem K S R) : Prop :=
  ∀ k s, I.find s k = none → I.find (I.run k s).1 k = some (I.run k s).2

theorem Idem.handle_twice {K S R} (I : Idem K S R) (hI : I.Lawful) (k : K) (s : S) :
    I.handle k (I.handle k s).1 = I.handle k s := by
  unfold Idem.handle
  cases hf : I.find s k with
  | some r => simp [hf]
  | none => simp [hI k s hf]

end Mochi.Link
