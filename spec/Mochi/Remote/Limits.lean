import Mochi.Remote.Http

/-!
# `mochid`'s limits (C18 daemon)

The daemon serves the public internet (reads) and authenticated agents
(landings) from one process, so it bounds what any client can take.

* **Classes.** A request is a landing request (`POST /api/v1`, which needs
  the token) or a read (everything else), from its head alone (`classOf`).
* **Head check** (`checkHead`), before any body byte is read: chunked bodies
  are refused (411), a landing request without the right bearer token is
  refused (401), and a declared body over its class's cap is refused (413).
  `checkHead_cap`, `checkHead_auth`.
* **Admission** (`admit`, `release`): at most `conns` connections at once;
  at most `reads` reads in progress; at most `lands` landing requests queued or
  running. Reads never take landing slots, so landings are admitted however
  many reads are running (`landing_reserved`), and the counts stay within
  their bounds (`admit_bounded`).

What the shell enforces with these numbers and cannot be proved here (time
caps, the memory watchdog, reading at most `headBytes` of head) is in
`docs/TCB.md`.
-/

namespace Mochi.Remote

open Mochi.Impl

structure Limits where
  /-- connections open at once, in any stage -/
  conns : Nat := 64
  /-- reads in progress -/
  reads : Nat := 16
  /-- landing requests queued or running -/
  lands : Nat := 9
  /-- bytes of request head -/
  headBytes : Nat := 65536
  /-- milliseconds to receive the head -/
  headMs : Nat := 10000
  /-- body bytes of a read -/
  readBody : Nat := 65536
  /-- body bytes of a landing request -/
  landBody : Nat := 512 * 1024 * 1024
  /-- a body may pause this long between chunks before the connection is given
  up. This, and not a rate, is what decides a body has stopped arriving: a
  client that keeps making progress is never refused for being slow
  (C27-R-resolve-read-400). -/
  bodyIdleMs : Nat := 30000
  /-- a backstop on the whole body, so a trickle cannot hold a slot for ever:
  `bodyGraceMs` plus this many bytes per second. It is set from the slowest
  uplink a real agent might have, not a fast one -- at the 1 MiB/s it used to
  assume, a 20.34 MiB landing (which is what one of Mochi's own workspaces
  weighs) had 50 s to arrive and was refused on a domestic connection. -/
  bodyRate : Nat := 64 * 1024
  bodyGraceMs : Nat := 30000
  /-- a read is answered `503` after this long ... -/
  readSoftMs : Nat := 30000
  /-- ... and the daemon stops if it is still running after this long -/
  readHardMs : Nat := 120000
  /-- the daemon stops if a landing is still being planned after this long -/
  landHardMs : Nat := 600000
  /-- ... or if its resident memory grows by more than this while planning one -/
  landMemBytes : Nat := 8 * 1024 * 1024 * 1024
  deriving Repr

/-- Why a request body could not be read. The two are not the same failure:
a stall may be retried, a body that ended early will end early again until the
client sends what it declared, and before this they shared one message
("short or slow body"), which told an agent neither which had happened nor
whether to try again (C27-R-resolve-read-400). -/
inductive BodyFail where
  /-- nothing arrived for `idleMs`, with `got` of `len` bytes in -/
  | stalled (got len idleMs : Nat)
  /-- the connection ended with `got` of the `len` bytes the head declared -/
  | short (got len : Nat)
  deriving Repr, DecidableEq

/-- The status and the text for a body that could not be read: a stall is a 408
the client may send again, a short body a 400 it has to fix first. -/
def bodyRefusal : BodyFail → Nat × String
  | .stalled got len idleMs =>
    (408, s!"the body stopped arriving: {got} of {len} bytes, then nothing for {idleMs} ms. " ++
      "Nothing was read and nothing was written, so the same request can be sent again\n")
  | .short got len =>
    (400, s!"short body: the head declared {len} bytes and the connection ended after {got}. " ++
      "Sending it again will not help until the client sends as many bytes as it declares\n")

/-- **The two never answer alike**: whichever happened, the status says which,
so a client can tell a timeout worth retrying from a refusal that is not. -/
theorem bodyRefusal_codes (got len idleMs got' len' : Nat) :
    (bodyRefusal (.stalled got len idleMs)).1 = 408 ∧ (bodyRefusal (.short got' len')).1 = 400 :=
  ⟨rfl, rfl⟩

theorem bodyRefusal_ne (got len idleMs got' len' : Nat) :
    bodyRefusal (.stalled got len idleMs) ≠ bodyRefusal (.short got' len') := by
  simp [bodyRefusal]

inductive Class where
  | read
  | land
  deriving DecidableEq, Repr

/-- A landing request is a `POST` to exactly `/api/v1`. -/
def classOf (h : Http.Head) : Class :=
  if h.method = "POST" ∧ (h.target.splitOn "?").headD "" = "/api/v1" then .land else .read

def bodyCap (L : Limits) : Class → Nat
  | .read => L.readBody
  | .land => L.landBody

/-- Check a head before reading its body: the class, or the refusal
(status, message). `tok` is the landing token, if the daemon has one. -/
def checkHead (L : Limits) (tok : Option String) (h : Http.Head) : Except (Nat × String) Class :=
  let c := classOf h
  if h.chunked then .error (411, "send Content-Length, not chunked bodies\n")
  else if c = .land ∧ tok.isSome ∧ h.auth ≠ tok.map ("Bearer " ++ ·) then .error (401, "a landing needs the token\n")
  else if h.contentLength > bodyCap L c then .error (413, "request too large\n")
  else .ok c

theorem checkHead_cap {L tok h c} (hc : checkHead L tok h = .ok c) : h.contentLength ≤ bodyCap L c ∧ c = classOf h := by
  unfold checkHead at hc
  simp only at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · split at hc
      · cases hc
      · rename_i hle; cases hc; exact ⟨by omega, rfl⟩

theorem checkHead_auth {L h c} {t : String} (hc : checkHead L (some t) h = .ok c) (hl : c = .land) :
    h.auth = some ("Bearer " ++ t) := by
  unfold checkHead at hc
  simp only at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · rename_i _ hn
      split at hc
      · cases hc
      · cases hc
        simp only [Option.isSome_some, Option.map_some, true_and] at hn
        exact Classical.byContradiction fun hne => hn ⟨hl, hne⟩

/-! ## Private projects (board H12)

A private project answers nothing without its token: not a landing, and not a read
either. `checkHead` asks for the token only for a landing, so the whole daemon half of
privacy is this one function beside it.

`checkHead` itself is NOT changed, so `checkHead_cap` and `checkHead_auth` hold
verbatim and every proof that goes through them is undisturbed. What makes it safe to
put `checkHeadP` on the request path instead is `checkHeadP_public`: on a public
project it IS `checkHead`, so a public project's behaviour cannot have moved. -/

/-- `checkHead`, except that a private project needs the token for every class.
`priv = false` is exactly `checkHead` (`checkHeadP_public`). -/
def checkHeadP (L : Limits) (tok : Option String) (priv : Bool) (h : Http.Head) :
    Except (Nat × String) Class :=
  let c := classOf h
  if h.chunked then .error (411, "send Content-Length, not chunked bodies\n")
  else if (c = .land ∨ priv = true) ∧ tok.isSome ∧ h.auth ≠ tok.map ("Bearer " ++ ·) then
    .error (401, if c = .land then "a landing needs the token\n"
                 else "this project is private: set MOCHI_TOKEN or ~/.config/mochi/tokens/NAME\n")
  else if h.contentLength > bodyCap L c then .error (413, "request too large\n")
  else .ok c

/-- On a public project, `checkHeadP` is `checkHead`. -/
theorem checkHeadP_public (L : Limits) (tok : Option String) (h : Http.Head) :
    checkHeadP L tok false h = checkHead L tok h := by
  unfold checkHeadP checkHead
  by_cases hc : h.chunked = true
  · simp [hc]
  · by_cases hl : classOf h = Class.land
    · simp [hc, hl]
    · simp [hc, hl]

/-- The body caps do not move: what `checkHeadP` accepts is within its class's cap,
and the class is `classOf`, exactly as `checkHead_cap` says. -/
theorem checkHeadP_cap {L tok priv h c} (hc : checkHeadP L tok priv h = .ok c) :
    h.contentLength ≤ bodyCap L c ∧ c = classOf h := by
  unfold checkHeadP at hc
  simp only at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · split at hc
      · cases hc
      · rename_i hle; cases hc; exact ⟨by omega, rfl⟩

/-- A private project admits NO class without the token -- a read as much as a
landing. This is the one that makes a store private. -/
theorem checkHeadP_auth {L h c} {t : String} (hc : checkHeadP L (some t) true h = .ok c) :
    h.auth = some ("Bearer " ++ t) := by
  by_cases ha : h.auth = some ("Bearer " ++ t)
  · exact ha
  · exfalso
    -- with `priv = true` the disjunction holds and the token is set, so a header that
    -- does not match makes the second branch refuse: there is no `.ok` to be had.
    unfold checkHeadP at hc
    simp only [ha, Option.isSome_some, Option.map_some, or_true, ne_eq,
      not_false_eq_true, and_self, ite_true] at hc
    split at hc <;> simp_all

/-- A public project with no token behaves as it always did; stated separately
because it is what a reader of the registry wants to know. -/
theorem checkHeadP_none (L : Limits) (priv : Bool) (h : Http.Head) :
    checkHeadP L none priv h = checkHead L none h := by
  unfold checkHeadP checkHead
  by_cases hc : h.chunked = true
  · simp [hc]
  · simp [hc]

-- `checkHeadP false` is `checkHead` on concrete heads too, not only as a theorem.
-- `Head` has no defaults for method/target/contentLength/chunked, so they are given, and
-- `Except (Nat x String) Class` has no `BEq`, so the guards compare its two observables:
-- the status it refuses with, and the class it admits.
private def hGet : Http.Head :=
  { method := "GET", target := "/api/cli/log-json", contentLength := 0, chunked := false }
private def hLand : Http.Head :=
  { method := "POST", target := "/api/v1", contentLength := 10, chunked := false }
private def hRead : Http.Head :=
  { method := "POST", target := "/api/v1/read", contentLength := 10, chunked := false }
private def hReadTok : Http.Head := { hRead with auth := some "Bearer t" }

/-- The status a check refuses with, or 200 when it admits. -/
private def statusOf : Except (Nat × String) Class → Nat
  | .error (c, _) => c
  | .ok _ => 200

#guard statusOf (checkHeadP { } none false hGet) == statusOf (checkHead { } none hGet)
#guard (checkHeadP { } none false hGet).toOption == (checkHead { } none hGet).toOption
#guard statusOf (checkHeadP { } (some "t") false hLand) == statusOf (checkHead { } (some "t") hLand)
#guard statusOf (checkHeadP { } (some "t") false hRead) == statusOf (checkHead { } (some "t") hRead)
#guard statusOf (checkHeadP { } (some "t") false hGet) == statusOf (checkHead { } (some "t") hGet)

-- a private project refuses the reads a public one answers, with 401, and takes them
-- with the token
#guard statusOf (checkHeadP { } (some "t") true hRead) == 401
#guard statusOf (checkHeadP { } (some "t") false hRead) == 200
#guard (checkHeadP { } (some "t") false hRead).toOption == some Class.read
#guard statusOf (checkHeadP { } (some "t") true hGet) == 401
#guard statusOf (checkHeadP { } (some "t") false hGet) == 200
#guard (checkHeadP { } (some "t") true hReadTok).toOption == some Class.read

-- a landing on a private project is refused exactly as it is on a public one: the
-- landing already needed the token, so privacy adds nothing to that case
#guard statusOf (checkHeadP { } (some "t") true hLand) == statusOf (checkHead { } (some "t") hLand)

/-! ## Admission -/

structure Load where
  conns : Nat := 0
  reads : Nat := 0
  lands : Nat := 0
  deriving DecidableEq, Repr

/-- Accept a connection (before its head is read). -/
def admitConn (L : Limits) (ld : Load) : Option Load :=
  if ld.conns < L.conns then some { ld with conns := ld.conns + 1 } else none

/-- Admit a request of class `c` on an accepted connection. -/
def admit (L : Limits) (ld : Load) : Class → Option Load
  | .read => if ld.reads < L.reads then some { ld with reads := ld.reads + 1 } else none
  | .land => if ld.lands < L.lands then some { ld with lands := ld.lands + 1 } else none

/-- A request of class `c` finished. -/
def release (ld : Load) : Class → Load
  | .read => { ld with reads := ld.reads - 1 }
  | .land => { ld with lands := ld.lands - 1 }

def Load.within (L : Limits) (ld : Load) : Prop := ld.conns ≤ L.conns ∧ ld.reads ≤ L.reads ∧ ld.lands ≤ L.lands

theorem admitConn_bounded {L ld ld'} (hw : ld.within L) (h : admitConn L ld = some ld') : ld'.within L := by
  unfold admitConn at h
  split at h
  · rename_i hlt; cases h; exact ⟨by simp; omega, hw.2⟩
  · cases h

theorem admit_bounded {L ld ld' c} (hw : ld.within L) (h : admit L ld c = some ld') : ld'.within L := by
  cases c <;> simp only [admit] at h
  · split at h
    · rename_i hlt; cases h; exact ⟨hw.1, by simp; omega, hw.2.2⟩
    · cases h
  · split at h
    · rename_i hlt; cases h; exact ⟨hw.1, hw.2.1, by simp; omega⟩
    · cases h

/-- **Reserved capacity for landings**: a landing is admitted whenever fewer
than `lands` landings are queued, however many reads are running. -/
theorem landing_reserved (L : Limits) (ld : Load) (h : ld.lands < L.lands) : (admit L ld .land).isSome := by
  simp [admit, h]

/-- Reads never take landing slots. -/
theorem read_keeps_lands {L ld ld'} (h : admit L ld .read = some ld') : ld'.lands = ld.lands := by
  simp only [admit] at h; split at h <;> cases h; rfl

theorem release_bounded {L ld} (hw : ld.within L) (c : Class) : (release ld c).within L := by
  obtain ⟨h1, h2, h3⟩ := hw
  cases c
  · exact ⟨h1, by simp [release]; omega, h3⟩
  · exact ⟨h1, h2, by simp [release]; omega⟩

#guard classOf ⟨"POST", "/api/v1", 0, false, none⟩ == .land
#guard classOf ⟨"POST", "/api/v1/read", 0, false, none⟩ == .read
#guard classOf ⟨"GET", "/api/forge/bundle", 0, false, none⟩ == .read
#guard match checkHead {} (some "t") ⟨"POST", "/api/v1", 5, false, none⟩ with | .error (401, _) => true | _ => false
#guard match checkHead {} (some "t") ⟨"POST", "/api/v1", 5, false, some "Bearer t"⟩ with | .ok .land => true | _ => false
#guard match checkHead {} (some "t") ⟨"POST", "/api/v1/read", 70000, false, none⟩ with
  | .error (413, _) => true | _ => false
#guard match checkHead {} none ⟨"POST", "/api/v1", 5, false, none⟩ with | .ok .land => true | _ => false

end Mochi.Remote
