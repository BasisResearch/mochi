import Mochi.Remote.ResolveAtomic
import Mochi.Impl.Fast.LandResolveKeeps

/-! # C27-R-resolve-race: the refused resolve the client may safely send again

`ResolveAtomic.guard` refuses a resolve whose landing would not come out clean and drops its
batch, so nothing lands. One of the outcomes it refuses is not the resolver's fault at all:
the resolving change reads files that changed on `main` between the workspace's base and the
head it is landing onto, so the LANDING is flagged stale (exit 3) even though the item it
names does close. `main` takes a landing every minute or two on this fleet -- about a third
of them are the merge changes a refresh lands on a multi-head main -- so the window between
`mochi refresh` and `mochi resolve` is usually enough for that to happen, and the resolve has
to be sent again by hand. Measured on a scratch store (`tools/resolve_race_test.sh`): with the
workspace at base 4 and head at 5, `resolve L3` is refused with `committed: false`; after one
`mochi refresh` the IDENTICAL resolve lands and reports `resolved: ["L3"]`.

The lead asked for either a narrowing ("succeed when the changes since the base do not touch
the flag's read set") or "refresh internally and retry once". This is the retry, because the
narrowing would fix almost none of the refusals in practice: a Lean resolve's read set is the
whole build graph (691 files for `spec/Mochi.lean`), so nearly every concurrent landing in
`spec/` touches it. The retry fixes all of them, and it needs no change to the planner, so
C1 and every statement about `resolve` stand as they are.

What has to be true for the client to retry safely is that it retries ONLY a reply that
landed nothing. That is this module: `refused` recognizes the refusal by its SHAPE rather
than by searching its text, `refused_iff` says it recognizes exactly what `guard` emits, and
`refused_no_batch` says a plan whose reply is that has no batch. -/

namespace Mochi.Remote.ResolveRetry
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json

/-- The object `ResolveAtomic.refusal` prints with `--json` (the same term it builds). -/
def refusalJ (ws : String) (code : Nat) : Mochi.Forge.Json.J :=
  .obj [("ok", .bool false), ("error", .str (ResolveAtomic.message ws)),
    ("committed", .bool false), ("exit", .num code)]

/-- The reply `ResolveAtomic.refusal` carries, as a list of actions. -/
def refusalActs (j : Bool) (ws : String) (code : Nat) : List Action :=
  [(if j then outJ (refusalJ ws code) else .err (ResolveAtomic.message ws)), .exit code]

theorem refusal_reply (j : Bool) (ws : String) (code : Nat) :
    (ResolveAtomic.refusal j ws code).reply = .acts (refusalActs j ws code) := rfl

/-- The bytes `outJ` prints for it (`outJ_refusalJ`: the same action). -/
def refusalBytes (ws : String) (code : Nat) : Bytes :=
  (String.ofList ((refusalJ ws code).enc ++ ['\n'])).toUTF8.toList

theorem outJ_refusalJ (ws : String) (code : Nat) :
    outJ (refusalJ ws code) = .out (refusalBytes ws code) := rfl

/-- **The refusal to retry, recognized by shape.** Two actions, the refusal message itself,
and `exitFlagged` -- the code the planner returns when the LANDING came out flagged, which is
the race. `exitUnresolved` (5) is the other refusal and is deliberately NOT recognized: there
the named items really do stay open, the resolution is incomplete, and a refresh would be
both useless and a write (`tools/remote_test.sh` asserts a failed resolve writes nothing to
the store, which is what made this distinction necessary rather than a nicety). -/
def refused (j : Bool) (ws : String) : List Action → Bool
  | [.err m, .exit code] => !j && code == exitFlagged && m == ResolveAtomic.message ws
  | [.out b, .exit code] => j && code == exitFlagged && b == refusalBytes ws code
  | _ => false

theorem refused_of_refusal (j : Bool) (ws : String) (code : Nat) (h : code = exitFlagged) :
    refused j ws (refusalActs j ws code) = true := by
  cases j <;> simp [refused, refusalActs, outJ_refusalJ, h]

/-- **It recognizes exactly that refusal.** -/
theorem refused_iff (j : Bool) (ws : String) (acts : List Action) :
    refused j ws acts = true ↔ acts = refusalActs j ws exitFlagged := by
  constructor
  · intro h
    match acts, h with
    | [.err m, .exit code], h =>
      simp only [refused, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨hj, hc⟩, hm⟩ := h
      cases j
      · rw [refusalActs, hm, hc]; rfl
      · cases hj
    | [.out b, .exit code], h =>
      simp only [refused, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hj, hc⟩, hb⟩ := h
      cases j
      · cases hj
      · subst hc; rw [refusalActs, hb]; simp [outJ_refusalJ]
  · rintro rfl
    exact refused_of_refusal j ws exitFlagged rfl

/-- **The retry can never double-land**: a resolve plan whose reply the client recognizes as
the refusal has no batch, so the first attempt committed nothing and sending the same command
again is a first attempt, not a second landing. (The server's own `priorLanding` would make it
idempotent even if it had landed.) -/
theorem refused_no_batch (ids : List String) (ws it : String) (rd : List (List String))
    (j : Bool) (p : Plan) (acts : List Action)
    (hp : (ResolveAtomic.guard (.resolve ids ws it rd j) p).reply = .acts acts)
    (hr : refused j ws acts = true) :
    (ResolveAtomic.guard (.resolve ids ws it rd j) p).batch = none := by
  have hc : exitFlagged ≠ exitOk := by decide
  have hacts := (refused_iff j ws acts).1 hr
  subst hacts
  cases hb : p.batch with
  | none => rw [ResolveAtomic.guard_no_batch _ p hb]; exact hb
  | some b =>
    cases hf : ResolveAtomic.failed p with
    | true => simp [ResolveAtomic.guard, hb, hf, ResolveAtomic.refusal]
    | false =>
      exfalso
      rw [ResolveAtomic.guard_success _ p hf] at hp
      unfold ResolveAtomic.failed at hf
      rw [hp] at hf
      simp only [ResolveAtomic.exitCode, refusalActs] at hf
      cases j <;> simp [bne_iff_ne, hc] at hf

/-- **C1 covers the retry.** When the retried resolve lands, two things hold together: what
landed is the planner's own plan, not something the policy rewrote
(`ResolveAtomic.accepted`), and the bytes the resolver submitted are the bytes the view ends
up holding (C1, `Impl.Fast.resolve_keeps_decided_core`). So the retry adds no path C1 does
not already cover -- it sends the same command again, against a base that has now seen
`main`'s newer changes, and C1 never asked for the base to be the head. -/
theorem retry_admitted_keeps_decided {st s : Mochi.Impl.Fast.FState} {sp : EStore}
    (hi : Mochi.Impl.Fast.FState.FInv st) (hr : Mochi.Impl.Fast.FState.SRel st sp)
    {cs : Cli.State} (hb : Built cs) (hcs : cs.store = sp)
    (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    {W : Workspace} (hW : W.WF) {i : ChangeId} {ag it' : String}
    {rd' : List (List String)} {acts : List Action}
    (h : st.doSnapshot W (some i) ag it' rd' = .ok (s, acts))
    (hcvOK : (cs.changeView i).OK cs.nextId)
    (q : List String) (bytes : Bytes) (hq : W.lookup q = some bytes)
    (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (pl : Plan) (bt : Crash.Batch)
    (hadmit : (ResolveAtomic.guard (.resolve ids ws it rd j) pl).batch = some bt) :
    ResolveAtomic.guard (.resolve ids ws it rd j) pl = pl ∧
      ∃ deps W', checkout ((cs.changeView i).apply
          (snapshot (cs.changeView i) W cs.nextChange deps ⟨ag, it'⟩ cs.nextId rd')) = some W'
        ∧ W'.lookup q = some bytes :=
  ⟨(ResolveAtomic.accepted ids ws it rd j pl bt hadmit).1,
   Mochi.Impl.Fast.resolve_keeps_decided_core hi hr hb hcs htexts hW h hcvOK q bytes hq⟩

end Mochi.Remote.ResolveRetry
