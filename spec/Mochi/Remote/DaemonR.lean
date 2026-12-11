import Mochi.Remote.DaemonB
import Mochi.Remote.ReqDecB

/-!
# The daemon machine taking requests with byte-array files (C27-S3)

`dNextB`'s text with the request a `ReqB` (`decodeReqB`: an agent's files as
byte arrays), so the shell need not build the request's lists. The states are
`DStateB`'s; only `wait` takes a `ReqB`. `dNextR_eq`: with a planner `mkR`
that plans each request as `mk` plans the request it stands for
(`ReqB.toReq`), every step is `dNextB mk`'s; so every run of it is a run of
`dNextB mk` with the same events (`drunR_drunB`), and every theorem about
those runs (`drunB_drun`, `daemon_snaps`, ...) holds for it.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Crash

inductive DActR where
  | call (x : Call) (k : Ret → DStateB)
  | emit (o : Obs) (k : DStateB)
  | recv (b : Batch) (k : DStateB)
  | wait (k : Nat × ReqB → DStateB)
  | publish (S : SnapB) (k : DStateB)
  | deliver (p : Plan) (S : SnapB) (k : DStateB)
  | refuse (r : Resp) (k : DStateB)
  | done (r : Option Resp)

/-- A step of `dNextB` read with `ReqB` requests. -/
def DActB.toR : DActB → DActR
  | .call x k => .call x k
  | .emit o k => .emit o k
  | .recv b k => .recv b k
  | .wait k => .wait fun x => k (x.1, x.2.toReq)
  | .publish S k => .publish S k
  | .deliver p S k => .deliver p S k
  | .refuse r k => .refuse r k
  | .done r => .done r

/-- `dNextB` with `ReqB` requests. -/
def dNextR (mk : Nat → ReqB → SnapB → Plan) : DStateB → DActR
  | .pub S k => .publish S k
  | .reply p S k => .deliver p S k
  | .refuse r k => .refuse r k
  | .stopped r => .done r
  | .wal c S pend begun =>
    match walNext c with
    | .call x k => .call x fun r => .wal (k r) S pend begun
    | .emit (.recovered o r) k =>
      match loadedOf c with
      | none => .emit (.recovered o r) (.stopped none)
      | some (co, cl) =>
        .emit (.recovered o r) (.pub (SnapB.boot co cl) (.wal k (some (SnapB.boot co cl)) none false))
    | .emit (.begin b) k => .emit (.begin b) (.wal k S pend true)
    | .emit .ack k =>
      match pend, S with
      | some p, some S0 => .emit .ack (.reply p (S0.after p) (.wal k (some (S0.after p)) none false))
      | _, _ => .emit .ack (.wal k S none false)
    | .recv k =>
      match S, pend, begun with
      | some S0, none, _ => .wait fun x =>
        let p := mk x.1 x.2 S0
        match p.batch with
        | none => .reply p S0 (.wal c (some S0) none false)
        | some _ => .wal c (some S0) (some p) false
      | some S0, some p, false =>
        match p.batch with
        | some b => .recv b (.wal (k b) (some S0) (some p) false)
        | none => .done none
      | some S0, some _, true => .refuse notDurable (.wal c (some S0) none false)
      | none, _, _ => .done none
    | .stop => .done (pend.map fun _ => stopResp)

/-- **Each step is `dNextB`'s**, for a planner that plans what the request stands for. -/
theorem dNextR_eq {mkR : Nat → ReqB → SnapB → Plan} {mk : Nat → Req → SnapB → Plan}
    (h : ∀ n r S, mkR n r S = mk n r.toReq S) (s : DStateB) : dNextR mkR s = (dNextB mk s).toR := by
  have hm : mkR = fun n r S => mk n r.toReq S := by funext n r S; exact h n r S
  subst hm
  cases s with
  | wal c S pend begun =>
    simp only [dNextR, dNextB]
    cases walNext c with
    | call x k => rfl
    | emit o k =>
      cases o with
      | recovered a b => cases loadedOf c <;> rfl
      | begin b => rfl
      | ack => cases pend <;> cases S <;> rfl
    | recv k =>
      rcases S with _ | S0 <;> rcases pend with _ | p <;> cases begun <;> dsimp only <;>
        (try (cases hb : p.batch <;> simp only [DActB.toR])) <;> rfl
    | stop => rfl
  | _ => rfl

/-- A run of the daemon from `s` with `ReqB` requests. -/
inductive DRunR (mk : Nat → ReqB → SnapB → Plan) : DStateB → Crash.FS → List DEvB → Prop
  | call {s fs x k r fs' evs} : dNextR mk s = .call x k → Crash.Step fs x r fs' → DRunR mk (k r) fs' evs →
      DRunR mk s fs evs
  | emit {s fs o k evs} : dNextR mk s = .emit o k → DRunR mk k fs evs → DRunR mk s fs (.obs o :: evs)
  | recv {s fs b k evs} : dNextR mk s = .recv b k → DRunR mk k fs evs → DRunR mk s fs evs
  | wait {s fs k evs} (x : Nat × ReqB) : dNextR mk s = .wait k → DRunR mk (k x) fs evs → DRunR mk s fs evs
  | publish {s fs S k evs} : dNextR mk s = .publish S k → DRunR mk k fs evs → DRunR mk s fs (.publish S :: evs)
  | deliver {s fs p S k evs} : dNextR mk s = .deliver p S k → DRunR mk k fs evs →
      DRunR mk s fs (.deliver p S :: evs)
  | refuse {s fs r k evs} : dNextR mk s = .refuse r k → DRunR mk k fs evs → DRunR mk s fs (.refuse r :: evs)
  | done {s fs r} : dNextR mk s = .done r → DRunR mk s fs [.done r]
  | cut {s fs} : DRunR mk s fs []

/-- **Every run with `ReqB` requests is a run of `dNextB`**, with the same events. -/
theorem drunR_drunB {mkR : Nat → ReqB → SnapB → Plan} {mk : Nat → Req → SnapB → Plan}
    (h : ∀ n r S, mkR n r S = mk n r.toReq S) {s : DStateB} {fs : Crash.FS} {evs : List DEvB}
    (hr : DRunR mkR s fs evs) : DRunB mk s fs evs := by
  induction hr with
  | call hn hs _ ih =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact .call hb hs ih
  | emit hn _ ih =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact .emit hb ih
  | recv hn _ ih =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact .recv hb ih
  | wait x hn _ ih =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    subst hn
    exact .wait (x.1, x.2.toReq) hb ih
  | publish hn _ ih =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact .publish hb ih
  | deliver hn _ ih =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    obtain ⟨rfl, rfl, rfl⟩ := hn
    exact .deliver hb ih
  | refuse hn _ ih =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact .refuse hb ih
  | done hn =>
    rw [dNextR_eq h] at hn
    cases hb : dNextB mk _ <;> rw [hb] at hn <;> simp [DActB.toR] at hn
    subst hn
    exact .done hb
  | cut => exact .cut

end Mochi.Remote
