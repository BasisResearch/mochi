import Mochi.Foot.RefreshSnapshots
import Mochi.Foot.FramedSnapshots

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- Head memoization happens before the historical reader is framed, so
unchanged parent paths share the computed head value for this request. -/
@[noinline] def planRefreshFramed (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match req with
  | .agent (.refresh ..) _ =>
    let next := {S with rd := S.rd.map fun D => {D with reads := framedSnapshotReader cache (memoHeads D.reads)}}
    planRefreshRowsCached cache prov rows now req next
  | _ => planRefreshRowsCached cache prov rows now req S

theorem planRefreshFramed_eq (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshFramed cache prov rows now req S = planRefreshRowsCached cache prov rows now req S := by
  have he : ({S with rd := S.rd.map fun D => {D with reads := framedSnapshotReader cache (memoHeads D.reads)}} : SnapF) = S := by
    have hd := h.2.2.2.1
    cases hr : S.rd with
    | error e =>
      simp only [hr,Except.map]
      cases S; cases hr; rfl
    | ok D =>
      cases hs : T.st with
      | error e => rw [hr,hs] at hd; exact hd.elim
      | ok st =>
        rw [hr,hs] at hd
        have hb : S.bytes = T.bytes := by simp only [SnapF.bytes,SnapT.bytes,h.1,h.2.1]
        have hl : FState.loadB S.bytes S.l = .ok st := by rw [hb,h.2.2.1]; exact h.2.2.2.2 st hs
        have hD : ({D with reads := framedSnapshotReader cache (memoHeads D.reads)} : StoreRd) = D := by
          rw [memoHeads_eq,framedSnapshotReader_eq hl (I st hs) hd.reads cache (hc D hr)]
        simp only [hr,Except.map,hD]
        cases S; cases hr; rfl
  unfold planRefreshFramed
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case refresh ws j => rw [he]

theorem planRefreshFramed_sound (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshFramed cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  rw [planRefreshFramed_eq cache prov rows now req S T h I hc]
  exact planRefreshRowsCached_sound cache prov rows now req S T h I hc

#print axioms planRefreshFramed_eq
#print axioms planRefreshFramed_sound
end Mochi.Remote.RdMachine
