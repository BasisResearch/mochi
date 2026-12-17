import Mochi.Foot.TreeAdvance
import Mochi.Foot.RefreshRetreatPlan

/-! # C31-G7-mapped-child-peak: the mapped refresh planner, on one tree record

`RefreshRetreat.plan` with the reader of a moved-main refresh wrapped so the
head's tree record is carried forward from the base's rather than reconstructed
(`treeAdvanceRd`, `retreat_tree`). A workspace already at the head needs no
wrapper: there is one record and `memoHeadsTree` already keeps it.
-/
namespace Mochi.Foot.RefreshTree
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
set_option maxHeartbeats 2000000

/-- The tree advance has to sit ABOVE the framed reader, not below it:
`snapshotKeysReader` rebinds `snap i p` for every change on main to its own
reconstruction and never consults the reader under it, so a wrapper installed on
`S`'s reader is dead for `snap`. Measured: wrapping below, the head's record
still cost 18,792 ms and 2,559 MB; the wrapper itself, asked directly, answers
the head's record in 2,601 ms and 0 MB once the base's is in hand. -/
def treeWrap (cache : KeyCache) (R : Rd) (inp : InputB) : Rd :=
  let framed := framedSnapshotReader cache (memoHeads R)
  match Base.parse inp.base.toList with
  | some (.change n) =>
    match frontierRd framed with
    | [h] =>
      if n == h then framed
      else
        match retreat cache framed n with
        | some fr => if fr.last == h then treeAdvanceRd framed n fr.chain h else framed
        | none => framed
    | _ => framed
  | _ => framed

theorem treeWrap_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (inp : InputB) : treeWrap cache R inp = R := by
  have hf : framedSnapshotReader cache (memoHeads R) = R := by
    rw [memoHeads_eq, framedSnapshotReader_eq hl I hR cache hc]
  unfold treeWrap
  cases hbp : Base.parse inp.base.toList with
  | none => exact hf
  | some b =>
    cases b with
    | head ds => exact hf
    | change n =>
      dsimp only
      cases hfr : frontierRd (framedSnapshotReader cache (memoHeads R)) with
      | nil => exact hf
      | cons h hs =>
        cases hs with
        | cons x xs => exact hf
        | nil =>
          dsimp only
          split
          · exact hf
          · cases hre : retreat cache (framedSnapshotReader cache (memoHeads R)) n with
            | none => exact hf
            | some fr =>
              dsimp only
              split
              · next hlast =>
                rw [hf] at hre ⊢
                rw [retreat_tree hl I hR cache hc n fr hre h (eq_of_beq hlast)]
              · exact hf

/-- `planRefreshFramedTab` with the tree advance installed on the framed
reader, where it is actually consulted. -/
@[noinline] def planRefreshFramedTree (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.refresh _ _) inp =>
    let next := {S with rd := S.rd.map fun D => {D with reads := treeWrap cache D.reads inp}}
    RefreshRetreat.planRefreshRowsTab tab cache prov rows now req next
  | _ => RefreshRetreat.planRefreshRowsTab tab cache prov rows now req S

theorem planRefreshFramedTree_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planRefreshFramedTree tab cache prov rows now req S =
      RdMachine.planRefreshFramed cache prov rows now req S := by
  have key : ∀ inp : InputB,
      ({S with rd := S.rd.map fun D => {D with reads := treeWrap cache D.reads inp}}
        : RdMachine.SnapF) = S := by
    intro inp
    have hd := h.2.2.2.1
    cases hr : S.rd with
    | error e => simp only [hr, Except.map]; cases S; cases hr; rfl
    | ok D =>
      cases hs : T.st with
      | error e => rw [hr,hs] at hd; exact hd.elim
      | ok st =>
        rw [hr,hs] at hd
        have hb : S.bytes = T.bytes := by
          simp only [RdMachine.SnapF.bytes,SnapT.bytes,h.1,h.2.1]
        have hl : FState.loadB S.bytes S.l = .ok st := by
          rw [hb,h.2.2.1]; exact h.2.2.2.2 st hs
        have hD : ({D with reads := treeWrap cache D.reads inp} : StoreRd) = D := by
          rw [treeWrap_eq hl (I st hs) hd.reads cache (hc D hr) inp]
        simp only [hr, Except.map, hD]
        cases S; cases hr; rfl
  have base : RefreshRetreat.planRefreshRowsTab tab cache prov rows now req S
      = RdMachine.planRefreshFramed cache prov rows now req S :=
    (RefreshRetreat.planRefreshRowsTab_eq tab cache prov rows now req S T h I hc ht).trans
      (RdMachine.planRefreshFramed_eq cache prov rows now req S T h I hc).symm
  unfold planRefreshFramedTree
  cases req with
  | other q => exact base
  | agent cmd inp =>
    cases cmd <;> try (solve | exact base)
    case refresh ws j =>
      have tail : ∀ U : RdMachine.SnapF, U = S →
          RefreshRetreat.planRefreshRowsTab tab cache prov rows now
            (.agent (.refresh ws j) inp) U
            = RdMachine.planRefreshFramed cache prov rows now (.agent (.refresh ws j) inp) S := by
        intro U hU; rw [hU]; exact base
      exact tail _ (key inp)

/-- `RefreshRetreat.plan` with the tree advance on the framed reader. -/
@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.refresh ..) _ =>
    planRefreshFramedTree tab cache prov rows now req (LandTextCache.snapshot tab S)
  | _ => EverydayIndexed.plan tab cache prov rows now req S

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  unfold plan
  cases req with
  | other q => exact EverydayIndexed.plan_sound tab cache prov rows now _ S T h I hc ht
  | agent cmd inp =>
    cases cmd <;>
      try (solve | exact EverydayIndexed.plan_sound tab cache prov rows now _ S T h I hc ht)
    case refresh ws j =>
      rw [LandTextCache.snapshot_eq,
        planRefreshFramedTree_eq tab cache prov rows now _ S T h I hc ht,
        RdMachine.mkOfGTU_nonland prov rows now (.agent (.refresh ws j) inp) T rfl]
      exact RdMachine.planRefreshFramed_sound cache prov rows now _ S T h I hc

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RefreshRetreat.plan tab cache prov rows now req S := by
  rw [plan_sound tab cache prov rows now req S T h I hc ht,
    RefreshRetreat.plan_sound tab cache prov rows now req S T h I hc ht]

#print axioms treeWrap_eq
#print axioms planRefreshFramedTree_eq
#print axioms plan_sound
#print axioms plan_eq
end Mochi.Foot.RefreshTree
