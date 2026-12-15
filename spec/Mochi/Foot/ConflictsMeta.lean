import Mochi.Foot.ConflictsStream
import Mochi.Foot.ReplyKeys

/-! Project conflict metadata directly from compact objects. Edit bodies are
expanded only for the particular flagged change being rendered. -/
set_option autoImplicit false
namespace Mochi.Foot.ConflictsMeta
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def labels (R : Rd) : List (ChangeId × Meta) :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).map fun o => (o.id,o.info)

theorem labels_eq (R : Rd) : labels R = ConflictsStream.labels R := by
  unfold labels ConflictsStream.labels ReplyRd.scan
  congr 1
  funext i
  cases R.obj i <;> rfl


def edges (R : Rd) : List (ChangeId × ChangeId) :=
  R.storeOrder.toList.flatMap fun i => match R.obj i with
    | none => [] | some o => o.deps.map (o.id,·)

theorem edges_eq (R : Rd) : edges R = ReplyRd.edges R := rfl


def writes (R : Rd) : List (ChangeId × WS) :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).map fun o =>
    let s := Std.HashSet.ofList (o.edits.map (·.key))
    (o.id, ⟨s,s.toList⟩)

theorem writes_eq (R : Rd) : writes R = ConflictsStream.writes R := by
  unfold writes ConflictsStream.writes ReplyRd.scan
  congr 1
  funext i
  cases R.obj i with
  | none => rfl
  | some o => simp only [Option.map_some,Option.bind_some,wsOf,ReplyRd.thinWrites]; rfl


def reads (R : Rd) (src : Repo.Src) (fo : Option (List (Nat × List String))) : List (ChangeId × RS) :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).map fun o =>
    (o.id, ⟨Std.HashSet.ofList o.reads,
      Std.HashSet.ofList (o.reads.filterMap fun q => if liveKeyQ fo q then keyPathQ src fo q else none)⟩)

theorem reads_eq (R : Rd) (src : Repo.Src) (fo : Option (List (Nat × List String))) :
    reads R src fo = ConflictsStream.reads R src fo := by
  unfold reads ConflictsStream.reads ReplyRd.scan
  congr 1
  funext i
  cases R.obj i <;> rfl


end Mochi.Foot.ConflictsMeta

namespace Mochi.Foot.ConflictsMeta
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def lookup (R : Rd) (i : Nat) : Option (Change Mochi.Impl.R) :=
  (R.obj i).map Thin.expandT

theorem lookup_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (i : Nat) :
    lookup R i = ReplyRd.findScan R (·.id == i) := by
  rw [ReplyRd.findScan_eq]
  have member : ∀ c ∈ ReplyRd.store R, ∃ j o, R.obj j = some o ∧
      c = Thin.expandT o ∧ o.id = j := by
    intro c hc
    obtain ⟨j,hj,ho⟩ := List.mem_filterMap.1 hc
    cases he : R.obj j with
    | none => simp [he] at ho
    | some o =>
      simp only [he,Option.map_some,Option.some.injEq] at ho
      exact ⟨j,o,he,ho.symm,I.chgId j o ((h.obj j).symm.trans he)⟩
  cases hf : (ReplyRd.store R).find? (·.id == i) with
  | some c =>
    obtain ⟨j,o,ho,hc,hid⟩ := member c (List.mem_of_find?_eq_some hf)
    have hpred : (c.id == i) = true := List.find?_some (p := fun x : Change Mochi.Impl.R => x.id == i) hf
    have hi : c.id = i := eq_of_beq hpred
    have hj : j = i := by simpa only [hc,Thin.expandT,hid] using hi
    rw [lookup,←hj,ho]
    exact congrArg some hc.symm
  | none =>
    cases ho : R.obj i with
    | none => simp [lookup,ho]
    | some o =>
      have hm : i ∈ R.storeOrder.toList := by
        rw [h.storeOrder]
        exact (I.ordMem i).2 (I.contains_of ((h.obj i).symm.trans ho))
      have hc : Thin.expandT o ∈ ReplyRd.store R :=
        List.mem_filterMap.2 ⟨i,hm,by simp [ho]⟩
      have hn := List.find?_eq_none.1 hf _ hc
      have hid := I.chgId i o ((h.obj i).symm.trans ho)
      exact (hn (by simpa only [Thin.expandT,hid] using beq_self_eq_true i)).elim

#print axioms lookup_eq
end Mochi.Foot.ConflictsMeta

namespace Mochi.Foot.ConflictsMeta
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge Mochi.Forge.Json
def landing (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : List (ChangeId × RS)) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← lookup R i
  let W := Std.HashSet.ofList c.writes
  let wit := ConflictsStream.stale SW (Std.HashSet.ofList (M.takeWhile (· != i))) c
    (reachAt es (descendingEdges es) c.id (ancOf adj n c.id))
  let res := if Flag.stale ∈ fs then ConflictsStream.resolved SR (Std.HashSet.ofList M) c.id
    (witInfo src fo wit) (checkedReach es adj n (descendingEdges es)) else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f,_) => W.contains (fileKey f)) ||
    dr.any (fun (f,cs) => W.contains (fileKey f) && cs.contains c.id) ||
    (W.contains treePath && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := ResolveItems.openCached fs staleOpen cf dr tc c W
  pure ⟨s!"L{i}",isOpen,
    .obj [("id",.str s!"L{i}"),("kind",.str "landing"),("change",.num i),
      ("workspace",.str c.info.agent),("flags",.arr (fs.map fun f => .str (flagName f))),
      ("stale",ConflictsStream.staleJson src fo L wit),("open",.bool isOpen),
      ("resolved_by",match res with | some r => .num r | none => .null),
      ("open_by",.arr (ob.map .str))],
    [s!"L{i} flagged: {ConflictsStream.label L i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j,qs) => s!"  stale: {ConflictsStream.label L j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landing_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : List (ChangeId × RS)) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landing R L SW SR src fo cf dr tc es adj n M i fs =
      ConflictsStream.landing R L SW SR src fo cf dr tc es adj n M i fs := by
  unfold landing ConflictsStream.landing
  rw [lookup_eq h I i]
  rfl
#print axioms landing_eq
end Mochi.Foot.ConflictsMeta

namespace Mochi.Foot.ConflictsMeta
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

def targetFilter (tree : List Tree.Op) (fs : List Nat) : List Nat :=
  let groups := TreeK.groups tree
  fs.filter fun f => TreeK.placeOfF groups f == some none

theorem targetFilter_eq (tree : List Tree.Op) (fs : List Nat) :
    targetFilter tree fs = LandDrops.targetFilter tree fs := by
  simp only [targetFilter,LandDrops.targetFilter,TreeK.placeOfF_eq]

#print axioms targetFilter_eq
end Mochi.Foot.ConflictsMeta

namespace Mochi.Foot.ConflictsMeta
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def written (R : Rd) (q : Nat → Bool) : List Nat :=
  let ms := Std.HashSet.ofList R.main.toList
  dedupH (R.storeOrder.toList.flatMap fun i => match R.obj i with
    | none => []
    | some o => if ms.contains o.id then
        ((o.edits.map (·.key)).filterMap keyInode).filter q else [])

theorem written_eq (R : Rd) (q : Nat → Bool) : written R q = ReplyRd.written R q := by
  unfold written ReplyRd.written ReplyRd.flatScan
  dsimp only
  apply congrArg Agent.dedupH
  apply Mochi.Impl.Fast.flatMap_congr'
  intro i hi
  cases ho : R.obj i with
  | none => rfl
  | some o => simp only [ReplyRd.thinWrites]; rfl

end Mochi.Foot.ConflictsMeta

namespace Mochi.Foot.ConflictsMeta
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def labelsKeys (cache : KeyCache) (R : Rd) : List (ChangeId × Meta) :=
  R.storeOrder.toList.filterMap fun i =>
    (readKeysCache R.obj cache i).map fun m => (m.id,m.info)

theorem labelsKeys_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    labelsKeys cache R = labels R := by
  unfold labelsKeys labels
  rw [KeyCache.read_eq cache R hc]
  congr 1
  funext i
  dsimp only
  cases R.obj i <;> rfl

def writesKeys (cache : KeyCache) (R : Rd) : List (ChangeId × WS) :=
  R.storeOrder.toList.filterMap fun i =>
    (readKeysCache R.obj cache i).map fun m =>
      let s := Std.HashSet.ofList (expandWriteRuns m.writes)
      (m.id,⟨s,s.toList⟩)

theorem writesKeys_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    writesKeys cache R = writes R := by
  unfold writesKeys writes
  rw [KeyCache.read_eq cache R hc]
  congr 1
  funext i
  dsimp only
  cases R.obj i with
  | none => rfl
  | some o => simp only [Option.map_some,changeKeys,expandWriteRuns_eq]

def edgesKeys (cache : KeyCache) (R : Rd) : List (ChangeId × ChangeId) :=
  R.storeOrder.toList.flatMap fun i => match readKeysCache R.obj cache i with
    | none => [] | some m => m.deps.map (m.id,·)

theorem edgesKeys_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    edgesKeys cache R = edges R := by
  unfold edgesKeys edges
  rw [KeyCache.read_eq cache R hc]
  congr 1
  funext i
  dsimp only
  cases R.obj i <;> rfl

#print axioms labelsKeys_eq
#print axioms writesKeys_eq
#print axioms edgesKeys_eq
end Mochi.Foot.ConflictsMeta
