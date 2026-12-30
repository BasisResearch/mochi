import Mochi.Foot.ConflictsDrops

/-! An L-only request with no conflicted landing rows cannot observe the
file-item constructors or their conflict contexts. Keep complete landing
records and the original order, including unknown and duplicate IDs. -/
namespace Mochi.Foot.ResolveStaleItems
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

theorem landing_id (R L SW SR src fo cf dr tc es adj n M i fs it)
    (h : ConflictsMeta.landing R L SW SR src fo cf dr tc es adj n M i fs = some it) :
    it.id = s!"L{i}" := by
  unfold ConflictsMeta.landing at h
  cases hc : ConflictsMeta.lookup R i with
  | none => simp [hc] at h
  | some c =>
    simp only [hc,bind,Option.bind,Option.pure_def,Option.some.injEq] at h
    rw [← h]

theorem landing_no_conflict (R L SW SR src fo cf dr tc es adj n M i fs)
    (h : Flag.conflicted ∉ fs) :
    ConflictsMeta.landing R L SW SR src fo [] [] [] es adj n M i fs =
      ConflictsMeta.landing R L SW SR src fo cf dr tc es adj n M i fs := by
  unfold ConflictsMeta.landing
  cases ConflictsMeta.lookup R i with
  | none => rfl
  | some c => simp only [Option.bind_some,h,decide_false,Bool.false_and,Bool.or_false,
      ResolveItems.openCached,ite_false]

def all (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) : List Item :=
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labelsKeys cache R
  let fo := Repo.files src
  let cf := ConflictsBound.conflictFiles R
  let dr := ConflictsDrops.dropped cache R
  let tc := treeConflicts src.tree
  let es := ConflictsMeta.edgesKeys cache R
  let adj := adjOf es
  let SW := ConflictsMeta.writesKeys cache R
  let SR := ConflictReadPaths.reads R src fo
  cf.map (fun (f,p) => fileItem f p) ++ tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f,cs) => ConflictsStream.droppedItem R L src f cs) ++
    rows.filterMap fun (i,fs) => ConflictsMeta.landing R L SW SR src fo cf dr tc es adj
      (L.length+1) R.main.toList i fs

theorem all_eq (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) :
    .ok (all cache R rows) = ConflictsDrops.items cache R rows := by
  cases rows <;> simp only [all,ConflictsDrops.items,List.filterMap_nil,List.append_nil,List.append_assoc,
    ConflictReadPaths.indexedPath_eq,ConflictLazyReads.landingWith_eq,Thunk.get]

def items (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) (ids : List String) :
    Except String (List Item) :=
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labelsKeys cache R
  let fo := Repo.files src
  let es := ConflictsMeta.edgesKeys cache R
  let adj := adjOf es
  let SW := ConflictsMeta.writesKeys cache R
  let SR := ConflictReadPaths.reads R src fo
  .ok ((namedRows ids rows).filterMap fun (i,fs) =>
    ConflictsMeta.landing R L SW SR src fo [] [] [] es adj (L.length+1) R.main.toList i fs)

theorem items_eq (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) (ids : List String)
    (h : staleOnlyL ids rows = true) :
    items cache R rows ids =
      (ConflictsDrops.items cache R (namedRows ids rows)).map (fun its => its.filter fun it => ids.contains it.id) := by
  have hh := h
  simp only [staleOnlyL,Bool.and_eq_true] at hh
  obtain ⟨hL,hrows⟩ := hh
  rw [← all_eq]
  simp only [Except.map,all,List.filter_append,
    filter_F_nil ids hL (fun x : Nat × List String => fileItem x.1 x.2) (fun (f,p) => ⟨f,rfl⟩),
    filter_F_nil ids hL (treeItem (ReplyRd.src R [])) (fun f => ⟨f,rfl⟩),
    filter_F_nil ids hL (fun x : Nat × List ChangeId => ConflictsStream.droppedItem R (ConflictsMeta.labelsKeys cache R) (ReplyRd.src R []) x.1 x.2) (fun (f,cs) => ⟨f,rfl⟩),List.nil_append]
  rw [← ResolveNamed.named_landing_rows ids _ _ (fun i fs it hi => landing_id _ _ _ _ _ _ _ _ _ _ _ _ _ i fs it hi)]
  simp only [namedRows,List.filter_filter,Bool.and_self]
  unfold items
  dsimp only
  congr 1
  apply filterMap_congrS
  intro ⟨i,fs⟩ hm
  have hc : Flag.conflicted ∉ fs := by
    have := List.all_eq_true.mp hrows _ hm
    simpa using this
  exact landing_no_conflict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc

#print axioms landing_id
#print axioms landing_no_conflict
#print axioms all_eq
#print axioms items_eq
end Mochi.Foot.ResolveStaleItems
