import Mochi.Hot.ResolveOwn

/-! Prepare writer/reachability indexes only for selected inodes that are gone. -/
namespace Mochi.Impl.Agent.OwnSparse
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def indexed (src : Repo.Src) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  let fs := (writtenInodesF src q).filter (gone src)
  match fs with
  | [] => []
  | _ =>
    let L := landedF src
    let W := ResolveDrops.writers L
    let es := depPairs src.store
    let adj := adjOf es
    let n := src.store.length + 1
    let rs : List (ChangeId × Std.HashSet Nat × List String) :=
      L.map fun r => (r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r)
    fs.filterMap fun f =>
      let ss := ((rs.filter (settlesOwn f)).map (·.1)).map fun a => (a, pastF adj n a)
      match ((W.getD (fileKey f) []).filter fun c =>
          !ss.any fun (a, p) => reachOf es a p c.id).map (·.id) with
      | [] => none
      | cs => some (f, cs)

theorem indexed_eq (src : Repo.Src) (q : Nat → Bool) :
    indexed src q = ResolveOwn.indexed src q := by
  unfold indexed ResolveOwn.indexed
  dsimp only
  split
  · next h =>
    rw [← List.filterMap_filter]
    simp only [h, List.filterMap_nil]
  · rw [List.filterMap_filter]
    rfl

def own (src : Repo.Src) (c : Change R) : List (Nat × List ChangeId) :=
  let G := TreeK.groups src.tree
  if !(dedupH ((c.writes.filterMap keyInode) ++ rmInodes c)).any
      (fun f => TreeK.placeOfF G f == some none) then [] else
  let w : Std.HashSet Path := Std.HashSet.ofList c.writes
  let rm : Std.HashSet Nat := Std.HashSet.ofList (rmInodes c)
  indexed src fun f => w.contains (fileKey f) || rm.contains f

theorem own_eq (src : Repo.Src) (c : Change R) : own src c = ResolveOwn.own src c := by
  unfold own
  simp only [TreeK.placeOfF_eq]
  split
  · next hn =>
    have hz : (dedupH ((c.writes.filterMap keyInode) ++ rmInodes c)).any (fun f => gone src f) = false := by
      simpa only [Bool.not_eq_true', gone] using hn
    have hclear := List.any_eq_false.1 hz
    unfold ResolveOwn.own ResolveOwn.indexed
    dsimp only
    symm
    apply List.filterMap_eq_nil_iff.2
    intro f hf
    have hq : ((Std.HashSet.ofList c.writes).contains (fileKey f) ||
        (Std.HashSet.ofList (rmInodes c)).contains f) = true := by
      simp only [writtenInodesF, dedupH_eq, List.mem_eraseDups, List.mem_flatMap,
        List.mem_filter] at hf
      obtain ⟨d, _, _, hq⟩ := hf
      exact hq
    have hm : f ∈ c.writes.filterMap keyInode ++ rmInodes c := by
      simp only [Std.HashSet.contains_ofList, Bool.or_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hq
      rcases hq with hw | hr
      · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨fileKey f, hw, keyInode_fileKey f⟩)
      · exact List.mem_append_right _ hr
    have hm' : f ∈ dedupH (c.writes.filterMap keyInode ++ rmInodes c) := by
      simpa only [dedupH_eq, List.mem_eraseDups] using hm
    simp only [hclear f hm', Bool.false_eq_true, ↓reduceIte]
  · simp only [ResolveOwn.own, indexed_eq]

def ownCheap (src : Repo.Src) (c : Change R) : List (Nat × List ChangeId) :=
  if c.edits.isEmpty then [] else own src c

theorem ownCheap_eq (src : Repo.Src) (c : Change R) :
    ownCheap src c = ResolveOwn.ownCheap src c := by
  simp only [ownCheap, ResolveOwn.ownCheap, own_eq]

@[csimp] theorem ownCheap_eq_sparse : @ResolveOwn.ownCheap = @ownCheap := by
  funext src c
  exact (ownCheap_eq src c).symm

#print axioms indexed_eq
#print axioms ownCheap_eq_sparse
end Mochi.Impl.Agent.OwnSparse
