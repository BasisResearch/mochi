import Mochi.Hot.DeclMarks
import Mochi.Hot.DeclLinesCached
import Mochi.Hot.DeclSkip
namespace Mochi.Impl.Agent.DeclSkipVerts
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

theorem flatten_mem {E : Env} {s : FL} {ids : List Nat} (h : FL.flatten E s = some ids)
    {i : Nat} (hi : i ∈ ids) : s.verts.contains i = true := by
  unfold FL.flatten at h
  split at h
  · cases h
  · cases ho : FL.order E s with
    | none => simp [ho] at h
    | some ord =>
      simp only [ho] at h
      split at h
      · cases h
        simp only [FL.liveOf, Array.toList_map] at hi
        obtain ⟨p, hp, he⟩ := List.mem_map.1 hi
        obtain ⟨_, ha⟩ := List.mem_filter.1 hp
        cases he
        simp only [FL.alive, Bool.and_eq_true] at ha
        exact ha.1
      · cases h

theorem mapM_support {α β : Type} (f : α → Option β) : ∀ (xs : List α) (ys : List β),
    xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by cases h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some z =>
      cases hs : xs.mapM f with
      | none => simp [hx, hs] at h
      | some zs =>
        simp only [hx, hs, Option.bind_some, Option.map_some] at h
        cases h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨a, ha, he⟩ := mapM_support f xs zs hs y hy
          exact ⟨a, List.mem_cons_of_mem x ha, he⟩

theorem lines_mem (v : FView) (f : Tree.Inode) {ls : List (Nat × ByteArray)}
    (h : v.fileLinesA f = some ls) (x : Nat × ByteArray) (hx : x ∈ ls) :
    x.1 ∈ (v.get (fileKey f)).asLines.verts.toList := by
  unfold FView.fileLinesA at h
  cases hf : FL.flatten v.env (v.get (fileKey f)).asLines with
  | none => simp [hf] at h
  | some ids =>
    simp only [hf, Option.bind_some] at h
    obtain ⟨i, hi, he⟩ := mapM_support (fun y => v.texts[y]?.map (fun b => (y, b))) ids ls h x hx
    have hxid : i = x.1 := by
      cases hb : v.texts[i]? with
      | none => simp [hb] at he
      | some b => simpa only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] using congrArg (Option.map Prod.fst) he
    rw [← hxid]
    exact Std.TreeSet.mem_toList.2 (Std.TreeSet.contains_iff_mem.1 (flatten_mem hf hi))

def touches (v : FView) (c : Change R) : Bool :=
  let ids := Std.HashSet.ofList (touched c)
  (livePairs v).any fun (f, p) => Search.isLeanPath p &&
    (v.get (fileKey f)).asLines.verts.toList.any ids.contains

theorem clear (v : FView) (c : Change R) (h : touches v c = false) : DeclSkip.touches v c = false := by
  unfold touches at h
  unfold DeclSkip.touches
  apply List.any_eq_false.2
  intro fp hp
  obtain ⟨f, p⟩ := fp
  by_cases hl : Search.isLeanPath p = true
  · have hv := (List.any_eq_false.1 h) (f, p) hp
    simp only [hl, Bool.true_and] at hv ⊢
    cases hf : v.fileLinesA f with
    | none => simp [hf]
    | some ls =>
      simp only [hf, Option.getD_some]
      apply Bool.eq_false_iff.1
      apply List.any_eq_false.2
      intro x hx
      have hm := lines_mem v f hf x hx
      exact List.any_eq_false.1 (Bool.eq_false_iff.2 hv) x.1 hm
  · simp [hl]

def reads (v : FView) (c : Change R) (span : List String → List Nat → List Nat) : List (Nat × String) :=
  if c.edits.isEmpty then [] else
  if touches v c then declReadsIndexed v c span else []

theorem reads_eq (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    reads v c span = DeclSkip.reads v c span := by
  unfold reads DeclSkip.reads
  split
  · rfl
  · split
    · exact (declReadsIndexed_eq v c span).trans (DeclSkip.indexed_eq v c span).symm
    · next hn =>
      have hc := clear v c (Bool.eq_false_iff.2 hn)
      simp only [DeclSkip.indexed, hc, Bool.false_eq_true, ↓reduceIte]

@[csimp] theorem reads_eq_verts : @DeclSkip.reads = @reads := by
  funext v c span
  exact (reads_eq v c span).symm

#print axioms reads_eq
end Mochi.Impl.Agent.DeclSkipVerts
