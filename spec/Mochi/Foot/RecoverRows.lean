import Mochi.Foot.SelectedColdRows
import Mochi.Foot.ForkFlags
import Mochi.Foot.ColdWriterCache

/-! Extend a certified flags prefix by checking only the landings after it.
Historical rows retain their original meaning when the canonical store grows. -/
namespace Mochi.Foot.RecoverRows
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def ids (xs : List ChangeId) : List String := xs.map fun i => s!"L{i}"

theorem named_ids (xs : List ChangeId) (i : ChangeId) :
    SelectedColdRows.named (ids xs) i = true ↔ i ∈ xs := by
  simp only [SelectedColdRows.named,ids,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨j,hj,h⟩
    have he : toString j = toString i := by
      simpa only [String.append_right_inj] using h
    exact (Nat.repr_injective he) ▸ hj
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem suffix_filter (S : List (Change Mochi.Impl.R)) (M : List ChangeId)
    (hn : M.Nodup) (m : Nat) :
    (flagTab S M).filter (fun x => SelectedColdRows.named (ids (M.drop m)) x.1) =
      (((M.drop m).zipIdx (M.take m).length).flatMap fun (i,k) => rowOf i (stepFlags S M k)) := by
  have hd : ∀ i ∈ M.take m, ∀ j ∈ M.drop m, i ≠ j := by
    have h := hn
    rw [←List.take_append_drop m M,List.nodup_append] at h
    exact h.2.2
  rw [flagTab_take_append,List.filter_append]
  have hp : (flagTab S (M.take m)).filter
      (fun x => SelectedColdRows.named (ids (M.drop m)) x.1) = [] := by
    unfold flagTab
    rw [List.filter_flatMap]
    apply List.flatMap_eq_nil_iff.mpr
    intro x hx
    rw [SelectedColdRows.filter_row]
    have hmem := List.fst_mem_of_mem_zipIdx hx
    have hfalse : SelectedColdRows.named (ids (M.drop m)) x.1 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hd x.1 hmem x.1 ((named_ids _ _).mp h) rfl
    simp only [hfalse,Bool.false_eq_true,ite_false]
  rw [hp,List.nil_append,List.filter_flatMap]
  apply Mochi.Impl.Agent.flatMap_congr'
  intro x hx
  rw [SelectedColdRows.filter_row]
  have hm := List.fst_mem_of_mem_zipIdx hx
  rw [(named_ids _ _).mpr hm]
  rfl

/-- Failure keeps the old fallback. Success returns the complete flags table. -/
def extend (cache : KeyCache) (R : Rd) (m : Nat)
    (before : List (ChangeId × List Flag)) : Option (List (ChangeId × List Flag)) := do
  unless m ≤ R.main.size do none
  let after ← SelectedColdRows.cold cache R (ids (R.main.toList.drop m))
  pure (before ++ after)

theorem extend_sound {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (m : Nat)
    (before rs : List (ChangeId × List Flag))
    (hp : before = flagTab (storeOf st) ((mainOf st).take m))
    (hr : extend cache R m before = some rs) : TabOK st rs := by
  by_cases hm : m ≤ R.main.size
  · simp only [extend,hm,↓reduceIte,pure] at hr
    cases hs : SelectedColdRows.cold cache R (ids (R.main.toList.drop m)) with
    | none => simp [hs] at hr
    | some after =>
      simp only [hs,bind,Option.bind,Option.some.injEq,pure] at hr
      obtain ⟨hOK,he⟩ := SelectedColdRows.cold_sound hl I hR cache hc _ _ hs
      refine ⟨hOK.1,?_⟩
      rw [←hr,hp,he,hR.main]
      simp only [mainOf]
      rw [suffix_filter _ _ I.mainNodup]
      exact (flagTab_take_append _ _ _).symm
  · simp [extend,hm] at hr

#print axioms named_ids
#print axioms suffix_filter
#print axioms extend_sound

/-- Share ordered writers across both recovery routes. A kept prefix selects
only its missing rows. Unsupported prefixes retain the complete cold checker. -/
@[noinline] def recover (cache : KeyCache) (R : Rd)
    (seed : Option (Nat × List (ChangeId × List Flag))) :
    Option (List (ChangeId × List Flag)) :=
  let source := ColdWriterCache.prepare cache R
  (seed.bind fun (m,rows) => extend cache source m rows).orElse
    (fun _ => ForkFlags.cold cache source)

theorem recover_sound {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R)
    (seed : Option (Nat × List (ChangeId × List Flag)))
    (hp : ∀ m rows, seed = some (m,rows) →
      rows = flagTab (storeOf st) ((mainOf st).take m))
    (rs : List (ChangeId × List Flag)) (hr : recover cache R seed = some rs) : TabOK st rs := by
  unfold recover at hr
  rw [ColdWriterCache.prepare_eq hR cache hc] at hr
  cases seed with
  | none =>
    simp only [Option.bind_none,Option.orElse] at hr
    rw [ForkFlags.cold_eq] at hr
    exact ColdKeysTasks.cold_sound hl I hR cache hc rs hr
  | some seed =>
    obtain ⟨m,rows⟩ := seed
    simp only [Option.bind_some] at hr
    cases he : extend cache R m rows with
    | none =>
      simp only [he,Option.orElse] at hr
      rw [ForkFlags.cold_eq] at hr
      exact ColdKeysTasks.cold_sound hl I hR cache hc rs hr
    | some after =>
      simp only [he,Option.orElse,Option.some.injEq] at hr
      subst rs
      exact extend_sound hl I hR cache hc m rows after (hp m rows rfl) he

#print axioms recover_sound
end Mochi.Foot.RecoverRows
