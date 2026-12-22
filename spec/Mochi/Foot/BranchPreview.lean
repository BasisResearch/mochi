import Mochi.Shell.TreeQueryFlat

/-! A landing based on an old change still has that change as its only
parent. Its preview can inherit unwritten file rows from that snapshot
even if other landings intervened. A merge cannot use this certificate. -/
namespace Mochi.Foot.BranchPreview
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Disk

def parent (cache : KeyCache) (R : Rd) : Option FlatParent := do
  let h :: _ := R.main.toList.reverse | none
  let [n] := cachedDeps cache R h | none
  if h = n then none else return ⟨h, n, Std.HashSet.ofList (snapshotWrites cache R h)⟩

theorem inherit_file {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (fr : FlatParent)
    (hf : parent cache R = some fr) (p : Path)
    (hw : fr.writes.contains p = false) :
    st.snapAt fr.child p = st.snapAt fr.parent p := by
  unfold parent at hf
  cases hr : R.main.toList.reverse with
  | nil => simp [hr] at hf
  | cons h rest =>
    cases hd : cachedDeps cache R h with
    | nil => simp [hr,hd] at hf
    | cons n ds =>
      cases ds with
      | cons => simp [hr,hd] at hf
      | nil =>
        by_cases ne : h = n
        · subst n; simp [hr,hd] at hf
        simp [hr,hd,ne] at hf
        subst fr
        have hm : st.main.toList = rest.reverse ++ [h] := by
          simpa [hR.main] using congrArg List.reverse hr
        have dep : ((st.changes[h]?).map (·.deps)).getD [] = [n] := by
          simpa only [cachedDeps_eq cache R hc,readDeps,hR.obj] using hd
        obtain ⟨o,ho⟩ := FState.get_of_contains (I.mainReg h (by rw [hm]; simp))
        have miss : p ∉ snapshotWrites cache R h := by
          simpa [Std.HashSet.contains_ofList] using hw
        rw [snapshotWrites_eq cache R hc] at miss
        have unwritten : p ∉ st.writesOf h := by
          intro hp
          rw [I.mem_writesOf ho p] at hp
          have keys : (st.expandChange o).writes = o.edits.map (·.key) :=
            expandEdits_paths o _ [] o.edits
          rw [keys] at hp
          exact miss (by simpa only [wrtOf,hR.obj,ho] using hp)
        change st.snapAt h p = st.snapAt n p
        rw [← frozen_load hl I p h,← frozen_load hl I p n]
        unfold frozenSnaps
        rw [hm,List.foldl_append]
        let m := rest.reverse.foldl (frozenStep st p) {}
        have shape : FState.ShapeOK p (m.getD n (FRC.empty p)) := by
          apply frozenList_shape st p rest.reverse {}
          intro j
          simp only [Std.HashMap.getD_empty]
          exact FState.shapeOK_empty p
        change (frozenStep st p m h).getD h (FRC.empty p) =
          (frozenStep st p m h).getD n (FRC.empty p)
        simp only [frozenStep,dep,mergeAt,Std.HashMap.getD_insert,beq_self_eq_true,ite_true,
          beq_eq_false_iff_ne.2 ne,Bool.false_eq_true,ite_false]
        exact applyOwn_no_write st h p _ shape unwritten

theorem entry_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st)
    (n f : Nat) (ids : List Nat) (hm : t.m[f]? = some ids) :
    entryParentRd R (parent cache R) t n f ids = t.entry st n f ids := by
  rw [tabEntry_eq_flat ht n f ids hm]
  unfold entryParentRd
  cases hf : parent cache R with
  | none => exact (flatCurrentRd_eq I hR n f).trans (flatFileRd_eq I hR n f)
  | some fr =>
    dsimp only
    split
    · next hw =>
      have he := inherit_file hl I hR cache hc fr hf (fileKey f) hw.2.2
      change some ids = flatOf st n f
      rw [hw.1]
      unfold flatOf
      rw [he,hw.2.1]
      exact (ht f ids hm).symm
    · exact (flatCurrentRd_eq I hR n f).trans (flatFileRd_eq I hR n f)

def advance (cache : KeyCache) (R : Rd) (tab : Option TabI) : Option TabI :=
  match R.main.back?, tab with
  | some n, some t =>
    if n == t.c then some t else
      some ⟨n,stepParentL R (parent cache R) t n t.m.toList {}⟩
  | _, _ => advanceFlatParentRaw cache R tab

theorem advance_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab)
    (g : Tree.Op → Tree.Op) :
    advance cache (TreeReadMap.reader g R) tab =
      advanceFlatParentRaw cache (TreeReadMap.reader g R) tab := by
  have hm : (TreeReadMap.reader g R).main = R.main := rfl
  have hf : parent cache (TreeReadMap.reader g R) = parent cache R := rfl
  unfold advance
  rw [hm]
  cases hn : R.main.back? with
  | none => rfl
  | some n =>
    cases tab with
    | none => rfl
    | some t =>
      have valid := ht t rfl
      have rows (xs : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat))
          (hv : ∀ x ∈ xs, t.m[x.1]? = some x.2) :
          stepParentL R (parent cache R) t n xs m = t.stepL st n xs m := by
        induction xs generalizing m with
        | nil => rfl
        | cons x xs ih =>
          simp only [stepParentL,TabI.stepL]
          rw [entry_eq hl I hR cache hc t valid n _ _ (hv _ List.mem_cons_self)]
          exact ih _ (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      have he := rows t.m.toList {} (fun _ h => Std.HashMap.mem_toList_iff_getElem?_eq_some.1 h)
      simp only [advanceFlatParentRaw,hm,hn,hf,TreeReadMap.parentEntries,he,
        TreeReadMap.parentStep,stepParentRd_eq hl I hR cache hc t valid,TabI.step]

/-- A metered evaluation of the matching single-parent case. Only the
written keys call flatCurrentRd. Its internal graph costs are separate. -/
def measured (R : Rd) (fr : FlatParent) :
    List (Nat × List Nat) → Std.HashMap Nat (List Nat) → Std.HashMap Nat (List Nat) × Nat
  | [], m => (m, 0)
  | (f,ids)::xs, m =>
    if fr.writes.contains (fileKey f) then
      let next := match flatCurrentRd R fr.child f with
        | some ds => m.insert f ds
        | none => m
      let r := measured R fr xs next
      (r.1, r.2 + 1)
    else measured R fr xs (m.insert f ids)

theorem measured_eq (R : Rd) (fr : FlatParent) (t : TabI) (ht : fr.parent = t.c)
    (xs : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat)) :
    measured R fr xs m =
      (stepParentL R (some fr) t fr.child xs m,
        (xs.filter fun x => fr.writes.contains (fileKey x.1)).length) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨f,ids⟩
    cases hw : fr.writes.contains (fileKey f) <;>
      simp [measured,stepParentL,entryParentRd,ht,hw,ih]
    cases flatCurrentRd R fr.child f <;> rfl

theorem no_rebuild (R : Rd) (fr : FlatParent) (xs : List (Nat × List Nat))
    (m : Std.HashMap Nat (List Nat))
    (h : ∀ x ∈ xs, fr.writes.contains (fileKey x.1) = false) :
    (measured R fr xs m).2 = 0 := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [measured,h _ List.mem_cons_self,Bool.false_eq_true,ite_false]
    exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

#print axioms measured_eq
#print axioms no_rebuild
#print axioms inherit_file
#print axioms advance_eq
end Mochi.Foot.BranchPreview

