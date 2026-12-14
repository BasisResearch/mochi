import Mochi.Foot.FlatBootKeys

/-! Carry a flat table through a one-parent snapshot even when an earlier
fork made the conservative global headIs shortcut unavailable. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure FlatParent where
  child : Nat
  parent : Nat
  writes : Std.HashSet Path

def flatParent (cache : KeyCache) (R : Rd) : Option FlatParent :=
  match R.main.toList.reverse with
  | h::n::_ =>
    if h = n then none else
    if cachedDeps cache R h = [n] then
      some ⟨h,n,Std.HashSet.ofList (snapshotWrites cache R h)⟩
    else none
  | _ => none

theorem flatParent_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (fr : FlatParent)
    (hf : flatParent cache R = some fr) (p : Path)
    (hw : fr.writes.contains p = false) :
    st.snapAt fr.child p = st.snapAt fr.parent p := by
  unfold flatParent at hf
  cases hr : R.main.toList.reverse with
  | nil => simp only [hr] at hf; cases hf
  | cons h rest =>
    cases rest with
    | nil => simp only [hr] at hf; cases hf
    | cons n xs =>
      simp only [hr] at hf
      split at hf
      · cases hf
      · next hne =>
        split at hf
        · next hdeps =>
          cases hf
          have hm : st.main.toList = xs.reverse ++ [n,h] := by
            have q := congrArg List.reverse hr
            simpa [hR.main,List.reverse_cons,List.append_assoc] using q
          have hd : ((st.changes[h]?).map (·.deps)).getD [] = [n] := by
            simpa only [cachedDeps_eq cache R hc,readDeps,hR.obj] using hdeps
          have hh : h ∈ st.main.toList := by rw [hm]; simp
          obtain ⟨o,ho⟩ := FState.get_of_contains (I.mainReg h hh)
          have hnot : p ∉ snapshotWrites cache R h := by
            simpa [Std.HashSet.contains_ofList] using hw
          rw [snapshotWrites_eq cache R hc] at hnot
          have hnwrite : p ∉ st.writesOf h := by
            intro hp
            rw [I.mem_writesOf ho p] at hp
            have he : (st.expandChange o).writes = o.edits.map (·.key) :=
              expandEdits_paths o _ [] o.edits
            rw [he] at hp
            exact hnot (by simpa only [wrtOf,hR.obj,ho] using hp)
          exact snapshot_parent_no_write hl I xs.reverse n h hm hne hd p hnwrite
        · cases hf

def entryParentRd (R : Rd) (fr : Option FlatParent) (t : TabI)
    (n f : Nat) (ids : List Nat) : Option (List Nat) :=
  match fr with
  | some p =>
    if n = p.child ∧ p.parent = t.c ∧ p.writes.contains (fileKey f) = false then
      some ids else flatCurrentRd R n f
  | none => flatCurrentRd R n f

theorem entryParentRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st)
    (n f : Nat) (ids : List Nat) (hm : t.m[f]? = some ids) :
    entryParentRd R (flatParent cache R) t n f ids = t.entry st n f ids := by
  rw [tabEntry_eq_flat ht n f ids hm]
  unfold entryParentRd
  cases hf : flatParent cache R with
  | none => exact (flatCurrentRd_eq I hR n f).trans (flatFileRd_eq I hR n f)
  | some fr =>
    dsimp only
    split
    · next hw =>
      have he := flatParent_sound hl I hR cache hc fr hf (fileKey f) hw.2.2
      change some ids = flatOf st n f
      rw [hw.1]
      unfold flatOf
      rw [he,hw.2.1]
      exact (ht f ids hm).symm
    · exact (flatCurrentRd_eq I hR n f).trans (flatFileRd_eq I hR n f)

def stepParentL (R : Rd) (fr : Option FlatParent) (t : TabI) (n : Nat) :
    List (Nat × List Nat) → Std.HashMap Nat (List Nat) → Std.HashMap Nat (List Nat)
  | [], m => m
  | (f,ids)::xs, m => stepParentL R fr t n xs
      (match entryParentRd R fr t n f ids with
       | some d => m.insert f d
       | none => m)

theorem stepParentL_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st) (n : Nat) :
    ∀ (xs : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat)),
      (∀ p ∈ xs, t.m[p.1]? = some p.2) →
      stepParentL R (flatParent cache R) t n xs m = t.stepL st n xs m := by
  intro xs
  induction xs with
  | nil => intro m h; rfl
  | cons p xs ih =>
    intro m h
    obtain ⟨f,ids⟩ := p
    simp only [stepParentL,TabI.stepL]
    rw [entryParentRd_eq hl I hR cache hc t ht n f ids (h _ List.mem_cons_self)]
    exact ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))

def stepParentRd (cache : KeyCache) (R : Rd) (t : TabI) (n : Nat) : TabI :=
  ⟨n,stepParentL R (flatParent cache R) t n t.m.toList {}⟩

theorem stepParentRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st) (n : Nat) :
    stepParentRd cache R t n = t.step st n := by
  unfold stepParentRd TabI.step
  exact congrArg (TabI.mk n) (stepParentL_eq hl I hR cache hc t ht n t.m.toList {}
    (fun p hp => Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hp))

def advanceFlatParentRaw (cache : KeyCache) (R : Rd) (tab : Option TabI) : Option TabI :=
  match R.main.back? with
  | none => tab
  | some n => match tab with
    | none => some (buildFlatTab R n)
    | some t => if n == t.c then some t else some (stepParentRd cache R t n)

theorem advanceFlatParentRaw_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    advanceFlatParentRaw cache R tab = advanceFlatRd cache R tab := by
  rw [advanceFlatRd_eq hl I hR cache hc tab ht]
  unfold advanceFlatParentRaw advanceFlatModel
  rw [hR.main]
  cases hn : st.main.back? with
  | none => rfl
  | some n =>
    cases tab with
    | none => dsimp only; rw [buildFlatTab_eq I hR]
    | some t =>
      dsimp only
      split
      · rfl
      · rw [stepParentRd_eq hl I hR cache hc t (ht t rfl) n]

@[noinline] def advanceFlatParent (cache : KeyCache) (R : Rd) (tab : Option TabI) : Option TabI :=
  advanceFlatParentRaw cache (snapshotKeysReader cache R) tab

theorem advanceFlatParent_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    advanceFlatParent cache R tab = advanceFlatKeys cache R tab := by
  rw [advanceFlatParent,snapshotKeysReader_eq hl I hR cache hc,
    advanceFlatParentRaw_eq hl I hR cache hc tab ht,advanceFlatKeys_eq hl I hR cache hc]

theorem advanceFlatParent_ok {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    TabIFor st (advanceFlatParent cache R tab) := by
  rw [advanceFlatParent_eq hl I hR cache hc tab ht,advanceFlatKeys_eq hl I hR cache hc]
  exact advanceFlatRd_ok hl I hR cache hc tab ht

#print axioms flatParent_sound
#print axioms advanceFlatParent_eq
end Mochi.Foot
