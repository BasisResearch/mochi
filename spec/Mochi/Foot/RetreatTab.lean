import Mochi.Foot.FramedSnapshots
import Mochi.Foot.FlatAdvance

/-! # C27-R-mapped-refresh: the published table, moved back to an earlier base

The daemon publishes a `TabI` for main's head, and a refresh whose workspace is
already at head gets both of its views from it for nothing. A workspace whose
main has MOVED gets the head side free and pays one pass over the base view
(`buildFlatTab`), which on a production clone is the whole difference between
the two cases: 64.1 s at base=head against 85.2 s five changes behind.

It need not pay it. A file's line ids at an ancestor are its ids at a
descendant when no change in between wrote that key, so the published table can
be moved back: keep every entry, and read at the base only the files whose key a
change in between wrote. For a workspace a few changes behind that is a handful
of files instead of 3,833.

The frame this needs is the one `snapshot_parent_no_write` states for main's
LAST change, generalised to any position (`snapshot_parent_no_write_mid`: a
change anywhere in main, with one dependency, does not move a key it did not
write) and then chained (`retreat_chain`). `retreat` is the reader's
certificate for that chain -- every change after the base has exactly one
dependency, the one before it, and here is the union of what they wrote -- read
through the same key cache the framed planner already uses.

LIMIT, stated rather than hidden: a MERGE in the window has two dependencies, so
the chain check declines and the caller builds the base table instead. On a main
that merges every few changes that is a real fraction of the cases; closing it
means a frame for a merge, which is not the same lemma (a merge joins both
sides, so a key one side wrote moves even though the merge did not write it).
-/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
set_option maxHeartbeats 2000000

/-! ## The frame, at any position in main and along a chain -/

theorem frozen_foldl_other (st : FState) (p : Path) : ∀ (xs : List Nat)
    (m : Std.HashMap Nat FRC) (i : Nat), i ∉ xs →
    (xs.foldl (frozenStep st p) m).getD i (FRC.empty p) = m.getD i (FRC.empty p) := by
  intro xs
  induction xs with
  | nil => intro m i _; rfl
  | cons j xs ih =>
    intro m i hi
    have hij : i ≠ j := fun h => hi (by simp [h])
    have hx : i ∉ xs := fun h => hi (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons, ih _ i hx]
    unfold frozenStep
    rw [Std.HashMap.getD_insert]
    simp [beq_eq_false_iff_ne.2 (fun he : j = i => hij he.symm)]

/-- `snapshot_parent_no_write` for a change anywhere in main, not only its last.
`frozenStep` writes only at its own change, so the changes after this one leave
both entries as they were. -/
theorem snapshot_parent_no_write_mid {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (pre post : List Nat) (n h : Nat)
    (hm : st.main.toList = pre ++ [n,h] ++ post)
    (hd : ((st.changes[h]?).map (·.deps)).getD [] = [n])
    (p : Path) (hw : p ∉ st.writesOf h) : st.snapAt h p = st.snapAt n p := by
  have hnd : st.main.toList.Nodup := I.mainNodup
  rw [hm] at hnd
  have hsplit := (List.nodup_append).1 hnd
  have hnh : (pre ++ [n,h]).Nodup := hsplit.1
  have hdis : ∀ a ∈ pre ++ [n,h], a ∉ post := fun a ha hp => hsplit.2.2 a ha a hp rfl
  have hnpost : n ∉ post := hdis n (by simp)
  have hhpost : h ∉ post := hdis h (by simp)
  have hne : h ≠ n := by
    have h1 := (List.nodup_append).1 hnh
    have h2 : ([n,h] : List Nat).Nodup := h1.2.1
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at h2
    exact fun he => h2.1 he.symm
  rw [← frozen_load hl I p h,← frozen_load hl I p n]
  unfold frozenSnaps
  rw [hm,List.foldl_append,frozen_foldl_other st p post _ h hhpost,
    frozen_foldl_other st p post _ n hnpost,List.foldl_append]
  let m := pre.foldl (frozenStep st p) {}
  let m1 := frozenStep st p m n
  have H : ∀ j, FState.ShapeOK p (m.getD j (FRC.empty p)) := by
    apply frozenList_shape st p pre {}
    intro j
    simp only [Std.HashMap.getD_empty]
    exact FState.shapeOK_empty p
  have H1 := frozenStep_shape st p m H n
  change (frozenStep st p m1 h).getD h (FRC.empty p) = (frozenStep st p m1 h).getD n (FRC.empty p)
  unfold frozenStep
  rw [hd]
  simp only [mergeAt]
  simp only [Std.HashMap.getD_insert,beq_self_eq_true,ite_true,
    beq_eq_false_iff_ne.2 hne,Bool.false_eq_true,ite_false]
  exact applyOwn_no_write st h p (m1.getD n (FRC.empty p)) (H1 n) hw

/-- The last change of `n :: tail`. -/
def lastOf : Nat → List Nat → Nat
  | n, [] => n
  | _, c :: cs => lastOf c cs

/-- Each change in the chain depends on exactly the one before it. -/
def DepChain (st : FState) : Nat → List Nat → Prop
  | _, [] => True
  | n, c :: cs => ((st.changes[c]?).map (·.deps)).getD [] = [n] ∧ DepChain st c cs

/-- **A key no change in the chain wrote has the same snapshot at both ends.** -/
theorem retreat_chain {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (p : Path) :
    ∀ (tail : List Nat) (pre : List Nat) (n : Nat),
      st.main.toList = pre ++ n :: tail →
      DepChain st n tail →
      (∀ j ∈ tail, p ∉ st.writesOf j) →
      st.snapAt (lastOf n tail) p = st.snapAt n p := by
  intro tail
  induction tail with
  | nil => intro pre n _ _ _; rfl
  | cons c cs ih =>
    intro pre n hm hc hw
    have hstep : st.snapAt c p = st.snapAt n p := by
      refine snapshot_parent_no_write_mid hl I pre cs n c ?_ ?_ p (hw c List.mem_cons_self)
      · rw [hm]; simp
      · exact hc.1
    have hrest : st.snapAt (lastOf c cs) p = st.snapAt c p := by
      refine ih (pre ++ [n]) c ?_ hc.2 (fun j hj => hw j (List.mem_cons_of_mem _ hj))
      rw [hm]; simp
    change st.snapAt (lastOf c cs) p = st.snapAt n p
    rw [hrest, hstep]

/-! ## The reader's certificate for that chain -/

theorem not_writesOf_of_not_wrtOf {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (j : Nat) (hj : j ∈ st.main.toList) (p : Path) (hnot : p ∉ wrtOf R j) : p ∉ st.writesOf j := by
  obtain ⟨o,ho⟩ := FState.get_of_contains (I.mainReg j hj)
  intro hp
  rw [I.mem_writesOf ho p] at hp
  have he : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
  rw [he] at hp
  exact hnot (by simpa only [wrtOf,hR.obj,ho] using hp)

theorem dropWhile_head_false {α : Type} (q : α → Bool) : ∀ (l : List α) (a : α) (as : List α),
    l.dropWhile q = a :: as → q a = false := by
  intro l
  induction l with
  | nil => intro a as h; cases h
  | cons x xs ih =>
    intro a as h
    rw [List.dropWhile_cons] at h
    cases hq : q x with
    | true => simp only [hq, ite_true] at h; exact ih a as h
    | false =>
      simp only [hq, Bool.false_eq_true, ite_false, List.cons.injEq] at h
      rw [← h.1]; exact hq

def depChainRd (cache : KeyCache) (R : Rd) : Nat → List Nat → Bool
  | _, [] => true
  | n, c :: cs => (cachedDeps cache R c == [n]) && depChainRd cache R c cs

theorem depChainRd_sound {R : Rd} {st : FState} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) :
    ∀ (tail : List Nat) (n : Nat), depChainRd cache R n tail = true → DepChain st n tail := by
  intro tail
  induction tail with
  | nil => intro n _; trivial
  | cons c cs ih =>
    intro n h
    simp only [depChainRd, Bool.and_eq_true] at h
    refine ⟨?_, ih c h.2⟩
    have hd : cachedDeps cache R c = [n] := eq_of_beq h.1
    rw [cachedDeps_eq cache R hc] at hd
    simpa only [readDeps, hR.obj] using hd

structure Retreat where
  chain : List Nat
  last : Nat
  writes : Std.HashSet Path

/-- Main's changes after `n`, when each of them has exactly the one before it as
its dependency, with the union of the keys they wrote. -/
def retreat (cache : KeyCache) (R : Rd) (n : Nat) : Option Retreat :=
  match R.main.toList.dropWhile (· != n) with
  | [] => none
  | _ :: tail =>
    if depChainRd cache R n tail then
      some ⟨tail, lastOf n tail, Std.HashSet.ofList (tail.flatMap (snapshotWrites cache R))⟩
    else none

theorem retreat_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (n : Nat) (fr : Retreat)
    (hf : retreat cache R n = some fr) (p : Path) (hw : fr.writes.contains p = false) :
    st.snapAt fr.last p = st.snapAt n p := by
  have hmainEq : R.main.toList = st.main.toList := by rw [hR.main]
  unfold retreat at hf
  cases hdw : R.main.toList.dropWhile (· != n) with
  | nil => rw [hdw] at hf; cases hf
  | cons a tail =>
    rw [hdw] at hf
    dsimp only at hf
    split at hf
    · next hch =>
      cases hf
      have ha : a = n := by
        have h0 := dropWhile_head_false (· != n) R.main.toList a tail hdw
        simpa using h0
      subst ha
      have hmain : st.main.toList = R.main.toList.takeWhile (· != a) ++ a :: tail := by
        rw [← hmainEq]
        have hsplit : R.main.toList.takeWhile (fun x => x != a) ++
            R.main.toList.dropWhile (fun x => x != a) = R.main.toList :=
          List.takeWhile_append_dropWhile
        rw [hdw] at hsplit
        exact hsplit.symm
      have hdc := depChainRd_sound hR cache hc tail a hch
      have hws : ∀ j ∈ tail, p ∉ st.writesOf j := by
        intro j hj
        have hnot : p ∉ tail.flatMap (snapshotWrites cache R) := by
          simpa [Std.HashSet.contains_ofList] using hw
        have hj1 : p ∉ snapshotWrites cache R j := fun hp => hnot (List.mem_flatMap.2 ⟨j, hj, hp⟩)
        rw [snapshotWrites_eq cache R hc] at hj1
        have hjm : j ∈ st.main.toList := by rw [hmain]; simp [hj]
        exact not_writesOf_of_not_wrtOf I hR j hjm p hj1
      exact retreat_chain hl I p tail _ a hmain hdc hws
    · cases hf

/-! ## The table, moved back -/

theorem flatOf_of_snap_eq {st : FState} {a b : Nat} {f : Nat}
    (h : st.snapAt a (fileKey f) = st.snapAt b (fileKey f)) : flatOf st a f = flatOf st b f := by
  unfold flatOf
  rw [h]

def retreatEntry (R : Rd) (wr : Std.HashSet Path) (n f : Nat) (ids : List Nat) : Option (List Nat) :=
  if wr.contains (fileKey f) then flatFileRd R n f else some ids

def retreatL (R : Rd) (wr : Std.HashSet Path) (n : Nat) :
    List (Nat × List Nat) → Std.HashMap Nat (List Nat) → Std.HashMap Nat (List Nat)
  | [], m => m
  | (f,ids)::xs, m => retreatL R wr n xs
      (match retreatEntry R wr n f ids with
       | some d => m.insert f d
       | none => m)

/-- The published table, moved back to the base `n`. -/
def retreatTab (R : Rd) (wr : Std.HashSet Path) (t : TabI) (n : Nat) : TabI :=
  ⟨n, retreatL R wr n t.m.toList {}⟩

theorem retreatL_ok {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    {t : TabI} (hok : t.OK st) (wr : Std.HashSet Path) (n : Nat)
    (hfr : ∀ p, wr.contains p = false → st.snapAt t.c p = st.snapAt n p) :
    ∀ (l : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat)),
      (∀ q ∈ l, t.m[q.1]? = some q.2) →
      (∀ f d, m[f]? = some d → flatOf st n f = some d) →
      ∀ f d, (retreatL R wr n l m)[f]? = some d → flatOf st n f = some d
  | [], m, _, hm => hm
  | (f, ids) :: l, m, hl, hm => by
    simp only [retreatL]
    apply retreatL_ok I hR hok wr n hfr l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have he : ∀ d, retreatEntry R wr n f ids = some d → flatOf st n f = some d := by
      intro d hd
      unfold retreatEntry at hd
      split at hd
      · rw [← flatFileRd_eq I hR n f]; exact hd
      · next hnw =>
        cases hd
        rw [flatOf_of_snap_eq (hfr (fileKey f) (by simpa using hnw)).symm]
        exact hok f ids (hl (f, ids) List.mem_cons_self)
    split
    · next d hd =>
      intro g e hg
      rw [Std.HashMap.getElem?_insert] at hg
      split at hg
      · next hfg =>
        have : f = g := by simpa using hfg
        subst this; cases hg; exact he d hd
      · exact hm g e hg
    · exact hm

/-- **The moved table is right for the base**, under the table's own contract
and the frame the certificate gives. -/
theorem retreatTab_ok {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    {t : TabI} (hok : t.OK st) (wr : Std.HashSet Path) (n : Nat)
    (hfr : ∀ p, wr.contains p = false → st.snapAt t.c p = st.snapAt n p) :
    (retreatTab R wr t n).OK st := by
  unfold retreatTab TabI.OK
  exact retreatL_ok I hR hok wr n hfr t.m.toList {}
    (fun q hq => Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hq)
    (fun f d hd => by simp at hd)

#print axioms frozen_foldl_other
#print axioms snapshot_parent_no_write_mid
#print axioms retreat_chain
#print axioms not_writesOf_of_not_wrtOf
#print axioms depChainRd_sound
#print axioms retreat_sound
#print axioms retreatTab_ok
end Mochi.Foot
