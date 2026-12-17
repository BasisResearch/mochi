import Mochi.Foot.LandTreeMemo

/-! A snapshot lookup cannot observe insertions after its last occurrence.
The cut is unconditional, including duplicate IDs in arbitrary input lists. -/
namespace Mochi.Foot.SnapshotPrefix
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def through (xs : List Nat) (i : Nat) : List Nat :=
  (xs.reverse.dropWhile (· != i)).reverse

theorem split (xs : List Nat) (i : Nat) :
    through xs i ++ (xs.reverse.takeWhile (· != i)).reverse = xs := by
  have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· != i)) (l := xs.reverse))
  simpa only [through,List.reverse_append,List.reverse_reverse] using h

theorem takeWhile_ne (xs : List Nat) (i : Nat) : ∀ j ∈ xs.takeWhile (· != i), j ≠ i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.takeWhile_cons]
    split
    · next hx =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa using hx
      · exact ih j hj
    · simp

theorem fold_skip {α : Type} (step : Std.HashMap Nat α → Nat → Std.HashMap Nat α)
    (i : Nat) (d : α)
    (hs : ∀ m j, j ≠ i → (step m j).getD i d = m.getD i d)
    (xs : List Nat) (hn : ∀ j ∈ xs, j ≠ i) (m : Std.HashMap Nat α) :
    (xs.foldl step m).getD i d = m.getD i d := by
  induction xs generalizing m with
  | nil => rfl
  | cons j xs ih =>
    rw [List.foldl_cons,ih (fun k hk => hn k (List.mem_cons_of_mem j hk)),hs m j (hn j List.mem_cons_self)]

theorem fold_get {α : Type} (step : Std.HashMap Nat α → Nat → Std.HashMap Nat α)
    (i : Nat) (d : α)
    (hs : ∀ m j, j ≠ i → (step m j).getD i d = m.getD i d)
    (xs : List Nat) (m : Std.HashMap Nat α) :
    ((through xs i).foldl step m).getD i d = (xs.foldl step m).getD i d := by
  have hn : ∀ j ∈ (xs.reverse.takeWhile (· != i)).reverse, j ≠ i := by
    intro j hj
    exact takeWhile_ne xs.reverse i j (List.mem_reverse.mp hj)
  have he := split xs i
  have h := congrArg (fun ys : List Nat => (ys.foldl step m).getD i d) he
  rw [List.foldl_append,fold_skip step i d hs _ hn] at h
  exact h

def table (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (p : Path) (i : Nat) :
    Std.HashMap Nat FRC :=
  (through R.main.toList i).foldl
    (LandTreeMemo.step cache R get p (Std.HashSet.ofList (R.writers p))) {}

theorem table_get (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (p : Path) (i : Nat) :
    (table cache R get p i).getD i (FRC.empty p) =
      (LandTreeMemo.table cache R get p).getD i (FRC.empty p) := by
  apply fold_get
  intro m j hji
  simp only [LandTreeMemo.step,Std.HashMap.getD_insert,beq_eq_false_iff_ne.mpr hji,
    Bool.false_eq_true,ite_false]

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let memo := LandTreeMemo.ops Q
  let get := LandTreeMemo.lookup Q memo
  let root := Thunk.mk fun _ => LandTreeMemo.head Q get
  {R with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => if R.main.contains i then
      (table cache R get p i).getD i (FRC.empty p) else R.snap i p}

theorem reader_eq (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (hc : cache.Valid R) : reader cache R = R := by
  have he : reader cache R = LandTreeMemo.reader cache R := by
    unfold reader LandTreeMemo.reader
    simp only [table_get]
  rw [he]
  exact LandTreeMemo.reader_eq cache hl I hR hc

@[noinline] def framed (cache : KeyCache) (R : Rd) : Rd :=
  let base := {R with snap := (reader cache R).snap}
  match snapshotFrame cache R with
  | none => base
  | some f =>
    {base with snap := fun i p =>
      if i = f.parent ∧ f.writes.contains p = false then R.head p else base.snap i p}

theorem framed_eq (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (hc : cache.Valid R) : framed cache R = R := by
  have he : framed cache R = framedSnapshotReader cache R := by
    unfold framed framedSnapshotReader
    rw [reader_eq cache hl I hR hc,snapshotKeysReader_eq hl I hR cache hc]
    rfl
  rw [he]
  exact framedSnapshotReader_eq hl I hR cache hc

#print axioms split
#print axioms takeWhile_ne
#print axioms fold_skip
#print axioms fold_get
#print axioms table_get
#print axioms reader_eq
#print axioms framed_eq
end Mochi.Foot.SnapshotPrefix
