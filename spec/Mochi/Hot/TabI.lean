import Mochi.Hot.TabStable
import Mochi.Hot.TabK

/-!
# C27-S4: the kept table of line ids, for any base on main

`TabI` holds, for a change `c` on main, each file's line ids in `c`'s view
(`flatOf`). Unlike `Tab` it holds ids, not texts, so it needs nothing of the
texts map to stay right:

* `TabI.OK_extend`: it stays right as the store grows (the frame, `flatOf_extend`);
* `TabI.step`: moved to another change of the same state, it re-renders only
  the files whose line graph is not the same object in both snapshots
  (`withPtrEq`; a landing shares every graph it does not write with its base),
  `TabI.step_ok`;
* `linesG st t n`: the lines of any change `n`'s files, from the table where
  `n`'s graph is `c`'s, else rendered; `linesG_ok`: they are `n`'s view's
  (`TabOK`), so `snapshotTB` on them is `snapshotBA` (`doSnapshotG_eq`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

structure TabI where
  c : ChangeId
  m : Std.HashMap Nat (List Nat)

def TabI.OK (st : FState) (t : TabI) : Prop := ∀ f ids, t.m[f]? = some ids → flatOf st t.c f = some ids

theorem TabI.OK_extend {st st2 : FState} {t : TabI} (h : t.OK st) (I : st.Inv) (I2 : st2.Inv)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) (hc : t.c ∈ st.main.toList) : t.OK st2 := by
  intro f ids hf
  rw [flatOf_extend I I2 he hc f]
  exact h f ids hf

def TabI.build (st : FState) (c : ChangeId) : TabI :=
  ⟨c, KeyEnv.buildMap (flatOf st c) ((Agent.livePairs (st.changeView c)).map (·.1))⟩

theorem TabI.build_ok (st : FState) (c : ChangeId) : (TabI.build st c).OK st := by
  intro f x hx
  let L := (Agent.livePairs (st.changeView c)).map (·.1)
  have hm : (TabI.build st c).m = KeyEnv.buildMap (flatOf st c) L := rfl
  rw [hm] at hx
  have H : (KeyEnv.buildMap (flatOf st c) L)[f]? = none ∨ (KeyEnv.buildMap (flatOf st c) L)[f]? = flatOf st c f :=
    KeyEnv.buildMap_inv (flatOf st c) L {} (fun _ => Or.inl (by simp)) f
  change flatOf st c f = some x
  rcases H with h | h
  · rw [hx] at h; cases h
  · rw [hx] at h; exact h.symm

/-- `n`'s and `c`'s line graphs of `f` are the same object: then they render alike. -/
@[inline] def sameG (st : FState) (n c : ChangeId) (f : Nat) : Bool :=
  withPtrEq (st.snapAt n (fileKey f)) (st.snapAt c (fileKey f)) (fun _ => flatOf st n f == flatOf st c f)
    (fun h => by unfold flatOf; rw [h]; exact beq_self_eq_true _)

theorem sameG_eq {st : FState} {n c : ChangeId} {f : Nat} (h : sameG st n c f = true) :
    flatOf st n f = flatOf st c f := by
  unfold sameG withPtrEq at h
  exact eq_of_beq h

/-- One entry of the moved table. -/
def TabI.entry (st : FState) (t : TabI) (c' : ChangeId) (f : Nat) (ids : List Nat) : Option (List Nat) :=
  if sameG st c' t.c f then some ids else flatOf st c' f

def TabI.stepL (st : FState) (t : TabI) (c' : ChangeId) :
    List (Nat × List Nat) → Std.HashMap Nat (List Nat) → Std.HashMap Nat (List Nat)
  | [], m => m
  | (f, ids) :: l, m => TabI.stepL st t c' l (match t.entry st c' f ids with
    | some d => m.insert f d
    | none => m)

/-- The table moved to `c'` in the same state. -/
def TabI.step (st : FState) (t : TabI) (c' : ChangeId) : TabI := ⟨c', TabI.stepL st t c' t.m.toList {}⟩

theorem TabI.stepL_ok {st : FState} {t : TabI} (h : t.OK st) (c' : ChangeId) :
    ∀ (l : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat)), (∀ p ∈ l, t.m[p.1]? = some p.2) →
      (∀ f d, m[f]? = some d → flatOf st c' f = some d) →
      ∀ f d, (TabI.stepL st t c' l m)[f]? = some d → flatOf st c' f = some d
  | [], m, _, hm => hm
  | (f, ids) :: l, m, hl, hm => by
    simp only [TabI.stepL]
    apply TabI.stepL_ok h c' l _ (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have he : ∀ d, t.entry st c' f ids = some d → flatOf st c' f = some d := by
      intro d hd
      unfold TabI.entry at hd
      split at hd
      · next hs => cases hd; rw [sameG_eq hs]; exact h f ids (hl (f, ids) List.mem_cons_self)
      · exact hd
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

theorem TabI.step_ok {st : FState} {t : TabI} (h : t.OK st) (c' : ChangeId) : (t.step st c').OK st := by
  unfold TabI.step TabI.OK
  exact TabI.stepL_ok h c' t.m.toList {} (fun p hp => Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hp)
    (fun f d hd => by simp at hd)

/-! ## The lines of any change's files -/

def rendG (st : FState) (n : ChangeId) (f : Nat) : Option (List ByteArray) :=
  (flatOf st n f).bind fun d => d.mapM fun x => st.texts[x]?

def linesG (st : FState) (t : TabI) (n : ChangeId) (f : Tree.Inode) : Option (List ByteArray) :=
  match t.m[f]? with
  | some ids => if sameG st n t.c f then ids.mapM (fun x => st.texts[x]?) else rendG st n f
  | none => rendG st n f

theorem mapM_snd (t : Std.HashMap Nat ByteArray) : ∀ d : List Nat,
    (d.mapM fun x => t[x]?.map fun b => (x, b)).map (·.map (·.2)) = d.mapM fun x => t[x]?
  | [] => rfl
  | x :: d => by
    simp only [List.mapM_cons]
    cases t[x]? with
    | none => rfl
    | some b =>
      have ih := mapM_snd t d
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      cases h : (d.mapM fun x => t[x]?.map fun b => (x, b)) with
      | none => rw [h] at ih; simp only [Option.map_none] at ih; rw [← ih]; rfl
      | some l => rw [h] at ih; simp only [Option.map_some] at ih; rw [← ih]; rfl

theorem rendG_eq (st : FState) (n : ChangeId) (f : Nat) :
    ((st.changeView n).fileLinesA f).map (·.map (·.2)) = rendG st n f := by
  unfold FView.fileLinesA rendG flatOf FState.changeView
  simp only
  cases FL.flatten st.env (st.snapAt n (fileKey f)).asLines with
  | none => rfl
  | some d => simp only [Option.bind_eq_bind, Option.bind_some]; exact mapM_snd st.texts d

theorem linesG_ok {st : FState} {t : TabI} (h : t.OK st) (n : ChangeId) :
    TabOK (st.changeView n) (linesG st t n) := by
  intro f
  rw [rendG_eq]
  unfold linesG
  cases hm : t.m[f]? with
  | none => rfl
  | some ids =>
    simp only
    split
    · next hs =>
      unfold rendG
      rw [sameG_eq hs, h f ids hm]
      rfl
    · rfl

/-! ## The snapshot against it -/

def TabIFor (st : FState) (tab : Option TabI) : Prop := ∀ t, tab = some t → t.OK st

/-- The snapshot of `on`'s view: against the table's lines (`linesG`). -/
def snapG (st : FState) (tab : Option TabI) (on : Option ChangeId) (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : CObj :=
  match tab, on with
  | some t, some i => v.snapshotTB (linesG st t i) W cid deps info next rd
  | _, _ => v.snapshotBA W cid deps info next rd

theorem snapG_eq {st : FState} {tab : Option TabI} (h : TabIFor st tab) (i : ChangeId) (W : WorkspaceB)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    snapG st tab (some i) (st.changeView i) W cid deps info next rd =
      (st.changeView i).snapshotBA W cid deps info next rd := by
  unfold snapG
  cases tab with
  | none => rfl
  | some t => exact snapshotTB_eq (linesG_ok (h t rfl) i) W cid deps info next rd

theorem snapG_none (st : FState) (tab : Option TabI) (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    snapG st tab none v W cid deps info next rd = v.snapshotBA W cid deps info next rd := by
  unfold snapG; cases tab <;> rfl

def FState.doSnapshotG (st : FState) (tab : Option TabI) (W : WorkspaceB) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) : Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := snapG st tab on v W cid deps ⟨agent, intent⟩ st.nextId rd
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- `doSnapshotG` for a landing that also sets modes: ONE change carrying both. -/
def FState.doSnapshotGFolded (st : FState) (tab : Option TabI) (W : WorkspaceB) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := (snapG st tab on v W cid deps ⟨agent, intent⟩ st.nextId rd).withModeEditsAt st.nextId ms
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- Nothing to fold is `doSnapshotG` itself. -/
theorem FState.doSnapshotGFolded_nil (st : FState) (tab : Option TabI) (W : WorkspaceB) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) :
    st.doSnapshotGFolded tab W on agent intent rd [] = st.doSnapshotG tab W on agent intent rd := by
  unfold FState.doSnapshotGFolded FState.doSnapshotG
  simp

theorem doSnapshotG_eq {st : FState} {tab : Option TabI} (h : TabIFor st tab) (W : WorkspaceB)
    (on : Option ChangeId) (agent intent : String) (rd : List (List String)) :
    st.doSnapshotG tab W on agent intent rd = st.doSnapshotB W on agent intent rd := by
  rw [doSnapshotB_eq_BA]
  unfold FState.doSnapshotG FState.doSnapshotBA
  cases on with
  | none =>
    simp only [pure_bind, snapG_none]
    split <;> (rename_i heq; simp only [heq]) <;> (try rfl)
  | some i =>
    by_cases hc : st.mainSet.contains i
    · simp only [hc, ↓reduceIte, pure_bind, snapG_eq h]
      split <;> (rename_i heq; simp only [heq]) <;> (try rfl)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end Mochi.Impl.Fast
