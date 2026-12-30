import Mochi.Hot.LandB
import Mochi.Hot.DeclReadsV
import Mochi.Hot.KeyEnv
import Mochi.Impl.Fast.SnapshotT

/-!
# C27-S4: a kept table of the tip's file lines, and the snapshot against it

`Tab` holds, for a landed change `c`, its view's lines of each live file (as
the byte arrays the view holds). `Tab.build` renders them once (the daemon does
this after it answers, not in a request); `Tab.build_ok`: every entry is the
view's. `doSnapshotT` is `doSnapshotB` with the snapshot compared against the
table when the workspace is on `c` (`snapshotTB`, `snapshotTB_eq`), so a
landing renders the line graphs of the files it changes only.
`doSnapshotT_eq`: the same, when the table is OK for the state.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

structure Tab where
  c : ChangeId
  m : Std.HashMap Nat (List ByteArray)

/-- Every entry is the lines of `c`'s view. -/
def Tab.OK (st : FState) (t : Tab) : Prop :=
  ∀ f x, t.m[f]? = some x → ((st.changeView t.c).fileLinesA f).map (·.map (·.2)) = some x

/-- The table's lines of `f`, else the view's. -/
def Tab.get (t : Tab) (v : FView) (f : Tree.Inode) : Option (List ByteArray) :=
  match t.m[f]? with
  | some x => some x
  | none => (v.fileLinesA f).map (·.map (·.2))

theorem Tab.get_ok {st : FState} {t : Tab} (h : t.OK st) :
    TabOK (st.changeView t.c) (t.get (st.changeView t.c)) := by
  intro f
  unfold Tab.get
  cases hm : t.m[f]? with
  | none => rfl
  | some x => exact (h f x hm).symm

/-- Render `c`'s view's live files once. -/
def Tab.build (st : FState) (c : ChangeId) : Tab :=
  let v := st.changeView c
  ⟨c, KeyEnv.buildMap (fun f => (v.fileLinesA f).map (·.map (·.2))) ((Agent.livePairs v).map (·.1))⟩

theorem Tab.build_ok (st : FState) (c : ChangeId) : (Tab.build st c).OK st := by
  intro f x hx
  let g := fun f => ((st.changeView c).fileLinesA f).map (·.map (·.2))
  let L := (Agent.livePairs (st.changeView c)).map (·.1)
  have hm : (Tab.build st c).m = KeyEnv.buildMap g L := rfl
  rw [hm] at hx
  have H : (KeyEnv.buildMap g L)[f]? = none ∨ (KeyEnv.buildMap g L)[f]? = g f :=
    KeyEnv.buildMap_inv g L {} (fun _ => Or.inl (by simp)) f
  change g f = some x
  rcases H with h | h
  · rw [hx] at h; cases h
  · rw [hx] at h; exact h.symm

/-- The snapshot of `on`'s view: against the table when it is `on`'s. -/
def snapW (tab : Option Tab) (on : Option ChangeId) (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : CObj :=
  match tab, on with
  | some t, some i => if t.c == i then v.snapshotTB (t.get v) W cid deps info next rd
    else v.snapshotBA W cid deps info next rd
  | _, _ => v.snapshotBA W cid deps info next rd

/-- The table is OK for `st`, if there is one. -/
def TabFor (st : FState) (tab : Option Tab) : Prop := ∀ t, tab = some t → t.OK st

theorem snapW_eq {st : FState} {tab : Option Tab} (h : TabFor st tab) (i : ChangeId) (W : WorkspaceB)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    snapW tab (some i) (st.changeView i) W cid deps info next rd =
      (st.changeView i).snapshotBA W cid deps info next rd := by
  unfold snapW
  cases tab with
  | none => rfl
  | some t =>
    dsimp only
    split
    · next e =>
      have : t.c = i := by simpa using e
      subst this
      exact snapshotTB_eq (Tab.get_ok (h t rfl)) W cid deps info next rd
    · rfl

theorem snapW_none (tab : Option Tab) (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    snapW tab none v W cid deps info next rd = v.snapshotBA W cid deps info next rd := by
  unfold snapW; cases tab <;> rfl

/-- `doSnapshotB` with the snapshot against the table. -/
def FState.doSnapshotT (st : FState) (tab : Option Tab) (W : WorkspaceB) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) : Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := snapW tab on v W cid deps ⟨agent, intent⟩ st.nextId rd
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

/-- `doSnapshotT` for a landing that also sets modes: ONE change carrying both. -/
def FState.doSnapshotTFolded (st : FState) (tab : Option Tab) (W : WorkspaceB) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := (snapW tab on v W cid deps ⟨agent, intent⟩ st.nextId rd).withModeEditsAt st.nextId ms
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

/-- Nothing to fold is `doSnapshotT` itself. -/
theorem FState.doSnapshotTFolded_nil (st : FState) (tab : Option Tab) (W : WorkspaceB) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) :
    st.doSnapshotTFolded tab W on agent intent rd [] = st.doSnapshotT tab W on agent intent rd := by
  unfold FState.doSnapshotTFolded FState.doSnapshotT
  simp

theorem doSnapshotT_eq {st : FState} {tab : Option Tab} (h : TabFor st tab) (W : WorkspaceB)
    (on : Option ChangeId) (agent intent : String) (rd : List (List String)) :
    st.doSnapshotT tab W on agent intent rd = st.doSnapshotB W on agent intent rd := by
  rw [doSnapshotB_eq_BA]
  unfold FState.doSnapshotT FState.doSnapshotBA
  cases on with
  | none =>
    simp only [pure_bind, snapW_none]
    split <;> (rename_i heq; simp only [heq]) <;> (try rfl)
  | some i =>
    by_cases hc : st.mainSet.contains i
    · simp only [hc, ↓reduceIte, pure_bind, snapW_eq h]
      split <;> (rename_i heq; simp only [heq]) <;> (try rfl)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end Mochi.Impl.Fast
