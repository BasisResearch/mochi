import Mochi.Impl.Fast.SnapshotBA

/-!
# C27-S4: the snapshot against a table of the view's lines

`snapshotBA` renders the line graph of every kept file of the view to compare
it with the workspace. With a table `T` of each file's lines (`TabOK`: the
view's, as byte arrays), `snapshotTB` compares each workspace file with the
table and renders a file's line graph only when the file differs, which a
landing of a few files needs for those few. `snapshotTB_eq`: the same change
object, given `TabOK`. (The table is in memory here; the mapped table of
C27-S4-D1 is its model read from the file.)
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-- `T` holds the view's lines of every file, as byte arrays (none where the view has none). -/
def TabOK (v : FView) (T : Tree.Inode → Option (List ByteArray)) : Prop :=
  ∀ f, T f = (v.fileLinesA f).map (·.map (·.2))

/-- The per-file step: a file equal to the table's lines is unchanged without
rendering it; otherwise `lineOpsB` on its rendered lines. -/
def BuildF.lineOpsT (T : Tree.Inode → Option (List ByteArray)) (b : BuildF) (v : FView) (f : Tree.Inode)
    (th : Thunk (List (Nat × ByteArray))) (bytes : ByteArray) : BuildF :=
  match T f with
  | some ls => if eqLinesB (ls.map (·.toList)) bytes then b else b.lineOpsB v f (th.get.map BA.entL) bytes
  | none => b.lineOpsB v f (th.get.map BA.entL) bytes

/-- A file's lines, rendered only when forced; present where the table says the view has them. -/
def thunkT (v : FView) (T : Tree.Inode → Option (List ByteArray)) (f : Tree.Inode) :
    Option (Thunk (List (Nat × ByteArray))) :=
  (T f).map fun _ => Thunk.mk fun _ => (v.fileLinesA f).getD []

/-- **The snapshot against the table.** -/
def FView.snapshotTB (v : FView) (T : Tree.Inode → Option (List ByteArray)) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  snapCore v W cid deps info next rd tops (liveOf v tops (thunkT v T))
    (fun b f th bytes => b.lineOpsT T v f th bytes)

theorem thunkT_eq {v : FView} {T : Tree.Inode → Option (List ByteArray)} (hT : TabOK v T) :
    thunkT v T = fun f => (v.fileLinesA f).map fun ls => (Thunk.mk fun _ => ls : Thunk (List (Nat × ByteArray))) := by
  funext f
  unfold thunkT
  rw [hT f]
  cases v.fileLinesA f <;> rfl

theorem map_snd_entL (ls : List (Nat × ByteArray)) :
    (ls.map BA.entL).map (·.2) = (ls.map (·.2)).map (·.toList) := by
  simp [BA.entL, List.map_map, Function.comp_def]

theorem lineOpsT_eq {v : FView} {T : Tree.Inode → Option (List ByteArray)} (hT : TabOK v T) (b : BuildF)
    (f : Tree.Inode) (ls : List (Nat × ByteArray)) (h : v.fileLinesA f = some ls) (bytes : ByteArray) :
    b.lineOpsT T v f (Thunk.mk fun _ => ls) bytes = b.lineOpsB v f (ls.map BA.entL) bytes := by
  unfold BuildF.lineOpsT
  rw [hT f, h]
  simp only [Option.map_some]
  unfold BuildF.lineOpsB
  rw [map_snd_entL]
  split <;> simp_all [Thunk.get, BA.entL, Function.comp_def]

theorem foldl_congr_memT {α β : Type} {f g : β → α → β} : ∀ (l : List α) (b : β),
    (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..), foldl_congr_memT l _ fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `snapCore` reads its step only at the lines of its live entries. -/
theorem snapCore_congr {α : Type} (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) (tops : List Tree.Op)
    (live : List (Tree.Inode × List String × Bool × Option α))
    (s1 s2 : BuildF → Tree.Inode → α → ByteArray → BuildF)
    (h : ∀ e ∈ live, ∀ o, e.2.2.2 = some o → ∀ b bytes, s1 b e.1 o bytes = s2 b e.1 o bytes) :
    snapCore v W cid deps info next rd tops live s1 = snapCore v W cid deps info next rd tops live s2 := by
  unfold snapCore
  dsimp only
  congr 1 <;>
    repeat (first
      | rfl
      | (apply foldl_congr_memT; intro e he b; rcases e with ⟨f, p, k, _ | o⟩
         · rfl
         · dsimp only
           cases (firstMap W)[p]? with
           | none => rfl
           | some bytes => exact h _ (List.mem_filter.1 he).1 o rfl b bytes)
      | congr 1)

theorem liveOf_mem {α : Type} (v : FView) (tops : List Tree.Op) (lines : Tree.Inode → Option α)
    {e : Tree.Inode × List String × Bool × Option α} (he : e ∈ liveOf v tops lines) {o : α}
    (ho : e.2.2.2 = some o) : lines e.1 = some o := by
  unfold liveOf at he
  dsimp only at he
  split at he
  · cases he
  · rw [List.mem_filterMap] at he
    obtain ⟨⟨f, _⟩, _, hm⟩ := he
    cases hp : pathOfM _ _ _ <;> rw [hp] at hm <;> simp only [Option.map_none, Option.map_some] at hm
    · cases hm
    · cases hm
      dsimp only at ho ⊢
      split at ho
      · exact ho
      · cases ho

/-- **The same change object**, when the table is the view's. -/
theorem snapshotTB_eq {v : FView} {T : Tree.Inode → Option (List ByteArray)} (hT : TabOK v T) (W : WorkspaceB)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    v.snapshotTB T W cid deps info next rd = v.snapshotBA W cid deps info next rd := by
  unfold FView.snapshotTB FView.snapshotBA
  dsimp only
  rw [thunkT_eq hT, liveOf_map, snapCore_map]
  apply snapCore_congr
  intro e he o ho b bytes
  exact lineOpsT_eq hT b e.1 o (liveOf_mem v _ _ he ho) bytes

end Mochi.Impl.Fast
