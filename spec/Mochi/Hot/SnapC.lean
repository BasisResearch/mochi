import Mochi.Impl.Fast.SnapshotFast

/-!
# The landing snapshot reading only the files that changed (C27-S3)

`FView.snapshotF` flattens the base's line graph of every live file
(`v.fileLines f`) before it compares the workspace with it, so a landing
touches every key of the store. `snapshotC` is given a line cache
`C : Tree.Inode → Option (List Bytes)` and forces `v.fileLines f` only for a
file whose cached lines differ from the workspace's. When the cache holds the
base's lines (`CacheOK`), it is the same snapshot (`snapshotC_eq`); a daemon
that keeps each key's rendered lines (or a digest-free byte copy on disk)
therefore builds the graphs of the changed files only.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

/-- The cache holds each file's lines in the base. -/
def CacheOK (v : FView) (C : Tree.Inode → Option (List Bytes)) : Prop :=
  ∀ f, C f = (v.fileLines f).map (·.map (·.2))

abbrev LiveC := Tree.Inode × List String × Bool × Thunk (Option (List (Nat × Bytes)))

/-- A live entry with its lines forced. -/
def LiveC.get (e : LiveC) : Tree.Inode × List String × Bool × Option (List (Nat × Bytes)) :=
  (e.1, e.2.1, e.2.2.1, e.2.2.2.get)

/-- The line step of `snapshotF`, consulting the cache first. -/
def BuildF.lineOpsC (C : Tree.Inode → Option (List Bytes)) (b : BuildF) (v : FView) (e : LiveC)
    (wb : Option Bytes) : BuildF :=
  match wb with
  | none => b
  | some bytes =>
    if C e.1 == some (splitLines bytes) then b
    else match e.2.2.2.get with
      | some old => b.lineOpsF v e.1 old (splitLines bytes)
      | none => b

/-- `snapshotF`, forcing a file's base lines only when the cache says it changed. -/
def FView.snapshotC (v : FView) (C : Tree.Inode → Option (List Bytes)) (W : Workspace) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  let wanted : List (List String × Bool) := (wantedDirsF W).map (·, false) ++ W.map fun (p, _) => (p, true)
  let wantedS := Std.HashSet.ofList wanted
  let km := kindMapT tops
  let live : List LiveC :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, Thunk.mk fun _ => if isFile then v.fileLines f else none)
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : LiveC) : Bool :=
    wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || (C e.1).isSome) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let keptS := Std.HashSet.ofList (kept.map (·.2.1))
  let toMake := (wanted.map (·.1)).filter (fun p => !keptS.contains p)
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let wm := firstMap W
  let b3 := kept.foldl (fun b e => b.lineOpsC C v e wm[e.2.1]?) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

/-! ## Equality -/

section
variable (v : FView) (W : Workspace) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat)
  (rd : List (List String)) (tops : List Tree.Op)

def wantedOf : List (List String × Bool) := (wantedDirsF W).map (·, false) ++ W.map fun (p, _) => (p, true)

/-- `snapshotF` after its live list. -/
def tailF (live : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes)))) : CObj :=
  let wanted := wantedOf W
  let wantedS := Std.HashSet.ofList wanted
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) : Bool :=
    wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let keptS := Std.HashSet.ofList (kept.map (·.2.1))
  let toMake := (wanted.map (·.1)).filter (fun p => !keptS.contains p)
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let wm := firstMap W
  let b3 := kept.foldl (fun b e => match e.2.2.2, wm[e.2.1]? with
    | some old, some bytes => b.lineOpsF v e.1 old (splitLines bytes)
    | _, _ => b) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

/-- `snapshotC` after its live list. -/
def tailC (C : Tree.Inode → Option (List Bytes)) (live : List LiveC) : CObj :=
  let wanted := wantedOf W
  let wantedS := Std.HashSet.ofList wanted
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : LiveC) : Bool :=
    wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || (C e.1).isSome) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let keptS := Std.HashSet.ofList (kept.map (·.2.1))
  let toMake := (wanted.map (·.1)).filter (fun p => !keptS.contains p)
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let wm := firstMap W
  let b3 := kept.foldl (fun b e => b.lineOpsC C v e wm[e.2.1]?) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

/-- A live entry whose thunk is the base's lines of a file. -/
def GoodC (e : LiveC) : Prop := e.2.2.2.get = if e.2.2.1 then v.fileLines e.1 else none

theorem foldl_congr_mem {α β : Type} {f g : β → α → β} : ∀ (l : List α) (b : β),
    (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..), foldl_congr_mem l _ fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem lineOpsC_eq {C : Tree.Inode → Option (List Bytes)} (hC : CacheOK v C) {e : LiveC} (he : GoodC v e)
    (b : BuildF) (wb : Option Bytes) :
    b.lineOpsC C v e wb = (match (LiveC.get e).2.2.2, wb with
      | some old, some bytes => b.lineOpsF v e.1 old (splitLines bytes)
      | _, _ => b) := by
  obtain ⟨f, path, isF, th⟩ := e
  unfold GoodC at he
  simp only [LiveC.get]
  unfold BuildF.lineOpsC
  cases wb with
  | none => cases th.get <;> rfl
  | some bytes =>
    simp only []
    rw [he]
    cases isF with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [hC f]
      cases hf : v.fileLines f with
      | none => simp
      | some old =>
        simp only [Option.map_some]
        by_cases hs : old.map (·.2) = splitLines bytes
        · simp [hs, BuildF.lineOpsF]
        · simp [hs]

theorem tailC_eq {C : Tree.Inode → Option (List Bytes)} (hC : CacheOK v C) (live : List LiveC)
    (hl : ∀ e ∈ live, GoodC v e) :
    tailC v W cid deps info next rd tops C live = tailF v W cid deps info next rd tops (live.map LiveC.get) := by
  have hkeepI : ∀ e ∈ live, (!e.2.2.1 || (C e.1).isSome) = (!(LiveC.get e).2.2.1 || (LiveC.get e).2.2.2.isSome) := by
    intro e he
    have := hl e he
    unfold GoodC at this
    simp only [LiveC.get, this]
    cases e.2.2.1 <;> simp [hC e.1]
  have hF : (live.map LiveC.get).filter (·.2.2.1) = (live.filter (·.2.2.1)).map LiveC.get := by
    rw [List.filter_map]; rfl
  have hFm : ((live.filter (·.2.2.1)).map LiveC.get).map (·.2.1) = (live.filter (·.2.2.1)).map (·.2.1) := by
    rw [List.map_map]; rfl
  unfold tailC tailF
  simp only [hF, hFm]
  generalize Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1)) = fileS
  generalize Std.HashSet.ofList (wantedOf W) = wantedS
  have hk : ∀ e ∈ live, (wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || (C e.1).isSome) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)) =
      (wantedS.contains ((LiveC.get e).2.1, (LiveC.get e).2.2.1) &&
        (!(LiveC.get e).2.2.1 || (LiveC.get e).2.2.2.isSome) &&
        (List.range (LiveC.get e).2.1.length).all fun k => !fileS.contains ((LiveC.get e).2.1.take k)) := by
    intro e he; rw [hkeepI e he]; rfl
  have hkept : (live.map LiveC.get).filter (fun e => wantedS.contains (e.2.1, e.2.2.1) &&
      (!e.2.2.1 || e.2.2.2.isSome) && (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)) =
      (live.filter fun e => wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || (C e.1).isSome) &&
        (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)).map LiveC.get := by
    rw [List.filter_map]; congr 1
    exact List.filter_congr fun e he => (hk e he).symm
  have hgone : (live.map LiveC.get).filter (fun e => !(wantedS.contains (e.2.1, e.2.2.1) &&
      (!e.2.2.1 || e.2.2.2.isSome) && (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k))) =
      (live.filter fun e => !(wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || (C e.1).isSome) &&
        (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k))).map LiveC.get := by
    rw [List.filter_map]; congr 1
    exact List.filter_congr fun e he => by simp only [Function.comp_apply]; rw [hk e he]
  simp only [hkept, hgone, List.map_map]
  rw [List.foldl_map]
  have hb : ∀ (l : List LiveC), (∀ e ∈ l, GoodC v e) → ∀ b2,
      l.foldl (fun (b : BuildF) e => b.lineOpsC C v e (firstMap W)[e.2.1]?) b2 =
      l.foldl (fun (b : BuildF) e => match (LiveC.get e).2.2.2, (firstMap W)[(LiveC.get e).2.1]? with
        | some old, some bytes => b.lineOpsF v (LiveC.get e).1 old (splitLines bytes)
        | _, _ => b) b2 :=
    fun l hl b2 => foldl_congr_mem l b2 fun e he b => lineOpsC_eq v hC (hl e he) b _
  rw [hb _ (fun e he => hl e (List.mem_filter.1 he).1)]
  rfl
end

theorem snapshotC_eq (v : FView) {C : Tree.Inode → Option (List Bytes)} (hC : CacheOK v C) (W : Workspace)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    v.snapshotC C W cid deps info next rd = v.snapshotF W cid deps info next rd := by
  let tops := (v.get treePath).treeOps.toList
  let liveC : List LiveC := match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      let km := kindMapT tops
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, Thunk.mk fun _ => if isFile then v.fileLines f else none)
  have h1 : v.snapshotC C W cid deps info next rd = tailC v W cid deps info next rd tops C liveC := rfl
  let liveF : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      let km := kindMapT tops
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, if isFile then v.fileLines f else none)
  have h2 : v.snapshotF W cid deps info next rd = tailF v W cid deps info next rd tops liveF := rfl
  have h3 : liveF = liveC.map LiveC.get := by
    simp only [liveF, liveC]
    split
    · rfl
    · simp only [List.map_filterMap, Option.map_map]; rfl
  rw [h3] at h2
  rw [h1, h2]
  refine tailC_eq v W cid deps info next rd tops hC liveC ?_
  intro e he
  simp only [liveC] at he
  split at he
  · cases he
  · obtain ⟨⟨f, _⟩, -, he⟩ := List.mem_filterMap.1 he
    obtain ⟨path, -, rfl⟩ := Option.map_eq_some_iff.1 he
    unfold GoodC; split <;> simp_all [Thunk.get]

/-- `H` tells which files have lines in the base, and `S f bytes` holds only
when the base's lines of `f` are those of `bytes`. (A daemon answers both from
lines it keeps per file, falling back to the base for files it lacks.) -/
structure SameOK (v : FView) (H : Tree.Inode → Bool) (S : Tree.Inode → Bytes → Bool) : Prop where
  has : ∀ f, H f = (v.fileLines f).isSome
  same : ∀ f bytes, S f bytes = true → (v.fileLines f).map (·.map (·.2)) = some (splitLines bytes)

abbrev LiveS := Tree.Inode × List String × Bool × Thunk (Option (List (Nat × Bytes)))

/-- A live entry with its lines forced. -/
def LiveS.get (e : LiveS) : Tree.Inode × List String × Bool × Option (List (Nat × Bytes)) :=
  (e.1, e.2.1, e.2.2.1, e.2.2.2.get)

/-- The line step of `snapshotF`, consulting the cache first. -/
def BuildF.lineOpsS (S : Tree.Inode → Bytes → Bool) (b : BuildF) (v : FView) (e : LiveS)
    (wb : Option Bytes) : BuildF :=
  match wb with
  | none => b
  | some bytes =>
    if S e.1 bytes then b
    else match e.2.2.2.get with
      | some old => b.lineOpsF v e.1 old (splitLines bytes)
      | none => b

/-- `snapshotF`, forcing a file's base lines only when the cache says it changed. -/
def FView.snapshotS (v : FView) (H : Tree.Inode → Bool) (S : Tree.Inode → Bytes → Bool) (W : Workspace) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  let wanted : List (List String × Bool) := (wantedDirsF W).map (·, false) ++ W.map fun (p, _) => (p, true)
  let wantedS := Std.HashSet.ofList wanted
  let km := kindMapT tops
  let live : List LiveS :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, Thunk.mk fun _ => if isFile then v.fileLines f else none)
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : LiveS) : Bool :=
    wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || H e.1) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let keptS := Std.HashSet.ofList (kept.map (·.2.1))
  let toMake := (wanted.map (·.1)).filter (fun p => !keptS.contains p)
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let wm := firstMap W
  let b3 := kept.foldl (fun b e => b.lineOpsS S v e wm[e.2.1]?) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

/-! ## With a soundness test in place of a complete cache

`snapshotS` takes `H f` (does file `f` have lines in the base) and a test
`S f bytes` that need only be sound: it may answer `false` for an unchanged
file, and then the file is compared in full. So a daemon can answer `S` from
lines it keeps as byte arrays, without building lists (`snapshotS_eq`). -/

section
variable (v : FView) (W : Workspace) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat)
  (rd : List (List String)) (tops : List Tree.Op)

/-- `snapshotS` after its live list. -/
def tailS (H : Tree.Inode → Bool) (S : Tree.Inode → Bytes → Bool) (live : List LiveS) : CObj :=
  let wanted := wantedOf W
  let wantedS := Std.HashSet.ofList wanted
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : LiveS) : Bool :=
    wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || H e.1) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let keptS := Std.HashSet.ofList (kept.map (·.2.1))
  let toMake := (wanted.map (·.1)).filter (fun p => !keptS.contains p)
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let wm := firstMap W
  let b3 := kept.foldl (fun b e => b.lineOpsS S v e wm[e.2.1]?) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

/-- A live entry whose thunk is the base's lines of a file. -/
def GoodS (e : LiveS) : Prop := e.2.2.2.get = if e.2.2.1 then v.fileLines e.1 else none

theorem foldl_congr_memS {α β : Type} {f g : β → α → β} : ∀ (l : List α) (b : β),
    (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..), foldl_congr_memS l _ fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem lineOpsS_eq {H : Tree.Inode → Bool} {S : Tree.Inode → Bytes → Bool} (hC : SameOK v H S) {e : LiveS} (he : GoodS v e)
    (b : BuildF) (wb : Option Bytes) :
    b.lineOpsS S v e wb = (match (LiveS.get e).2.2.2, wb with
      | some old, some bytes => b.lineOpsF v e.1 old (splitLines bytes)
      | _, _ => b) := by
  obtain ⟨f, path, isF, th⟩ := e
  unfold GoodS at he
  simp only [LiveS.get]
  unfold BuildF.lineOpsS
  cases wb with
  | none => cases th.get <;> rfl
  | some bytes =>
    simp only []
    rw [he]
    cases isF with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases hf : v.fileLines f with
      | none => cases S f bytes <;> simp
      | some old =>
        cases hs : S f bytes
        · simp
        · have := hC.same f bytes hs
          rw [hf] at this
          simp only [Option.map_some, Option.some.injEq] at this
          simp [BuildF.lineOpsF, this]

theorem tailS_eq {H : Tree.Inode → Bool} {S : Tree.Inode → Bytes → Bool} (hC : SameOK v H S) (live : List LiveS)
    (hl : ∀ e ∈ live, GoodS v e) :
    tailS v W cid deps info next rd tops H S live = tailF v W cid deps info next rd tops (live.map LiveS.get) := by
  have hkeepI : ∀ e ∈ live, (!e.2.2.1 || H e.1) = (!(LiveS.get e).2.2.1 || (LiveS.get e).2.2.2.isSome) := by
    intro e he
    have := hl e he
    unfold GoodS at this
    simp only [LiveS.get, this]
    cases e.2.2.1 <;> simp [hC.has e.1]
  have hF : (live.map LiveS.get).filter (·.2.2.1) = (live.filter (·.2.2.1)).map LiveS.get := by
    rw [List.filter_map]; rfl
  have hFm : ((live.filter (·.2.2.1)).map LiveS.get).map (·.2.1) = (live.filter (·.2.2.1)).map (·.2.1) := by
    rw [List.map_map]; rfl
  unfold tailS tailF
  simp only [hF, hFm]
  generalize Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1)) = fileS
  generalize Std.HashSet.ofList (wantedOf W) = wantedS
  have hk : ∀ e ∈ live, (wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || H e.1) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)) =
      (wantedS.contains ((LiveS.get e).2.1, (LiveS.get e).2.2.1) &&
        (!(LiveS.get e).2.2.1 || (LiveS.get e).2.2.2.isSome) &&
        (List.range (LiveS.get e).2.1.length).all fun k => !fileS.contains ((LiveS.get e).2.1.take k)) := by
    intro e he; rw [hkeepI e he]; rfl
  have hkept : (live.map LiveS.get).filter (fun e => wantedS.contains (e.2.1, e.2.2.1) &&
      (!e.2.2.1 || e.2.2.2.isSome) && (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)) =
      (live.filter fun e => wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || H e.1) &&
        (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)).map LiveS.get := by
    rw [List.filter_map]; congr 1
    exact List.filter_congr fun e he => (hk e he).symm
  have hgone : (live.map LiveS.get).filter (fun e => !(wantedS.contains (e.2.1, e.2.2.1) &&
      (!e.2.2.1 || e.2.2.2.isSome) && (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k))) =
      (live.filter fun e => !(wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || H e.1) &&
        (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k))).map LiveS.get := by
    rw [List.filter_map]; congr 1
    exact List.filter_congr fun e he => by simp only [Function.comp_apply]; rw [hk e he]
  simp only [hkept, hgone, List.map_map]
  rw [List.foldl_map]
  have hb : ∀ (l : List LiveS), (∀ e ∈ l, GoodS v e) → ∀ b2,
      l.foldl (fun (b : BuildF) e => b.lineOpsS S v e (firstMap W)[e.2.1]?) b2 =
      l.foldl (fun (b : BuildF) e => match (LiveS.get e).2.2.2, (firstMap W)[(LiveS.get e).2.1]? with
        | some old, some bytes => b.lineOpsF v (LiveS.get e).1 old (splitLines bytes)
        | _, _ => b) b2 :=
    fun l hl b2 => foldl_congr_memS l b2 fun e he b => lineOpsS_eq v hC (hl e he) b _
  rw [hb _ (fun e he => hl e (List.mem_filter.1 he).1)]
  rfl
end

theorem snapshotS_eq (v : FView) {H : Tree.Inode → Bool} {S : Tree.Inode → Bytes → Bool} (hC : SameOK v H S) (W : Workspace)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    v.snapshotS H S W cid deps info next rd = v.snapshotF W cid deps info next rd := by
  let tops := (v.get treePath).treeOps.toList
  let liveC : List LiveS := match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      let km := kindMapT tops
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, Thunk.mk fun _ => if isFile then v.fileLines f else none)
  have h1 : v.snapshotS H S W cid deps info next rd = tailS v W cid deps info next rd tops H S liveC := rfl
  let liveF : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      let km := kindMapT tops
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, if isFile then v.fileLines f else none)
  have h2 : v.snapshotF W cid deps info next rd = tailF v W cid deps info next rd tops liveF := rfl
  have h3 : liveF = liveC.map LiveS.get := by
    simp only [liveF, liveC]
    split
    · rfl
    · simp only [List.map_filterMap, Option.map_map]; rfl
  rw [h3] at h2
  rw [h1, h2]
  refine tailS_eq v W cid deps info next rd tops hC liveC ?_
  intro e he
  simp only [liveC] at he
  split at he
  · cases he
  · obtain ⟨⟨f, _⟩, -, he⟩ := List.mem_filterMap.1 he
    obtain ⟨path, -, rfl⟩ := Option.map_eq_some_iff.1 he
    unfold GoodS; split <;> simp_all [Thunk.get]

end Mochi.Impl.Fast
