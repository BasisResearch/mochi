import Mochi.Hot.ReplanAlign
import Mochi.Hot.ResolvePost
import Mochi.Hot.BuiltRootsStream

namespace Mochi.Impl.Agent.SnapshotMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast
open Mochi.Impl.TreeK Mochi.Impl.LinesS ReplanAlign

abbrev Result (α : Type) := α × Memo

def lineOps (m : Memo) (b : BuildF) (v : FView) (f : Tree.Inode)
    (old : List (Nat × Bytes)) (new : List Bytes) : Result BuildF :=
  let e := ReplanAlign.get m (old.map (·.2)) new
  let (ops, ts, n) := diffPairs old new b.next e.pairs
  ({ b with next := n
            edits := b.edits ++ ops.map (fun (i, r) => CEdit.line "f" [toString f] i r)
            texts := b.texts ++ ts }, ReplanAlign.add m e)

theorem lineOps_eq {m : Memo} (h : Sound m) (b : BuildF) (v : FView) (f : Tree.Inode)
    (old : List (Nat × Bytes)) (new : List Bytes) :
    (lineOps m b v f old new).1 = b.lineOps v f old new := by
  unfold lineOps BuildF.lineOps
  dsimp only
  rw [get_eq h]
  rfl

theorem lineOps_sound {m : Memo} (h : Sound m) (b : BuildF) (v : FView) (f : Tree.Inode)
    (old : List (Nat × Bytes)) (new : List Bytes) :
    Sound (lineOps m b v f old new).2 := add_sound h (get_sound h (old.map (·.2)) new)

def lineOpsB (m : Memo) (b : BuildF) (v : FView) (f : Tree.Inode)
    (old : List (Nat × Bytes)) (bytes : ByteArray) : Result BuildF :=
  if eqLinesB (old.map (·.2)) bytes then (b, m)
  else lineOps m b v f old (splitLines bytes.toList)

theorem lineOpsB_eq {m : Memo} (h : Sound m) (b : BuildF) (v : FView) (f : Tree.Inode)
    (old : List (Nat × Bytes)) (bytes : ByteArray) :
    (lineOpsB m b v f old bytes).1 = b.lineOpsB v f old bytes := by
  unfold lineOpsB BuildF.lineOpsB
  split
  · rfl
  · apply lineOps_eq h

theorem lineOpsB_sound {m : Memo} (h : Sound m) (b : BuildF) (v : FView) (f : Tree.Inode)
    (old : List (Nat × Bytes)) (bytes : ByteArray) :
    Sound (lineOpsB m b v f old bytes).2 := by
  unfold lineOpsB
  split
  · exact h
  · apply lineOps_sound h

def lineOpsT (m : Memo) (T : Tree.Inode → Option (List ByteArray))
    (b : BuildF) (v : FView) (f : Tree.Inode)
    (th : Thunk (List (Nat × ByteArray))) (bytes : ByteArray) : Result BuildF :=
  match T f with
  | some ls => if eqLinesB (ls.map (·.toList)) bytes then (b, m)
      else lineOpsB m b v f (th.get.map BA.entL) bytes
  | none => lineOpsB m b v f (th.get.map BA.entL) bytes

theorem lineOpsT_eq {m : Memo} (h : Sound m) (T : Tree.Inode → Option (List ByteArray))
    (b : BuildF) (v : FView) (f : Tree.Inode)
    (th : Thunk (List (Nat × ByteArray))) (bytes : ByteArray) :
    (lineOpsT m T b v f th bytes).1 = b.lineOpsT T v f th bytes := by
  unfold lineOpsT BuildF.lineOpsT
  cases ht : T f with
  | none => simpa only [ht] using lineOpsB_eq h b v f (th.get.map BA.entL) bytes
  | some ls =>
    simp only [ht]
    split
    · rfl
    · apply lineOpsB_eq h

theorem lineOpsT_sound {m : Memo} (h : Sound m) (T : Tree.Inode → Option (List ByteArray))
    (b : BuildF) (v : FView) (f : Tree.Inode)
    (th : Thunk (List (Nat × ByteArray))) (bytes : ByteArray) :
    Sound (lineOpsT m T b v f th bytes).2 := by
  unfold lineOpsT
  cases ht : T f with
  | none => simpa only [ht] using lineOpsB_sound h b v f (th.get.map BA.entL) bytes
  | some ls =>
    simp only [ht]
    split
    · exact h
    · apply lineOpsB_sound h

/-- Compare cached arrays directly; retain the original changed-file fallback. -/
@[noinline] def lineOpsTA (m : Memo) (T : Tree.Inode → Option (List ByteArray))
    (b : BuildF) (v : FView) (f : Tree.Inode)
    (th : Thunk (List (Nat × ByteArray))) (bytes : ByteArray) : Result BuildF :=
  match T f with
  | some ls => if BuiltRootsStream.same ls bytes then (b, m)
      else lineOpsB m b v f (th.get.map BA.entL) bytes
  | none => lineOpsB m b v f (th.get.map BA.entL) bytes

theorem lineOpsTA_eq (m : Memo) (T : Tree.Inode → Option (List ByteArray))
    (b : BuildF) (v : FView) (f : Tree.Inode)
    (th : Thunk (List (Nat × ByteArray))) (bytes : ByteArray) :
    lineOpsTA m T b v f th bytes = lineOpsT m T b v f th bytes := by
  unfold lineOpsTA lineOpsT
  simp only [BuiltRootsStream.same_eq]

@[csimp] theorem lineOpsT_eq_array : @lineOpsT = @lineOpsTA := by
  funext m T b v f th bytes
  exact (lineOpsTA_eq m T b v f th bytes).symm
#print axioms lineOpsTA_eq
#print axioms lineOpsT_eq_array

abbrev Entries (α : Type) := List (Tree.Inode × List String × Bool × Option α)

def foldSteps {α : Type} (step : Memo → BuildF → Tree.Inode → α → ByteArray → Result BuildF)
    (wm : Std.HashMap (List String) ByteArray) : Entries α → BuildF → Memo → Result BuildF
  | [], b, m => (b, m)
  | (f, p, _, old) :: es, b, m =>
    let res := match old, wm[p]? with
      | some o, some bytes => step m b f o bytes
      | _, _ => (b, m)
    foldSteps step wm es res.1 res.2

theorem foldSteps_eq {α : Type}
    (step : Memo → BuildF → Tree.Inode → α → ByteArray → Result BuildF)
    (original : BuildF → Tree.Inode → α → ByteArray → BuildF)
    (he : ∀ (m : Memo), Sound m → ∀ b f o bytes, (step m b f o bytes).1 = original b f o bytes)
    (hs : ∀ (m : Memo), Sound m → ∀ b f o bytes, Sound (step m b f o bytes).2)
    (wm : Std.HashMap (List String) ByteArray) (es : Entries α) (b : BuildF)
    (m : Memo) (h : Sound m) :
    (foldSteps step wm es b m).1 = es.foldl (fun b e => match e.2.2.2, wm[e.2.1]? with
      | some o, some bytes => original b e.1 o bytes | _, _ => b) b := by
  induction es generalizing b m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨f, p, k, old⟩ := e
    cases old with
    | none => exact ih b m h
    | some o =>
      cases hw : wm[p]? with
      | none => simpa only [foldSteps, hw, List.foldl_cons] using ih b m h
      | some bytes =>
        simp only [foldSteps, hw, List.foldl_cons]
        rw [ih _ _ (hs m h b f o bytes), he m h b f o bytes]

theorem foldSteps_sound {α : Type}
    (step : Memo → BuildF → Tree.Inode → α → ByteArray → Result BuildF)
    (hs : ∀ (m : Memo), Sound m → ∀ b f o bytes, Sound (step m b f o bytes).2)
    (wm : Std.HashMap (List String) ByteArray) (es : Entries α) (b : BuildF)
    (m : Memo) (h : Sound m) : Sound (foldSteps step wm es b m).2 := by
  induction es generalizing b m with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨f, p, k, old⟩ := e
    cases old with
    | none => exact ih b m h
    | some o =>
      cases hw : wm[p]? with
      | none => simpa only [foldSteps, hw] using ih b m h
      | some bytes =>
        simpa only [foldSteps, hw] using ih _ _ (hs m h b f o bytes)

def snapCoreMemo {α : Type} (m : Memo) (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) (tops : List Tree.Op)
    (live : List (Tree.Inode × List String × Bool × Option α))
    (step : Memo → BuildF → Tree.Inode → α → ByteArray → Result BuildF) : Result CObj :=
  let Wp := W.paths
  let wanted : List (List String × Bool) := (wantedDirsF Wp).map (·, false) ++ Wp.map fun (p, _) => (p, true)
  let wantedS := Std.HashSet.ofList wanted
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : Tree.Inode × List String × Bool × Option α) : Bool :=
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
  let b2 := toMake.foldl (fun b p => b.makeB v W p) b1
  let wm := firstMap W
  let b3 := foldSteps step wm kept b2 m
  (⟨cid, deps, readKeys tops rd, info, b3.1.edits.toList, b3.1.texts.toList.map BA.entA⟩, b3.2)

theorem snapCoreMemo_eq {α : Type} {m : Memo} (h : Sound m)
    (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) (tops : List Tree.Op) (live : Entries α)
    (step : Memo → BuildF → Tree.Inode → α → ByteArray → Result BuildF)
    (original : BuildF → Tree.Inode → α → ByteArray → BuildF)
    (he : ∀ m, Sound m → ∀ b f o bytes, (step m b f o bytes).1 = original b f o bytes)
    (hs : ∀ m, Sound m → ∀ b f o bytes, Sound (step m b f o bytes).2) :
    (snapCoreMemo m v W cid deps info next rd tops live step).1 =
      snapCore v W cid deps info next rd tops live original := by
  unfold snapCoreMemo snapCore
  dsimp only
  simp only [foldSteps_eq step original he hs _ _ _ m h]
  rfl

theorem snapCoreMemo_sound {α : Type} {m : Memo} (h : Sound m)
    (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) (tops : List Tree.Op) (live : Entries α)
    (step : Memo → BuildF → Tree.Inode → α → ByteArray → Result BuildF)
    (hs : ∀ m, Sound m → ∀ b f o bytes, Sound (step m b f o bytes).2) :
    Sound (snapCoreMemo m v W cid deps info next rd tops live step).2 :=
  foldSteps_sound step hs _ _ _ m h

def snapshotA (m : Memo) (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : Result CObj :=
  let tops := (v.get treePath).treeOps.toList
  snapCoreMemo m v W cid deps info next rd tops (Mochi.Impl.Fast.liveOf v tops v.fileLinesA)
    (fun m b f old bytes => lineOpsB m b v f (old.map BA.entL) bytes)

theorem snapshotA_eq {m : Memo} (h : Sound m) (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    (snapshotA m v W cid deps info next rd).1 = v.snapshotBA W cid deps info next rd := by
  unfold snapshotA FView.snapshotBA
  apply snapCoreMemo_eq h
  · intro m hm b f old bytes
    apply lineOpsB_eq hm
  · intro m hm b f old bytes
    apply lineOpsB_sound hm

theorem snapshotA_sound {m : Memo} (h : Sound m) (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    Sound (snapshotA m v W cid deps info next rd).2 := by
  apply snapCoreMemo_sound h
  intro m hm b f old bytes
  apply lineOpsB_sound hm

def snapshotT (m : Memo) (v : FView) (T : Tree.Inode → Option (List ByteArray))
    (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) : Result CObj :=
  let tops := (v.get treePath).treeOps.toList
  snapCoreMemo m v W cid deps info next rd tops (Mochi.Impl.Fast.liveOf v tops (thunkT v T))
    (fun m b f th bytes => lineOpsT m T b v f th bytes)

theorem snapshotT_eq {m : Memo} (h : Sound m) (v : FView) (T : Tree.Inode → Option (List ByteArray))
    (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    (snapshotT m v T W cid deps info next rd).1 = v.snapshotTB T W cid deps info next rd := by
  unfold snapshotT FView.snapshotTB
  apply snapCoreMemo_eq h
  · intro m hm b f th bytes
    apply lineOpsT_eq hm
  · intro m hm b f th bytes
    apply lineOpsT_sound hm

theorem snapshotT_sound {m : Memo} (h : Sound m) (v : FView) (T : Tree.Inode → Option (List ByteArray))
    (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    Sound (snapshotT m v T W cid deps info next rd).2 := by
  apply snapCoreMemo_sound h
  intro m hm b f th bytes
  apply lineOpsT_sound hm

def snapshotG (m : Memo) (st : FState) (tab : Option TabI) (on : Option ChangeId)
    (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) : Result CObj :=
  match tab, on with
  | some t, some i => snapshotT m v (linesG st t i) W cid deps info next rd
  | _, _ => snapshotA m v W cid deps info next rd

theorem snapshotG_eq {m : Memo} (h : Sound m) (st : FState) (tab : Option TabI) (on : Option ChangeId)
    (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    (snapshotG m st tab on v W cid deps info next rd).1 = snapG st tab on v W cid deps info next rd := by
  cases tab <;> cases on <;> simp only [snapshotG, snapG, snapshotA_eq h, snapshotT_eq h]

theorem snapshotG_sound {m : Memo} (h : Sound m) (st : FState) (tab : Option TabI) (on : Option ChangeId)
    (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    Sound (snapshotG m st tab on v W cid deps info next rd).2 := by
  cases tab <;> cases on <;> dsimp only [snapshotG] <;> first
    | apply snapshotA_sound h
    | apply snapshotT_sound h

/-- Allocation, object insertion and submission always use the current state. -/
def finish (st : FState) (on : Option ChangeId) (o : CObj) : Except String (FState × List Action) := do
  let cid := st.nextChange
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

def viewDeps (st : FState) : Option ChangeId → Except String (FView × List ChangeId)
  | none => .ok (st.headView, st.frontier)
  | some i => if st.mainSet.contains i then .ok (st.changeView i, [i])
      else .error s!"change {i} has not landed"

def doSnapshotG (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    Result (Except String (FState × List Action)) :=
  match viewDeps st on with
  | .error e => (.error e, m)
  | .ok (v, deps) =>
    let res := snapshotG m st tab on v W st.nextChange deps ⟨ag, it⟩ st.nextId rd
    (finish st on res.1, res.2)

/-- The memo `doSnapshotG` for a landing that also sets modes: ONE change carrying both. -/
def doSnapshotGFolded (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Result (Except String (FState × List Action)) :=
  match viewDeps st on with
  | .error e => (.error e, m)
  | .ok (v, deps) =>
    let res := snapshotG m st tab on v W st.nextChange deps ⟨ag, it⟩ st.nextId rd
    (finish st on (res.1.withModeEditsAt st.nextId ms), res.2)

/-- Nothing to fold is the memo `doSnapshotG` itself. -/
theorem doSnapshotGFolded_nil (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    doSnapshotGFolded m st tab W on ag it rd [] = doSnapshotG m st tab W on ag it rd := by
  unfold doSnapshotGFolded doSnapshotG
  simp

theorem doSnapshotG_eq {m : Memo} (h : Sound m) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    (doSnapshotG m st tab W on ag it rd).1 = st.doSnapshotG tab W on ag it rd := by
  unfold doSnapshotG FState.doSnapshotG
  cases on with
  | none =>
    dsimp only [viewDeps]
    simp only [snapshotG_eq h]
    rfl
  | some i =>
    by_cases hc : st.mainSet.contains i = true
    · simp only [viewDeps, hc, ↓reduceIte, pure_bind]
      try dsimp only
      simp only [snapshotG_eq h]
      rfl
    · simp only [viewDeps, hc, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem doSnapshotG_sound {m : Memo} (h : Sound m) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    Sound (doSnapshotG m st tab W on ag it rd).2 := by
  unfold doSnapshotG
  cases viewDeps st on with
  | error e => exact h
  | ok x => obtain ⟨v, deps⟩ := x; apply snapshotG_sound h

theorem doSnapshotB_eq {m : Memo} (h : Sound m) (st : FState) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    (doSnapshotG m st none W on ag it rd).1 = st.doSnapshotB W on ag it rd := by
  rw [doSnapshotG_eq h]
  apply Mochi.Impl.Fast.doSnapshotG_eq
  intro t ht
  cases ht

def snapOnG (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) : Result (List Action) :=
  if !wfB (mkWorkspaceB files).paths then ([.err "the directory is not a valid workspace\n"], m) else
  let res := doSnapshotG m st tab (mkWorkspaceB files) on ag it rd
  ((match res.1 with | .ok (_, acts) => acts | .error e => [.err (e ++ "\n")]), res.2)

/-- `snapOnG` for a landing that also sets modes. -/
def snapOnGFolded (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : Result (List Action) :=
  if !wfB (mkWorkspaceB files).paths then ([.err "the directory is not a valid workspace\n"], m) else
  let res := doSnapshotGFolded m st tab (mkWorkspaceB files) on ag it rd ms
  ((match res.1 with | .ok (_, acts) => acts | .error e => [.err (e ++ "\n")]), res.2)

/-- Nothing to fold is `snapOnG` itself. -/
theorem snapOnGFolded_nil (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapOnGFolded m tab st files on ag it rd [] = snapOnG m tab st files on ag it rd := by
  unfold snapOnGFolded snapOnG
  rw [doSnapshotGFolded_nil]

theorem snapOnG_eq {m : Memo} (h : Sound m) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    (snapOnG m tab st files on ag it rd).1 = Agent.snapOnG tab st files on ag it rd := by
  unfold snapOnG Agent.snapOnG
  split
  · rfl
  · dsimp only
    rw [doSnapshotG_eq h]
    rfl

theorem snapOnG_sound {m : Memo} (h : Sound m) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    Sound (snapOnG m tab st files on ag it rd).2 := by
  unfold snapOnG
  split
  · exact h
  · apply doSnapshotG_sound h

def landStoreG (m : Memo) (tab : Option TabI) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : Result (List Action) :=
  let res := snapOnG m tab st files on ag it rd
  let a1 := res.1
  let acts := if !snapAppends a1 then a1 else
    a1 ++ (if on.isSome then
      match afterOn st a1 with
      | some (.ok st1) => mergeOn st1 cid
      | some (.error e) => [.err (e ++ "\n")]
      | none =>
        let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
        Fast.run (.merge cid) d1.objs d1.log []
    else [])
  (acts, res.2)

theorem landStoreG_eq {m : Memo} (h : Sound m) (tab : Option TabI) (o l : Thunk Bytes)
    (st : FState) (files : WorkspaceB) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    (landStoreG m tab o l st files dir ag it rd on cid).1 =
      landStoreOnKG tab o l st files dir ag it rd on cid := by
  unfold landStoreG landStoreOnKG
  dsimp only
  rw [snapOnG_eq h]
  rfl

theorem landStoreG_sound {m : Memo} (h : Sound m) (tab : Option TabI) (o l : Thunk Bytes)
    (st : FState) (files : WorkspaceB) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    Sound (landStoreG m tab o l st files dir ag it rd on cid).2 :=
  snapOnG_sound h tab st files on ag it rd

def mergeAfter (res : Except String (FState × List Action)) (on : Option ChangeId)
    (cid : ChangeId) : List Action × Option FState :=
  match res with
  | .error e => ([.err (e ++ "\n")], none)
  | .ok (st1, acts) =>
    if on.isSome then
      let merged := ResolvePost.mergeResult st1 cid
      (acts ++ merged.1, some merged.2)
    else (acts, some st1)

def landResult (m : Memo) (st : FState) (files : WorkspaceB) (ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : Result (List Action × Option FState) :=
  if !wfB (mkWorkspaceB files).paths then (([.err "the directory is not a valid workspace\n"], none), m) else
  let res := doSnapshotG m st none (mkWorkspaceB files) on ag it rd
  (mergeAfter res.1 on cid, res.2)

theorem landResult_eq {m : Memo} (h : Sound m) (st : FState) (files : WorkspaceB) (ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    (landResult m st files ag it rd on cid).1 = ResolvePost.landResult st files ag it rd on cid := by
  unfold landResult ResolvePost.landResult
  split
  · rfl
  · dsimp only
    rw [doSnapshotB_eq h]
    rfl

theorem landResult_sound {m : Memo} (h : Sound m) (st : FState) (files : WorkspaceB) (ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    Sound (landResult m st files ag it rd on cid).2 := by
  unfold landResult
  split
  · exact h
  · apply doSnapshotG_sound h

#print axioms snapshotG_eq
#print axioms doSnapshotG_eq
#print axioms landStoreG_eq
#print axioms landResult_eq
end Mochi.Impl.Agent.SnapshotMemo
