import Mochi.Impl.Fast.LoadB
import Mochi.Crash.LockFree

/-!
# C27-R-client-ux item 1: the local CLI's load, from byte arrays

`runCB` reads the checkpoint as a `ByteArray`, but still takes the store's two
files as `Bytes` (`List UInt8`): `mochi log` and `mochi show` on a 133 MB clone
build about 133 million cons cells before anything is computed, and are killed
under a 4 GB limit. The daemon does not pay this -- `FState.loadB` keeps each
object frame as a slice of the file's bytes (`loadB_eq`).

Here the same loaders over arrays, each proved equal to the one it stands for,
so nothing about what a command prints changes:

* `loadFullA`: `loadFull` through `FState.loadB` (`loadFullA_eq`).
* `loadCA0`, `loadCA`: `loadCB0`, `loadC` with the objects as an array, the
  frames past the checkpoint read as slices (`loadCA0_eq`, `loadCA_eq`).
* `runCA`: `runCB` on the files' bytes (`runCA_eq`).
* `validBytesA`, `lockFreeA`: `Crash.valid` and `Crash.lockFree` on arrays, for
  the lock-free read a command takes while the daemon holds the store lock
  (`validBytesA_eq`, `lockFreeA_eq`).

The log is read as a list throughout (`lb.toList`): it is three orders of
magnitude smaller than the objects file (37 KB against 133 MB on a production
clone), and the checkpoint's own `take`/`drop` are stated on it.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Codec

/-! ## The objects' frames past a position -/

/-- The frames from `i`, as `objs_frames` but at a position: an array whose
read ends at its size is one whose list read leaves no tail. -/
theorem objs_frames_at (ob : ByteArray) (i : Nat) (hi : i ≤ ob.size) :
    (readFrames (ob.toList.drop i)).1 = (readFramesB ob i).1.map ByteArray.toList ∧
      ((readFrames (ob.toList.drop i)).2.isEmpty = ((readFramesB ob i).2 == ob.size)) := by
  obtain ⟨h, hle⟩ := readFramesB_eq ob i hi
  rw [← h]
  refine ⟨rfl, ?_⟩
  simp only [List.isEmpty_iff, List.drop_eq_nil_iff]
  cases hb : ((readFramesB ob i).2 == ob.size) with
  | true => simp at hb; simp [hb]
  | false => simp at hb; simp; omega

/-- Reading from `min i ob.size` reads the same bytes as reading from `i`: past
the end both leave nothing. -/
theorem drop_min_size (ob : ByteArray) (i : Nat) :
    ob.toList.drop (min i ob.size) = ob.toList.drop i := by
  rcases Nat.le_total i ob.size with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    rw [List.drop_eq_nil_of_le (by simp [BA.length_toList]),
      List.drop_eq_nil_of_le (by simp [BA.length_toList]; omega)]

/-- `foldl_putB` from any object store, not just the empty one. -/
theorem foldl_putB_from (objs : List ByteArray) (s0 : FObjs) :
    objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) s0 =
      (objs.map ByteArray.toList).foldlM (fun s b => (FObjs.put b s).map (·.2)) s0 := by
  simp only [List.foldlM_map, FObjs.putB_eq]

/-! ## Loading -/

/-- `loadFull` through `FState.loadB`: no list of the objects file. -/
def loadFullA (objs : Option ByteArray) (lb : ByteArray) : Loaded :=
  match objs with
  | none => .needObjects
  | some ob => match FState.loadB ob lb with
    | .ok st => .ok st ob.size st.main.size
    | .error e => .err e

/-- **`loadFullA` is `loadFull` on the files' bytes.** -/
theorem loadFullA_eq (objs : Option ByteArray) (lb : ByteArray) :
    loadFullA objs lb = loadFull (objs.map ByteArray.toList) lb.toList := by
  unfold loadFullA loadFull
  cases objs with
  | none => rfl
  | some ob =>
    simp only [Option.map_some, loadB_eq, BA.length_toList]
    rfl

/-- `loadCB0` with the objects as an array: the frames the log's suffix needs
are read as slices from `k.objLen`, never as a list of the whole file. -/
def loadCA0 (ck : ByteArray) (lb : ByteArray) (objs : Option ByteArray) : Loaded :=
  match readCkptB ck with
  | none => loadFullA objs lb
  | some k =>
    let log := lb.toList
    let covered := log.take k.logLen
    if !(covered.length == k.logLen && covered.drop (k.logLen - k.lastFrame.length) == k.lastFrame) then
      loadFullA objs lb else
    match k.toState with
    | none => loadFullA objs lb
    | some st0 =>
      let suffix := log.drop k.logLen
      if suffix.isEmpty then .ok st0 k.objLen 0 else
      match objs with
      | none => .needObjects
      | some ob =>
        let (newObjs, oend) := readFramesB ob (min k.objLen ob.size)
        if !(oend == ob.size) then .err "torn tail in .mochi/objects (run `mochi recover`)" else
        match newObjs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) st0.objs with
        | none => .err "hash collision in .mochi/objects"
        | some os => match readRecords Codec.bytes suffix with
          | (some rs, true) => match rs.foldlM FState.replay { st0 with objs := os } with
            | .ok st => .ok st ob.size rs.length
            | .error e => .err e
          | (_, false) => .err "torn tail in .mochi/log (run `mochi recover`)"
          | (none, _) => .err "undecodable record in .mochi/log"

/-- **`loadCA0` is `loadC0` on the files' bytes.** -/
theorem loadCA0_eq (ck : ByteArray) (lb : ByteArray) (objs : Option ByteArray) :
    loadCA0 ck lb objs = loadC0 ck.toList lb.toList (objs.map ByteArray.toList) := by
  unfold loadCA0 loadC0
  rw [readCkptB_eq]
  cases readCkpt ck.toList with
  | none => exact loadFullA_eq objs lb
  | some k =>
    dsimp only
    split
    · exact loadFullA_eq objs lb
    · cases k.toState with
      | none => exact loadFullA_eq objs lb
      | some st0 =>
        dsimp only
        split
        · rfl
        · cases objs with
          | none => rfl
          | some ob =>
            obtain ⟨hf, ht⟩ := objs_frames_at ob (min k.objLen ob.size) (Nat.min_le_right _ _)
            rw [drop_min_size] at hf ht
            rcases hr : readFramesB ob (min k.objLen ob.size) with ⟨objsA, oend⟩
            rcases hl : readFrames (ob.toList.drop k.objLen) with ⟨objsL, otail⟩
            rw [hr, hl] at hf ht
            simp only at hf ht
            subst hf
            simp only [hr, hl, Option.map_some, ← ht, foldl_putB_from, BA.length_toList]
            rfl

/-- `loadC` with the objects as an array. -/
def loadCA (ck : ByteArray) (lb : ByteArray) (objs : Option ByteArray) : Loaded :=
  if objs.isNone && peekLogLenB ck != some lb.size then .needObjects else loadCA0 ck lb objs

/-- **`loadCA` is `loadC` on the files' bytes.** -/
theorem loadCA_eq (ck : ByteArray) (lb : ByteArray) (objs : Option ByteArray) :
    loadCA ck lb objs = loadC ck.toList lb.toList (objs.map ByteArray.toList) := by
  unfold loadCA loadC
  rw [peekLogLenB_eq, loadCA0_eq, BA.length_toList]
  cases objs <;> simp

/-! ## Running a command -/

/-- `runCB` with the store's two files as arrays: the checkpoint path reads
only the frames past the checkpoint, and a full replay goes through
`FState.loadB`. `.recover` is the one command that still takes the objects as a
list; the shell never routes it here (`Main.run` answers `init` and `recover`
itself). -/
def runCA (cmd : Cmd) (ck : ByteArray) (lb : ByteArray) (objs : Option ByteArray)
    (files : List (List String × Bytes)) : List CActB :=
  match cmd with
  | .init => (Fast.run .init [] [] []).map .act ++ [.writeHead ByteArray.empty]
  | .recover => (Fast.run .recover ((objs.map ByteArray.toList).getD []) lb.toList []).map .act
  | cmd =>
    match (if needsFull cmd then loadFullA objs lb else loadCA ck lb objs) with
    | .needObjects => [.needObjects]
    | .err e => [.act (.err (e ++ "\n"))]
    | .ok st objLen pending => match cmd with
      | .snapshot _ on ag it rd =>
        if !wfB (mkWorkspace files) then [.act (.err "the directory is not a valid workspace\n")] else
        match st.doSnapshot (mkWorkspace files) on ag it rd with
        | .ok (st', acts) => acts.map .act ++
            ckptActsB (pending + (if on.isNone then 2 else 1)) st'
              (objLen + (appended objFile acts).length) (lb.size + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      | .mergeHeads ag it => match st.doMergeHeads ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActsB (pending + 2) st'
              (objLen + (appended objFile acts).length) (lb.size + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      -- C27-R-modes-land
      | .chmods ag it ops => match st.doChmods ops ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActsB (pending + 2) st'
              (objLen + (appended objFile acts).length) (lb.size + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      | .log => st.showLog.map .act
      | .show none p => (FState.showView st.headView p).map .act
      | .show (some i) p =>
        if st.mainSet.contains i then (FState.showView (st.changeView i) p).map .act
        else [.act (.err s!"change {i} has not landed\n")]
      | .merge c => match st.land c with
        | some st' =>
          let r := writeRecords Codec.bytes [.land c]
          [.act (.append logFile r), .act (say s!"change {c} landed\n")] ++
            ckptActsB (pending + 1) st' objLen (lb.size + r.length) (lastFrameOf r)
        | none => [.act (.err s!"cannot land change {c}\n")]
      | _ => []

/-- **`runCA` is `runCB` on the files' bytes**, so it is `runC` (`runCB_eq`) and
every theorem about a command's actions holds of it. -/
theorem runCA_eq (cmd : Cmd) (ck : ByteArray) (lb : ByteArray) (objs : Option ByteArray)
    (files : List (List String × Bytes)) :
    runCA cmd ck lb objs files = runCB cmd ck lb.toList (objs.map ByteArray.toList) files := by
  cases cmd <;>
    simp only [runCA, runCB, loadFullA_eq, loadCA_eq, loadCB_eq, BA.length_toList] <;>
    rfl

/-! ## The lock-free read

A command that only prints runs without the store lock while the daemon holds
it (`Crash.lockFree`, `lockFree_clean`). Its objects read is the same 133 MB,
so it needs the same treatment. -/

/-- `Crash.valid` on an array: a file whose frames re-encode to its own bytes
is kept as it is, so the common case copies nothing. -/
def validBytesA (o : ByteArray) : ByteArray := if validB o then o else framesB (readFramesB o 0).1

/-- **`validBytesA` holds `Crash.valid`'s bytes.** -/
theorem validBytesA_eq (o : ByteArray) : (validBytesA o).toList = Crash.valid o.toList := by
  have hr := (readFramesB_eq o 0 (Nat.zero_le _)).1
  rw [List.drop_zero] at hr
  have h2 : (readFrames o.toList).1 = (readFramesB o 0).1.map ByteArray.toList := by rw [← hr]
  unfold validBytesA Crash.valid
  cases hv : validB o with
  | true => exact ((validB_iff o).1 hv).symm
  | false =>
    show (framesB (readFramesB o 0).1).toList = frames (readFrames o.toList).1
    rw [framesB_toList, h2]

/-- `Crash.lockFree` on arrays: the log read twice, the objects once. -/
def lockFreeA (l1 o : ByteArray) (m : Crash.Ret) (l2 : ByteArray) : Option (ByteArray × ByteArray) :=
  match m with
  | .enoent => if eqB l1 l2 && validB l1 then some (validBytesA o, l1) else none
  | _ => none

/-- **`lockFreeA` accepts exactly what `Crash.lockFree` accepts, with its
bytes**, so `lockFree_clean` applies to it unchanged. -/
theorem lockFreeA_eq (l1 o : ByteArray) (m : Crash.Ret) (l2 : ByteArray) :
    (lockFreeA l1 o m l2).map (fun p => (p.1.toList, p.2.toList)) =
      Crash.lockFree l1.toList o.toList m l2.toList := by
  have hb : (eqB l1 l2 && validB l1) = true ↔
      (l1.toList = l2.toList ∧ Crash.valid l1.toList = l1.toList) := by
    rw [Bool.and_eq_true, eqB_iff, validB_iff]
  unfold lockFreeA Crash.lockFree
  cases m <;> try rfl
  cases hc : (eqB l1 l2 && validB l1) with
  | true =>
    rw [if_pos (hb.1 hc)]
    show some ((validBytesA o).toList, l1.toList) = some (Crash.valid o.toList, l1.toList)
    rw [validBytesA_eq]
  | false =>
    have h : ¬ (l1.toList = l2.toList ∧ Crash.valid l1.toList = l1.toList) := by
      intro hh
      have hx := hb.2 hh
      rw [hc] at hx
      exact Bool.noConfusion hx
    rw [if_neg h]
    rfl

#print axioms loadFullA_eq
#print axioms loadCA0_eq
#print axioms loadCA_eq
#print axioms runCA_eq
#print axioms validBytesA_eq
#print axioms lockFreeA_eq

end Mochi.Impl.Fast
