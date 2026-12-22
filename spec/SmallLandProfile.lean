import Mochi.Remote.ReplanViewsLoaded
import Mochi.Hot.BootRowsFast
import Mochi.Impl.Agent.HeaderGraph
import Mochi.Shell.Store
import Mochi.Hot.OwnSparse
import Mochi.Remote.ReplanViewsU
import Mochi.Foot.Check.P4Semantics

/-! Forced small-land profile on a private production copy. No input-store writes. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def phase {α : Type} (label : String) (f : Unit → IO α) : IO α := do
  IO.println s!"START {label}"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let r ← f ()
  IO.println s!"PHASE {label} {(← IO.monoMsNow) - start} ms"
  (← IO.getStdout).flush
  return r

def forceActs (xs : List Action) : IO Unit := do
  IO.println s!"actions={xs.length} bytes={((Codec.list C.action).enc xs).length}"

@[noinline] def contextNs (memo : ReplanViews.Memo) (req : ReqB) (snap : SnapT) : IO (List (Array Tree.Op) × Nat) := do
  let start ← IO.monoNanosNow
  let ctx := ReplanViews.context memo req snap
  let forced ← IO.mkRef ctx
  let stop ← IO.monoNanosNow
  return (← forced.get, stop - start)

namespace Reference
@[noinline] def snapshotLines (m : ReplanAlign.Memo) (T : Tree.Inode → Option (List ByteArray))
    (b : BuildF) (v : FView) (f : Tree.Inode)
    (th : Thunk (List (Nat × ByteArray))) (bytes : ByteArray) : SnapshotMemo.Result BuildF :=
  match T f with
  | some ls => if eqLinesB (ls.map (·.toList)) bytes then (b, m)
      else SnapshotMemo.lineOpsB m b v f (th.get.map BA.entL) bytes
  | none => SnapshotMemo.lineOpsB m b v f (th.get.map BA.entL) bytes

theorem snapshotLines_eq : @snapshotLines = @SnapshotMemo.lineOpsT := rfl

@[noinline] def p4Compare (st : FState) (on : Option ChangeId) (f g : Tree.Inode) :
    Bool × Thunk (Option P4Shared.Lines) × Thunk (Option P4Shared.Lines) :=
  let bv := P4Shared.baseView st on
  let left := Thunk.mk fun _ => bv.fileLines f
  let right := Thunk.mk fun _ => st.headView.fileLines g
  let same := withPtrEq (bv.get (fileKey f)).asLines (st.headView.get (fileKey g)).asLines
    (fun _ => left.get == right.get)
    (fun he => by
      have h : bv.fileLines f = st.headView.fileLines g := by
        unfold FView.fileLines
        rw [he, P4Shared.sharedEnv st on, P4Shared.sharedTexts st on]
      change (bv.fileLines f == st.headView.fileLines g) = true
      rw [h]
      exact beq_self_eq_true _)
  (same, left, right)
theorem p4Compare_eq : @p4Compare = @P4Shared.compareLines := rfl

def p4Step (st : FState) (on : Option ChangeId)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  if !Search.isLeanPath x.1 then (x, []) else
  match P4Shared.inode lb x.1, P4Shared.inode lm x.1 with
  | some f, some g =>
    let cmp := p4Compare st on f g
    if cmp.1 then (x, []) else P4Shared.withLines cmp.2.1.get cmp.2.2.get x
  | _, _ => p4StepB (P4Shared.baseView st on) st.headView lb lm x
theorem p4Step_eq : @p4Step = @P4Shared.step := by
  funext st on lb lm x
  simp only [p4Step, P4Shared.step, p4Compare_eq]
  rfl

def p4Prepared (m : TreeScene.Memo) (st : FState) (W : WorkspaceB) (on : Option ChangeId) :
    WorkspaceB × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then
      let bv := st.changeView b
      let rs := W.map (p4Step st on (TreeScene.data m bv false).live
        (TreeScene.data m st.headView false).live)
      (rs.map (·.1), rs.flatMap (·.2))
    else (W, [])
  | none => (W, [])
theorem p4Prepared_eq : @p4Prepared = @TreeScene.p4 := by
  funext m st W on
  simp only [p4Prepared, TreeScene.p4, p4Step_eq]
  rfl

def p4Run (st : FState) (W : WorkspaceB) (on : Option ChangeId) :
    WorkspaceB × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then
    let bv := P4Shared.baseView st on
    let rs := W.map (p4Step st on (viewLive bv) (viewLive st.headView))
    (rs.map (·.1), rs.flatMap (·.2))
    else (W, [])
  | none => (W, [])
theorem p4Run_eq : @p4Run = @P4Shared.run := by
  funext st W on
  cases on <;> simp only [p4Run, P4Shared.run, P4Shared.rebase, p4Step_eq]

def baseTree (ops : List Tree.Op) : List (Tree.Inode × Tree.Loc) × List Tree.Inode :=
  let t := lenientPlaces ops
  let R := TreeK.grow t (t.length + 1) []
  ((t.filter fun e => R.contains e.1).map fun e =>
    if t.any (fun e' => e'.2 == e.2 && e'.1 < e.1) then (e.1, (e.2.1, clashName e.2.2 e.1)) else e,
   ((Tree.support ops).filter fun f => TreeK.placeOf ops f == none) ++
    (t.filter fun e => !R.contains e.1 || t.any fun e' => e'.2 == e.2 && e'.1 != e.1).map (·.1))
theorem baseTree_eq (ops : List Tree.Op) : baseTree ops = BaseScan.tree ops := by rfl
-- Keep the original body under a distinct symbol; the csimp cannot rewrite it.
def roots (read : List String → Option (List Bytes)) (files : WorkspaceB) : List (List String) :=
  (files.filter fun (p, b) => Search.isLeanPath p && read p != some (splitLines b.toList)).map (·.1)
theorem roots_eq : @roots = @builtRootsB := by rfl
@[noinline] def reads (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId)
    (rd : List (List String)) : List (List String) :=
  if inp.imports.isEmpty then [] else
  let v := match on with | some n => st.changeView n | none => st.headView
  let vc := fileCache v
  graphReads (parseGraph inp.imports) (roots vc.lookup files) rd
end Reference

def checkSnapshot : IO Nat := do
  let bodies : List Bytes := [[], [10], [10,10], [97], [97,10], [97,10,98], [0,255,10,13]]
  let caches : List (Option (List Bytes)) := [none, some [], some [[]], some [[],[]],
    some [[97]], some [[97],[]], some [[97],[98]], some [[97,10,98]], some [[0,255],[13]]]
  let rendered := [[], [(0, ByteArray.empty)], [(1,"a".toUTF8),(2,"b".toUTF8)],
    [(1,"a".toUTF8),(1,"b".toUTF8)], [(2,"b".toUTF8),(1,"a".toUTF8)]]
  let v := (default : FState).headView
  let builds : List BuildF := [⟨0, #[], #[], []⟩,
    ⟨10, #[.tree 7 (.rm 1)], #[(8,[0,255])], [(["x"],1),(["x"],2)]⟩]
  let encBuild := fun (b : BuildF) =>
    let c : CObj := ⟨0, [], [], ⟨"probe", "snapshot"⟩,
      b.edits.toList, b.texts.toList.map BA.entA⟩
    (Codec.nat.enc b.next ++ cobjC.enc c ++
      (Codec.list (Codec.prod (Codec.list Codec.string) Codec.nat)).enc b.inodes).toByteArray
  let mut count := 0
  let mut changed := 0
  for previous in caches do
    for body in bodies do
      for lines in rendered do
        let bytes := body.toByteArray
        let memos : List ReplanAlign.Memo := [[], [⟨ByteArray.empty, [(0,99)]⟩],
          [⟨ReplanAlign.key (lines.map (·.2.toList)) (splitLines body), [(99,1)]⟩]]
        for m in memos do
          for b in builds do
            for f in [0,1,99] do
              let T := fun g => if g == f then previous.map (List.map List.toByteArray) else none
              let th : Thunk (List (Nat × ByteArray)) := Thunk.mk fun _ => lines
              let old := Reference.snapshotLines m T b v f th bytes
              let new := SnapshotMemo.lineOpsTA m T b v f th bytes
              unless eqB (encBuild old.1) (encBuild new.1) &&
                  ReplanAlign.memoCodec.enc old.2 == ReplanAlign.memoCodec.enc new.2 do
                throw (IO.userError s!"snapshot array/fallback comparison {count}")
              unless eqB (encBuild old.1) (encBuild b) do changed := changed + 1
              count := count + 1
  unless changed > 0 do throw (IO.userError "snapshot matrix never changed a file")
  IO.println s!"snapshot comparisons={count} changed={changed}"
  return count

def checkP4 : IO Nat := do
  let bodies : List ByteArray := ([[], [10], [97], [97,10,98], [0,255,10,13]] : List Bytes).map List.toByteArray
  let seqs := bodies.flatMap fun a => bodies.flatMap fun b =>
    [[], [(0,a)], [(1,a),(2,b)], [(1,a),(1,b)], [(2,a),(1,b)]]
  let opts := none :: seqs.map some
  let mut count := 0
  for a in opts do
    for b in opts do
      let old := a.map (·.map BA.entL) == b.map (·.map BA.entL)
      unless old == P4Array.same a b do throw (IO.userError s!"P4 array equality {count}")
      count := count + 1
  let cs : List CObj := [
    ⟨1, [], [], ⟨"seed", "base proof"⟩,
      [.tree 1 (.mk .root "X.lean" .file),
       .line "f" ["1"] 3 (.ins .start .stop),
       .line "f" ["1"] 4 (.ins (.atom 3) .stop)],
      [(3,"theorem t : True := by".toUTF8),(4,"  trivial".toUTF8)]⟩,
    ⟨2, [1], [], ⟨"peer", "other proof"⟩,
      [.line "f" ["1"] 5 (.del 4), .line "f" ["1"] 6 (.ins (.atom 3) .stop)],
      [(6,"  exact True.intro".toUTF8)]⟩]
  let ob := (frames (cs.map cobjC.enc)).toByteArray
  let lb := (writeRecords Codec.bytes (cs.flatMap fun c => [.submit (objHash (cobjC.enc c)), .land c.id])).toByteArray
  let .ok st := FState.loadB ob lb | throw (IO.userError "P4 fixture failed to load")
  let states := [(default : FState), st, {st with texts := {}}, {st with mainSet := {}}, {st with head := {}}]
  let paths : List (Option (List (Tree.Inode × List String))) := [none, some [],
    some [(1,["X.lean"])], some [(2,["X.lean"]),(1,["X.lean"])],
    some [(1,["other"]),(1,["X.lean"])], some [(999,["missing.lean"])]]
  let edited : WorkspaceB := [(["X.lean"],"theorem t : True := by\n  constructor\n".toUTF8)]
  let files : WorkspaceB := edited ++ [(["raw.bin"],bodies[4]!),(["missing.lean"],"?".toUTF8),
    (["X.Lean"],"upper".toUTF8),([],ByteArray.empty)]
  let mut dropped := 0
  for s in states do
    for on in [none, some 0, some 1, some 2, some 99] do
      for f in [0,1,2,999] do
        for g in [0,1,2,999] do
          let old := Reference.p4Compare s on f g
          let new := P4Array.compareLines s on f g
          unless old.1 == new.1 && old.2.1.get == new.2.1.get && old.2.2.get == new.2.2.get do
            throw (IO.userError s!"P4 comparison/fallback {count}")
          count := count + 1
      for left in paths do
        for right in paths do
          for x in files do
            let old := Reference.p4Step s on left right x
            let new := P4Array.step s on left right x
            unless eqWB [old.1] [new.1] && old.2 == new.2 do
              throw (IO.userError s!"P4 step {count}")
            count := count + 1
      for w in [[], edited, files, files.reverse, edited ++ edited] do
        let old := Reference.p4Run s w on
        let new := P4Array.run s w on
        unless eqWB old.1 new.1 && old.2 == new.2 do
          throw (IO.userError s!"P4 complete {count}")
        if !old.2.isEmpty then dropped := dropped + 1
        count := count + 1
  unless dropped > 0 do throw (IO.userError "P4 matrix never replaced a contested proof")
  IO.println s!"P4 cases={count} nonempty proof-replacement results={dropped}"
  return count

def check : IO UInt32 := do
  let paths := [["a.lean"], ["A.Lean"], ["src", "b.lean"], ["README.md"], [], ["missing.lean"]]
  let bodies : List Bytes := [[], [10], [10,10], [97], [97,10], [97,10,98], [0,255,10,13]]
  let old : List (Option (List Bytes)) := [none, some [], some [[]], some [[],[]],
    some [[97]], some [[97],[]], some [[97],[98]], some [[97,10,98]], some [[0,255], [13]]]
  let mut count := 0
  for previous in old do
    for body in bodies do
      for reverse in [false,true] do
        let fs := paths.map fun p => (p, body.toByteArray)
        let fs := if reverse then (fs ++ fs).reverse else fs
        let read := fun p => if p == ["missing.lean"] then none else previous
        let a := Reference.roots read fs
        let b := BuiltRootsStream.roots read fs
        let readA := fun p => (read p).map (List.map List.toByteArray)
        let c := BuiltRootsStream.rootsA readA fs
        unless a == b && b == c do throw (IO.userError s!"root comparison {count}")
        count := count + 1
  let graph : IGraph := [(["a.lean"], [["b.lean"]]), (["b.lean"], [])]
  for g in [ByteArray.empty, (HeaderGraph.render graph).toByteArray] do
    let inp : InputB := { imports := g }
    for fs in [[], [(["README.md"], "doc".toUTF8)], [(["a.lean"], "new".toUTF8)],
        [(["a.lean"], "first".toUTF8), (["a.lean"], "second".toUTF8)],
        [(["a.lean"], "a".toUTF8), (["b.lean"], "b".toUTF8)]] do
      for on in [none, some 1] do
        for rd in [[], [["b.lean"]]] do
          let before := Reference.reads inp.meta fs (default : FState) on rd
          let after := buildReadsBA inp.meta fs (default : FState) on rd
          unless before == after do throw (IO.userError s!"complete build-read comparison {count}")
          count := count + 1
  let ops : List Tree.Op := [
    ⟨1, .mk .root "a" .file, []⟩, ⟨2, .mk .root "a" .dir, []⟩,
    ⟨1, .mk .root "other" .dir, []⟩, ⟨3, .mk (.inode 2) "b" .file, [1,2]⟩,
    ⟨4, .mv 1 (.inode 2) "a", [1,2]⟩, ⟨5, .rm 1, [1,4]⟩,
    ⟨6, .mv 1 (.inode 99) "orphan", []⟩, ⟨7, .mv 2 (.inode 2) "cycle", [2]⟩,
    ⟨0, .rm 99, [0,99]⟩, ⟨2, .mv 2 (.inode 1) "cycle", [2,1]⟩]
  let mut cases : List (List Tree.Op) := [[]]
  let mut layer : List (List Tree.Op) := [[]]
  for _ in [:3] do
    layer := layer.flatMap fun xs => ops.map fun o => o :: xs
    cases := cases ++ layer
  for os in cases do
    unless Reference.baseTree os == BaseScanIndexed.tree os do
      throw (IO.userError s!"base-tree comparison {count}")
    count := count + 1
  let change (i : Nat) (deps : List Nat) (es : List CEdit) (intent : String) : Change R :=
    Forge.Thin.expandT ⟨i, deps, [], ⟨"probe", intent⟩, es, []⟩
  let a := change 1 [] [.line "f" ["1"] 11 (.del 0), .line "f" ["2"] 12 (.del 0)] "write"
  let b := change 2 [1] [.tree 21 (.rm 1)] "remove"
  let c := change 3 [1,2] [.line "f" ["1"] 31 (.del 0)] "resolve F1"
  let cyc := change 1 [1,3] [.line "f" ["1"] 41 (.del 0)] "resolve F99"
  let empty := change 9 [] [] "empty"
  let weird := change 8 [99] [.line "f" ["01"] 81 (.del 0), .line "f" ["bad"] 82 (.del 0)] "aliases"
  let mut nonempty := 0
  for os in cases do
    for changes in [[], [a], [a,b,c], [c,b,a], [a,a,cyc]] do
      for main in [[], [1], [1,2,3], [3,2,1,3]] do
        let src : Forge.Repo.Src := ⟨changes, main, fun _ => none, os, fun _ => none⟩
        for q in [(fun _ => false), (fun _ => true), (fun f => f == 1), (fun f => f == 99)] do
          let old := ResolveOwn.indexed src q
          let new := OwnSparse.indexed src q
          unless old == new do throw (IO.userError s!"own-index comparison {count}")
          if !old.isEmpty then nonempty := nonempty + 1
          count := count + 1
        for mine in [a,b,c,cyc,empty,weird] do
          let old := if mine.edits.isEmpty then [] else ResolveOwn.own src mine
          let new := OwnSparse.ownCheap src mine
          unless old == new do throw (IO.userError s!"complete own check {count}")
          count := count + 1
  unless nonempty > 0 do throw (IO.userError "own-index matrix never took the dropped branch")
  IO.println s!"nonempty own-index cases {nonempty}"
  count := count + (← checkP4)
  count := count + (← checkSnapshot)
  IO.println s!"comparisons {count}; mismatches 0"
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["check"] then return ← check
  if let "p4-semantics" :: rest := args then return ← P4Semantics.run rest
  let [store, out, mode] := args | throw (IO.userError "smalllandprofile STORE OUTPUT_PREFIX capture|parts|whole")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let st ← phase "load (setup)" fun _ => do
    let s ← IO.ofExcept (FState.loadB ob lb)
    IO.println s!"changes={s.storeOrder.size} main={s.main.size} head={s.main.back?}"
    return s
  let [h] := st.frontier | throw (IO.userError
    s!"fixture needs one head, got {st.frontier}; run mochi merge-heads on a private copy first")
  let files ← phase "workspace (setup)" fun _ => do
    let some fs := viewFilesB st.headView | throw (IO.userError "head does not flatten")
    unless fs.any (·.1 == ["README.md"]) do throw (IO.userError "README missing")
    let fs := fs.map fun (p,b) => (p, if p == ["README.md"] then b ++ "\nprivate small land fixture\n".toUTF8 else b)
    IO.println s!"files={fs.length} bytes={fs.foldl (fun n f => n+f.2.size) 0}"
    return fs
  let i : InputB := {
    files := files
    base := (Base.change h).render.toUTF8
    imports := (HeaderGraph.render (HeaderGraph.headerGraphB files)).toByteArray
    now := 1729 }
  let ws := "small-land-profile"
  let it := "private small land fixture"
  let req := ReqB.agent (.land ws none it [] true) i
  -- Opaque IO references retain whole inputs across clocks, so neither first
  -- materialization nor final state release is attributed to a tiny phase.
  let pinned ← IO.mkRef (st, i.meta, files)
  IO.FS.writeBinFile (out ++ ".request.bin") (encodeAgentB (.land ws none it [] true) i)
  if mode == "capture" then
    let cached ← try pure (some (← IO.FS.readFile (store ++ "/.mochi-flags")))
      catch _ => pure none
    if let some text := cached then
      let lh := lb.foldl (fun r a => mixHash r (hash a)) 7
      let header := ((text.splitOn "\n").headD "").splitOn " "
      unless header == ["mochi-flags", "1", toString lb.size, toString lh, toString st.main.size] do
        throw (IO.userError "cached flags do not match the exact input log")
      IO.FS.writeFile (out ++ ".flags") text
      IO.println "flags: reused matching native flags-table output (setup)"
      return 0
    let (_, rows) ← phase "flags (setup)" fun _ => do
      let r ← IO.ofExcept (loadRowsHashB ob lb)
      IO.println s!"rows={r.2.length}"
      return r
    let lh := lb.foldl (fun r a => mixHash r (hash a)) 7
    let body := String.join (rows.map fun (n, fs) => s!"{n} {String.join (fs.map fun f => match f with | .clean => "k" | .conflicted => "c" | .stale => "s")}\n")
    IO.FS.writeFile (out ++ ".flags") (s!"mochi-flags 1 {lb.size} {lh} {st.main.size}\n" ++ body)
    return 0
  if mode == "reads" then
    let mut expected : Option ByteArray := none
    for old in [true, false, false, true] do
      let b ← phase (if old then "original build reads" else "array build reads") fun _ => do
        let r := if old then Reference.reads i.meta files st (some h) []
          else buildReadsBA i.meta files st (some h) []
        let b := ((Codec.list (Codec.list Codec.string)).enc r).toByteArray
        IO.println s!"reads={r.length} bytes={b.size}"
        return b
      if let some e := expected then
        unless eqB b e do throw (IO.userError "build-read list differs")
      expected := some b
    IO.println "mismatches 0"
    return 0
  let S : SnapT := ⟨Thunk.pure ob, .empty, lb, .ok st⟩
  let heldSnap ← IO.mkRef S
  if mode == "contexts" || mode == "focus" then
    let ks := ReplanViews.keys req S
    let trees : TreeGuardMemo.Memo := ks.map fun (a, _) =>
      ⟨a, (TreeK.flatten ⟨a.toList⟩).isSome⟩
    let warm : ReplanViews.Memo := ⟨⟨[], trees⟩, ReplanViews.warm [] ks⟩
    let heldMemo ← IO.mkRef warm
    for (label, memo) in [("cold", ReplanViews.empty), ("warm", warm)] do
      for _ in [:4] do
        let (ctx, ns) ← contextNs memo req S
        IO.println s!"retained packet context {label} {ns} ns; arrays={ctx.length} ops={ctx.map Array.size}"
        IO.println s!"retained outside clock: {ctx.length}/{(← heldMemo.get).views.length}/{(← heldSnap.get).l.size}/{(← pinned.get).1.main.size}"
    if mode == "contexts" then return 0
  let tab ← phase "TabI.build (setup)" fun _ => do
    let t := TabI.build st h
    IO.println s!"entries={t.m.size}"
    return some t
  if mode == "trees" then
    let tops := (st.headView.get treePath).treeOps.toList
    let enc := Codec.prod (Codec.list (Codec.prod Codec.nat (Codec.prod parentC Codec.string))) (Codec.list Codec.nat)
    let mut expected : Option ByteArray := none
    for old in [true, false, false, true] do
      let b ← phase (if old then "original base tree" else "indexed base tree") fun _ => do
        let t := if old then Reference.baseTree tops else BaseScan.tree tops
        let b := (enc.enc t).toByteArray
        IO.println s!"ops={tops.length} bytes={b.size}"
        return b
      if let some e := expected then
        unless eqB b e do throw (IO.userError "base tree differs")
      expected := some b
    IO.println "mismatches 0"
    return 0
  if mode == "whole" then
    let _ ← phase "complete planner packet" fun _ => do
      let res := ReplanViewsLoaded.guardedU ReplanViews.empty true none none tab 1729 req S
      let ctx := ReplanViews.context ReplanViews.empty req S
      let bytes := (ReplanViews.encode ReplanViews.empty ctx res).toByteArray
      IO.FS.writeBinFile (out ++ ".packet") bytes
      IO.FS.writeBinFile (out ++ ".plan") (encodePlan res.1).toByteArray
      IO.println s!"bytes={bytes.size} batch={res.1.batch.isSome}"
    return 0
  let w ← phase "tree scenes" fun _ => do
    let w := ReplanViews.warm [] (ReplanViews.keys req S)
    IO.println s!"bytes={((Codec.list TreeScene.dataCodec).enc (w.map (·.data))).length}"
    return w
  let heldViews ← IO.mkRef w
  let prep := TreeScene.readers w
  let inp := i.meta
  let on := some h
  if mode == "p4-plans" then
    let retained ← IO.mkRef ([] : List ByteArray)
    let ctx := ReplanViews.context ReplanViews.empty req S
    let oldPrep : ReplanPrepared.Readers := { prep with p4 := Reference.p4Prepared w }
    let heldReaders ← IO.mkRef (oldPrep, prep, ctx)
    for old in [true, false, false, true] do
      let reader := if old then oldPrep else prep
      let bytes ← phase (if old then "whole plan original prepared P4" else "whole plan array prepared P4") fun _ => do
        let res := ReplanPrepared.mkU reader [] true none none tab 1729 req S
        let chk := TreeGuardMemo.guard [] (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st res.1
        let r := (ReplanViews.encode ReplanViews.empty ctx
          (chk.1, ⟨⟨res.2,chk.2⟩,w⟩)).toByteArray
        IO.println s!"packet_bytes={r.size} batch={chk.1.batch.isSome}"
        return r
      if let e :: _ := ← retained.get then
        unless eqB e bytes do throw (IO.userError "complete retained planner packet differs")
      retained.modify (bytes :: ·)
    IO.println s!"retained plans: {(← retained.get).length}/{(← heldReaders.get).2.2.length}/{(← heldViews.get).length}/{(← pinned.get).1.main.size}"
    IO.println "mismatches 0 (only prepared P4 varies; ordinary P4 is optimized in both)"
    return 0
  if mode == "p4-pairs" then
    let retained ← IO.mkRef ([] : List (WorkspaceB × List (List String × String)))
    for old in [true, false, false, true] do
      let r ← phase (if old then "original P4 complete" else "array P4 complete") fun _ => do
        let r := if old then Reference.p4Run st files on else P4Array.run st files on
        IO.println s!"files={r.1.length} dropped={r.2.length}"
        return r
      if let e :: _ := ← retained.get then
        unless eqWB e.1 r.1 && e.2 == r.2 do throw (IO.userError "complete P4 differs")
      retained.modify (r :: ·)
    IO.println s!"retained P4 pairs: {(← retained.get).length}/{(← heldViews.get).length}/{(← pinned.get).1.main.size}"
    IO.println "mismatches 0"
    return 0
  if mode == "p4" then
    let bv := P4Shared.baseView st on
    IO.println s!"head alias marker={st.headIs}"
    let live ← phase "P4 live directories" fun _ => do
      let r := (viewLive bv, viewLive st.headView)
      IO.println s!"paths={r.1.map List.length}/{r.2.map List.length}"
      return r
    let heldLive ← IO.mkRef live
    let inodes ← phase "P4 path selection" fun _ => do
      let r := (files.filter (Search.isLeanPath ·.1)).map fun x =>
        (P4Shared.inode live.1 x.1, P4Shared.inode live.2 x.1)
      IO.println s!"pairs={r.length}"
      return r
    let heldInodes ← IO.mkRef inodes
    let cmp ← phase "P4 graph comparison" fun _ => do
      let r := inodes.filterMap fun (f, g) => do
        let f ← f
        let g ← g
        return P4Shared.compareLines st on f g
      IO.println s!"compared={r.length} equal={(r.filter (·.1)).length}"
      return r
    let heldCmp ← IO.mkRef cmp
    let r ← phase "P4 complete retained" fun _ => do
      let r := p4OnB st files on
      IO.println s!"files={r.1.length} dropped={r.2.length}"
      return r
    let heldResult ← IO.mkRef r
    IO.println s!"retained P4: {(← heldLive.get).1.map List.length}/{(← heldInodes.get).length}/{(← heldCmp.get).length}/{(← heldResult.get).1.length}/{(← heldViews.get).length}/{(← pinned.get).1.main.size}"
    return 0
  let _ ← phase "prior landing" fun _ => IO.println s!"prior={priorLandingWBU st (preSt st) ws it (.change h) files}"
  let gr ← phase "buildReadsBA (linked implementation)" fun _ => do
    let r := buildReadsBA inp files st on []
    IO.println s!"reads={r.length}"
    return r
  let fs ← phase "fields" fun _ => do
    let r := prep.fieldStatus st on files
    IO.println s!"fields={r.1.length}/{r.2.1.length}/{r.2.2.length}"
    return r
  let preflight ← if mode == "rank" then
    phase "P4 prepared (U preflight)" fun _ => do
      let r := prep.p4 st files on
      IO.println s!"files={r.1.length} dropped={r.2.length}"
      return r
    else pure (files, [])
  let heldPreflight ← IO.mkRef preflight
  let _ ← phase "undecided and U overlap gate" fun _ => do
    let us := prep.undecided st on []
    let la := leftAloneIf st (mkWorkspaceB preflight.1) on us
    IO.println s!"undecided={(undecidedOf la us).length} left_alone={la.length}"
  let pr ← phase "P4 actual" fun _ => do
    let r := p4OnB st files on
    IO.println s!"files={r.1.length} dropped={r.2.length}"
    return r
  if mode != "rank" then
    let _ ← phase "P4 cached alternative" fun _ => do
      let r := prep.p4 st files on
      IO.println s!"files={r.1.length} dropped={r.2.length}"
      return r
    pure ()
  let stored ← phase "snapshot" fun _ => do
    let r := SnapshotMemo.landStoreG [] tab ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st pr.1 (wsDir ws) ws it gr on st.nextChange
    forceActs r.1
    return r
  let some (.ok st2) ← phase "afterOn" fun _ => do
      let r := afterOn st stored.1
      IO.println s!"post={r.map fun x => x.toOption.map (·.main.size)}"
      return r
    | throw (IO.userError "poststate")
  let rep ← phase "report" fun _ => do
    let r ← IO.ofExcept (Agent.ResolveThin.report st2 st.nextChange)
    IO.println s!"edits={r.2.1.edits.length} flags={r.2.2.flags.length}"
    return r
  let heldReply ← IO.mkRef (rep, inp, files, fs)
  let extra := ReplanDelta.landExtra inp files true gr fs
  if mode == "own" || mode == "focus" then
    let src := srcWith rep.1 (Forge.Thin.storeOfT rep.1)
    let w := Std.HashSet.ofList rep.2.1.writes
    let rm := Std.HashSet.ofList (rmInodes rep.2.1)
    let q := fun f => w.contains (fileKey f) || rm.contains f
    let held ← IO.mkRef (src, q)
    let mut expected : Option ByteArray := none
    for old in [true,false,false,true] do
      let b ← phase (if old then "original own index" else "sparse own index") fun _ => do
        let r := if old then ResolveOwn.own src rep.2.1 else OwnSparse.own src rep.2.1
        let b := ((Codec.list (Codec.prod Codec.nat (Codec.list Codec.nat))).enc r).toByteArray
        IO.println s!"own={r.length} bytes={b.size}"
        return b
      if let some e := expected then
        unless eqB b e do throw (IO.userError "own index differs")
      expected := some b
    IO.println s!"retained outside clock: {(← held.get).1.main.length}/{(← heldReply.get).1.1.main.size}/{(← heldSnap.get).l.size}/{(← pinned.get).1.main.size}"
    IO.println "mismatches 0"
    return 0
  if mode == "reply" then
    let (_, c, r) := rep
    let st2 := rep.1
    let ss ← phase "reply store" fun _ => do
      let ss := Forge.Thin.storeOfT st2
      IO.println s!"changes={ss.length}"
      return ss
    let src := srcWith st2 ss
    let _ ← phase "reply own dropped files" fun _ => do
      let lost := ResolveOwn.ownCheap src c
      IO.println s!"bytes={((Codec.list (Codec.prod Codec.nat (Codec.list Codec.nat))).enc lost).length}"
    let spans ← phase "reply grouped spans" fun _ => do
      let q := pastQ st2 (ordOK st2) c.id
      let p := inPastQ st2 c.id q
      let spans := ResolveOwn.groupedSpans st2 ss c p
      IO.println s!"paths={spans.length}"
      return spans
    let _ ← phase "reply declaration reads" fun _ => do
      let ds := DeclSkip.reads (st2.changeView c.id) c (spanWith spans)
      IO.println s!"bytes={((Codec.list (Codec.prod Codec.nat Codec.string)).enc ds).length}"
    let _ ← phase "reply hunks" fun _ => do
      let hh := ReplanAlign.report stored.2 st2 src c r
      IO.println s!"bytes={((Codec.prod (Codec.list (Codec.prod (Codec.list Codec.string) Codec.string))
        (Codec.list (Codec.prod (Codec.list Codec.string) (Codec.prod Codec.nat Codec.string)))).enc hh.1).length}"
    let _ ← phase "reply report JSON" fun _ => do
      IO.println s!"bytes={(Forge.Json.J.enc (.obj (reportJ src ss c r))).length}"
    let _ ← phase "reply extra" fun _ => do
      let x := extra st2 c r
      forceActs x.1
      IO.println s!"bytes={(Forge.Json.J.enc (.obj x.2.1)).length} code={x.2.2}"
    IO.println s!"retained outside clock: {(← heldReply.get).1.1.main.size}/{(← heldSnap.get).l.size}/{(← pinned.get).1.main.size}"
    return 0
  let res ← phase "reply" fun _ => do
    let r := ReplanReplyFast.reply stored.2 inp true ws (wsDir ws) st.nextChange (fun s _ c r => extra s c r) pr.2 false (.ok rep)
    forceActs r.1
    return r
  let acts := noOut true stored.1 ++ res.1
  let _ ← phase "extend and retry" fun _ => do
    let s ← IO.ofExcept (st.extend (readLog (appendedTo objFile acts)) (readLog (appendedTo logFile acts)))
    IO.println s!"prior={priorLandingWB s (preHint st s st.nextChange) ws it (.change h) files}"
  let guarded ← phase "guard only" fun _ => do
    let r := TreeGuardMemo.guard [] (TreeGate.checkedReqB req) (some (.change h)) S.st (ReplanMemo.actsPlan acts)
    IO.println s!"guard_bytes={(encodePlan r.1).length} entries={r.2.length}"
    return r
  let ctx ← phase "packet context" fun _ => do
    let ctx := ReplanViews.context ReplanViews.empty req S
    IO.println s!"context_arrays={ctx.length} ops={ctx.map Array.size}"
    return ctx
  let _ ← phase "packet encoding" fun _ => do
    let bytes := (ReplanViews.encode ReplanViews.empty ctx
      (guarded.1, ⟨⟨res.2,guarded.2⟩,w⟩)).toByteArray
    IO.println s!"bytes={bytes.size}"
  IO.println s!"retained outside clock: {(← heldReply.get).1.1.main.size}/{(← heldSnap.get).l.size}/{(← pinned.get).1.main.size}"
  IO.println s!"retained preparation: {(← heldViews.get).length}/{(← heldPreflight.get).1.length}"
  return 0
