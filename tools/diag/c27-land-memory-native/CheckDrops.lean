import Mochi.Foot.LandReportThin

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot Mochi.Forge

def main : IO UInt32 := do
  let files : WorkspaceB := [(["a.txt"],"a\nb\n".toUTF8),(["b.txt"],"b\n".toUTF8)]
  let .ok (s,_) := (default : FState).doSnapshotBA (mkWorkspaceB files) none "seed" "seed" []
    | throw (IO.userError "seed")
  let .ok (t,_) := s.doSnapshotBA (mkWorkspaceB (files.drop 1)) (some 1) "remove" "remove; resolve F1 F2" []
    | throw (IO.userError "remove")
  let some o := s.changes[1]? | throw (IO.userError "seed object")
  let malformed : CObj := ⟨o.id,[2,3,4,5,6,7,8,9],o.reads,
    ⟨"fixture","repair; resolve F1 F2 F3 F4"⟩,
    (List.range 6).map (fun f => CEdit.tree (900+f) (.rm f)) ++ o.edits,o.texts⟩
  let original := Rd.ofState s
  let bad := {original with obj := fun i => if i == 1 then some malformed else original.obj i}
  let readers := [Rd.ofState s,Rd.ofState t,Rd.ofState (default : FState),bad]
  let mut count := 0
  let mut cached := 0
  let mut fallback := 0
  for base in readers do
    for main in [base.main,#[],#[1,1,2,99],#[1]] do
      for order in [base.storeOrder,#[],#[1,2,1,999],#[1]] do
        let R := {base with main,storeOrder := order}
        let D := LandDrops.prepare R
        -- Also force the existing reachability fallback with a zero-fuel
        -- context; its metadata/edges and latest-query certificate stay aligned.
        let short : LandDrops.Data :=
          ⟨D.edges,D.adj,0,D.tag,LandDrops.pastThunk D.adj 0 D.tag,D.rows⟩
        for context in [D,short] do
          for id in [0,1,2,99] do
            if (LandDrops.query context id).get.2.isSome then cached := cached+1
            else fallback := fallback+1
          for f in List.range 13 do
            unless LandDrops.byData context f == ReplyRd.droppedBy R f do
              throw (IO.userError s!"droppedBy mismatch {count}/{f}")
            count := count+1
        for cache in ([⟨{}⟩,makeKeys R.obj R.storeOrder.toList] : List KeyCache) do
          for q in ([fun _ => false,fun _ => true,fun f => f % 2 == 0,fun f => f == 1] : List (Nat → Bool)) do
            unless LandDrops.on cache R q == ReplyRd.droppedOnKeys cache R q do
              throw (IO.userError s!"droppedOn mismatch {count}")
            count := count+1
          for c in [Thin.expandT o,Thin.expandT malformed] do
            unless LandDrops.own cache R c == ReplyRd.droppedOwnKeys cache R c do
              throw (IO.userError s!"droppedOwn mismatch {count}")
            count := count+1
  unless cached > 0 && fallback > 0 do throw (IO.userError "missing ancestor-query branch coverage")
  IO.println s!"dropped-file comparisons {count}; cached queries {cached}; fallback queries {fallback}; mismatches 0"
  return 0
