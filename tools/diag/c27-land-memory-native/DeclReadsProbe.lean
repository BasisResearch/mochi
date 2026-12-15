import Mochi.Foot.LandReportThin
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot Mochi.Forge
namespace Probe
def declReadsIndexed (v : ReplyRd.View) (c : Change R)
    (span : List String → List Nat → List Nat) : List (Nat × String) :=
  let t := Std.HashSet.ofList (touched c)
  let ds := ReplyRd.declsV v
  let da := ds.toArray
  let byLast := Search.groupByLast da
  let written := (List.range ds.length).filter fun i =>
    ((da[i]?).map fun d => d.ids.any t.contains).getD false
  let w := Std.HashSet.ofList written
  let used := (dedupH (written.flatMap (Search.Index.usesIn da byLast))).filter
    fun j => !w.contains j
  let linesOf (p : List String) : List (Nat × Bytes) := ReplyRd.linesOfV v p
  (written.filterMap fun i => da[i]?.map fun d =>
    (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => da[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmtIds (linesOf e.path) e else e.ids)).map
        (·, nameStr e.name)).flatten

theorem declReadsIndexed_eq (v : ReplyRd.View) (c : Change R)
    (span : List String → List Nat → List Nat) :
    declReadsIndexed v c span = ReplyRd.declReadsV v c span := by
  have h (xs : List Nat) : (Std.HashSet.ofList xs).contains = fun i => decide (i ∈ xs) := by
    funext i
    simp only [Std.HashSet.contains_ofList, List.contains_eq_mem]
  simp only [declReadsIndexed, ReplyRd.declReadsV, List.getElem?_toArray, h, Mochi.Impl.Agent.dedupH_eq, decide_not]


@[noinline] def oldReads (v : ReplyRd.View) (c : Change R) : List (Nat × String) :=
  ReplyRd.declReadsV v c (fun _ ids => ids)

@[noinline] def newReads (v : ReplyRd.View) (c : Change R) : List (Nat × String) :=
  declReadsIndexed v c (fun _ ids => ids)
end Probe

def main : IO UInt32 := do
  for n in [5000,10000,15000] do
    let content := String.join ((List.range n).map fun i => s!"def value_{i} := {i}\n")
    let .ok (st,_) := (default : FState).doSnapshotBA (mkWorkspaceB [(["Probe.lean"],content.toUTF8)]) none "probe" "probe" []
      | throw (IO.userError "snapshot")
    let some o := st.changes[1]? | throw (IO.userError "object")
    let c := Thin.expandT o
    let v := ReplyRd.ofView st.headView
    let input ← IO.mkRef (v,c)
    let output ← IO.mkRef ([] : List (Nat × String))
    let t0 ← IO.monoMsNow
    let (v,c) ← input.get
    output.set (Probe.oldReads v c)
    let t1 ← IO.monoMsNow
    let old ← output.get
    let (v,c) ← input.get
    output.set (Probe.newReads v c)
    let t2 ← IO.monoMsNow
    let new ← output.get
    unless old == new do throw (IO.userError "reads mismatch")
    IO.println s!"lines={n} old_ms={t1-t0} indexed_ms={t2-t1} reads={old.length} mismatches=0"
  return 0
