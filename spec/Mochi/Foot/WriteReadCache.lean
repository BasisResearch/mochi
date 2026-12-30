import Mochi.Foot.FlatAdvance
import Mochi.Foot.TypedPaths
import Mochi.Hot.BuiltRootsStream

namespace Mochi.Foot.WriteReadCache
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def cache (tab : Option TabI) (R : Rd) (on : Option ChangeId) : FileCache :=
  let fs := Thunk.mk fun _ => (viewLiveRd (baseGetRd R on)).getD []
  ⟨fs, PathCache.contents fs (fun f => ((fileLinesTab tab R on f).map (·.map BA.entL)).map (·.map (·.2)))⟩

theorem cache_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (on) :
    cache tab R on = readCache R (baseGetRd R on) := by
  simp only [cache,readCache,fileLinesTab_eq tab I hR ht]

def graph (tab : Option TabI) (R : Rd) (inp : Input) (files : WorkspaceB)
    (on : Option ChangeId) (rd : List (List String)) : List (List String) :=
  let vc := cache tab R on
  replacedReads (baseGetRd R on treePath).treeOps.toList (R.head treePath).treeOps.toList vc.lookup (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRootsB vc.lookup files) rd

theorem graph_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (inp files on rd) :
    graph tab R inp files on rd = buildReadsRd R inp files on rd := by
  rw [buildReadsRd_eq_M]
  simp only [graph,buildReadsRdM,cache_eq tab I hR ht]

def cacheA (tab : Option TabI) (R : Rd) (on : Option ChangeId) :
    Thunk (Std.HashMap (List String) (Unit → Option (List ByteArray))) :=
  let fs := Thunk.mk fun _ => (viewLiveRd (baseGetRd R on)).getD []
  PathCache.contents fs (fun f => (fileLinesTab tab R on f).map (·.map Prod.snd))

theorem cacheA_lookup_eq (tab : Option TabI) (R : Rd) (on : Option ChangeId) (p : List String) :
    (PathCache.lookup (cacheA tab R on) p).map (List.map ByteArray.toList) =
      (cache tab R on).lookup p := by
  simp only [cacheA,cache,FileCache.lookup,PathCache.contents_eq,Thunk.get,
    Option.map_bind,Function.comp_def,Option.map_map,List.map_map,BA.entL]

def graphA (tab : Option TabI) (R : Rd) (inp : Input) (files : WorkspaceB)
    (on : Option ChangeId) (rd : List (List String)) : List (List String) :=
  let vc := cacheA tab R on
  replacedReads (baseGetRd R on treePath).treeOps.toList (R.head treePath).treeOps.toList (fun p => (PathCache.lookup vc p).map (List.map ByteArray.toList)) (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (BuiltRootsStream.rootsA (PathCache.lookup vc) files) rd

theorem graphA_eq_graph (tab : Option TabI) (R : Rd) (inp : Input) (files : WorkspaceB)
    (on : Option ChangeId) (rd : List (List String)) :
    graphA tab R inp files on rd = graph tab R inp files on rd := by
  have he : (fun p => (PathCache.lookup (cacheA tab R on) p).map (List.map ByteArray.toList)) =
      (cache tab R on).lookup := funext (cacheA_lookup_eq tab R on)
  simp only [graphA,graph,BuiltRootsStream.rootsA_eq,BuiltRootsStream.roots_eq,he]

theorem graphA_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (inp files on rd) :
    graphA tab R inp files on rd = buildReadsRd R inp files on rd := by
  rw [graphA_eq_graph,graph_eq tab I hR ht]

def fields (tab : Option TabI) (R : Rd) (on : Option ChangeId) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  -- the board only when both sides changed it: what could conflict (and it is large)
  let bc := cache tab R on
  let hc := cache tab R none
  let both := fun (p : List String) =>
    let bb := Agent.cacheBytes bc p
    (files.lookup p).map ByteArray.toList != bb && Agent.cacheBytes hc p != bb
  let ps := (typedPathsCoveredRd R R.head files).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match Agent.cacheFields bc p, Agent.cacheFields hc p,
        (match (files.lookup p).map ByteArray.toList with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (Agent.cacheBytes bc p)) (txt (Agent.cacheBytes hc p)) (txt ((files.lookup p).map ByteArray.toList))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)


theorem fields_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (on files) :
    fields tab R on files = fieldStatusRd R on files := by
  rw [← fieldStatusPathsRd_eq]
  simp only [fields,fieldStatusPathsRd,fieldStatusWithPathsRd,cache_eq tab I hR ht,baseGetRd]
  rfl

#print axioms cache_eq
#print axioms graph_eq
#print axioms cacheA_lookup_eq
#print axioms graphA_eq_graph
#print axioms graphA_eq
#print axioms fields_eq
end Mochi.Foot.WriteReadCache
