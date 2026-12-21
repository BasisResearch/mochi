import Mochi.Foot.DeclNativeSkip
import Mochi.Foot.RefreshByteViews
namespace Mochi.Foot.LocalResolveReply
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.NativeThin
set_option maxHeartbeats 2000000

def touches (v : RefreshByteViews.View) (c : Change R) : Bool :=
  let ids := Std.HashSet.ofList (touched c)
  (ReplyRd.livePairs v.toView).any fun (f,p) => Search.isLeanPath p &&
    ((v.lines f).getD []).any (fun x => ids.contains x.1)

theorem touches_eq (v : RefreshByteViews.View) (c : Change R) :
    touches v c = DeclTouched.touches v.toView c := by
  unfold touches DeclTouched.touches
  apply congrArg (fun fn => (ReplyRd.livePairs v.toView).any fn)
  funext x
  obtain ⟨f,p⟩ := x
  cases ho : v.lines f <;>
    simp only [RefreshByteViews.View.toView,ho,Option.map_none,Option.map_some,
      Option.getD_none,Option.getD_some,List.any_nil,List.any_map,Function.comp_def,BA.entL]

def reads (R : Rd) (on : Option ChangeId) (c : Change Mochi.Impl.R)
    (span : List String → List Nat → List Nat) : List (Nat × String) :=
  let v := RefreshByteViews.view R on
  if (touched c).isEmpty then [] else
    if touches v c then NativeThin.declReadsIndexed v.toView c span else []

theorem reads_eq (R : Rd) (on : Option ChangeId) (c : Change Mochi.Impl.R)
    (span : List String → List Nat → List Nat) :
    reads R on c span = NativeThin.declReadsIndexed (ReplyRd.view R on) c span := by
  simp only [reads,touches_eq,RefreshByteViews.view_eq]
  exact DeclNativeSkip.reads_eq (ReplyRd.view R on) c span

@[nospecialize] def replyIndexed (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Mochi.Forge.Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let q := ReplyRd.pastKeys cache R2 c.id
    let P := ReplyRd.inPastScan R2 c.id q
    let src := ReplyRd.src R2 []
    let (xev, xj, xcode) := extra st [] c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := reads R2 (some c.id) c (spanWith (LandSpan.spanTab R2 (ReplyRd.view R2 (some c.id)) c P))
    let M' := R2.main.toList.filter (· != c.id)
    let mainSet := Std.HashSet.ofList R2.main.toList
    let dwit := ReplyRd.witnesses R2 (fun i => mainSet.contains i && i != c.id) c P rs
    let dstale := !dwit.isEmpty
    -- C17: the elaborated-facts gate (P1-P3), from the facts `leanfacts` wrote.
    -- The workspace's base is `WS/.mochi/base`, which is what `leanfacts write WS`
    -- labels its facts with; a workspace on the head is labelled with `main`'s tip.
    let wsBase : Option ChangeId := match Base.parse inp.base with
      | some (.change n) => some n
      | _ => M'.getLast?
    -- and the statement fingerprints' flags added to P1 (`withFp`, never weaker)
    -- (`leanfacts statements` writes them after the workspace's facts: `parseWsFacts`)
    let (wsf, fpf) := Facts.parseWsFacts inp.wsFacts
    let gv0 := Facts.gateVerdict (Facts.parsePolicy inp.pinned) (Facts.parseFactsFile inp.facts)
      wsf (M'.getLast?) wsBase r.flags
    let gv := Facts.withFp gv0 fpf wsBase
    let gvF := gv.fields ++ [("fingerprint", .bool (Facts.fpApplies gv0 fpf wsBase).isSome)]
    let lost := (LandDrops.own cache R2 c).filter fun (f, cs) => removesB c f || cs.contains c.id
    let treeBad := decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty
    let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
      (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
    let lostText : List String := lost.map fun (f, cs) =>
      if cs.contains c.id then
        s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
      else
        s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
          ", ".intercalate (cs.map (ReplyRd.label R2)) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {ws}"
    let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
      ("changes", .arr (cs.map .num))])
    let treeText : List String := if treeBad then
      [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
        " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
    let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (ReplyRd.agent R2 j)),
      ("decls", .arr (ds.map .str))])
    -- C14 P4: resolve proof-irrelevant conflicts on `main`
    let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
    (if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
      ("dropped", p4J)]]) ++
    let (chg, sds) := ReplyRd.reportHunksW R2 src c r
    let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
    let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
      ("workspace", .str (ReplyRd.agent R2 i)), ("diff", .str d)])
    (if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ ReplyRd.reportJ src R2 c r ++
      [("changed", chgJ), ("sides", sdsJ)] ++
      [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
        ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
      replyTail code))]
     else ReplyRd.reportLines src R2 r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
      chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
      sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {ReplyRd.label R2 i}'s side\n{d}\n") ++
      gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
      say s!"decl-stale: {ReplyRd.label R2 j} changed {", ".intercalate ds}, which this change uses\n") ++
      dropped.map fun (p, n) =>
        say s!"p4: kept main's proof of {n} ({pathStr p}); this change's proof of the same statement was dropped\n") ++
    (if dstale && !retry then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id), ("flag", .str "decl-stale"),
      ("decl_stale", dwJ)]] else []) ++
    (if gv.how.ran then [event inp.now "gate" ([("workspace", .str ws),
      ("change", .num c.id)] ++ gv.fields)] else []) ++
    (if gv.flagged then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id),
      ("flag", .str "gate"), ("gate", .obj gvF)]] else []) ++
    [safeWrite (baseFile dir) (Base.change cid).render.toUTF8.toList, safeWrite (readsFile dir) []] ++ landedModes dir inp ++
    -- the next landing's captured reads start at this one's barrier
    (if inp.mark.isEmpty then [] else [safeWrite (startFile dir) (inp.mark ++ "\n").toUTF8.toList]) ++
    (if retry then [event inp.now "land_retry" [("workspace", .str ws), ("change", .num c.id)]]
     else ReplyRd.landEvents inp.now ws src R2 c r ++ xev ++
       (if lost.isEmpty then [] else [event inp.now "dropped" [("workspace", .str ws), ("change", .num c.id),
         ("dropped", lostJ)]])) ++ [.exit code]



theorem replyIndexed_eq (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    replyIndexed cache R2 inp json ws dir cid extra dropped retry rep =
      NativeThin.replyIndexed cache R2 inp json ws dir cid extra dropped retry rep := by
  unfold replyIndexed NativeThin.replyIndexed
  simp only [reads_eq]
  rfl

def replyDirect (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String)
    (cid : ChangeId) (extra : PreviewRd.ReadExtra) (dropped : List (List String × String))
    (retry : Bool) (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  replyIndexed cache R inp json ws dir cid (PreviewRd.extraOf extra) dropped retry (.ok (default,c,r))

theorem replyDirect_eq (cache R inp json ws dir cid extra dropped retry c r) :
    replyDirect cache R inp json ws dir cid extra dropped retry c r =
      NativeThin.replyDirect cache R inp json ws dir cid extra dropped retry c r := by
  simp only [replyDirect,NativeThin.replyDirect,replyIndexed_eq]

def landCertified (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (_h : ∀ R, NativeThin.ExtraThin (extra R)) : List Action × Bool :=
  let post := match NativeThin.report cache A o.id with
    | .error e => failA json e
    | .ok (c,r) => replyDirect cache A inp json ws dir o.id (extra A) dropped false c r
  LandAppend.attach o on json post

theorem landCertified_eq (cache A o inp json ws dir on dropped extra h) :
    landCertified cache A o inp json ws dir on dropped extra h =
      NativeThin.landCertified cache A o inp json ws dir on dropped extra h := by
  simp only [landCertified,NativeThin.landCertified,replyDirect_eq]
  rfl

#print axioms touches_eq
#print axioms reads_eq
#print axioms replyIndexed_eq
#print axioms landCertified_eq
end Mochi.Foot.LocalResolveReply
