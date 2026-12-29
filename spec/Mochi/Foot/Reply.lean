import Mochi.Foot.ReplyWriters
import Mochi.Foot.ReplyPaths

/-! C27-S4-P5: the reply from reads, with the callback's state locality explicit. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge Mochi.Forge.Json

/-- State-locality of the opaque callback at the actual reply arguments.
The old store-list-only premise cannot imply this (ReplyObstruction). -/
def ExtraLocal
    (extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat)
    (F st : FState) (c : Change R) (r : Report) : Prop :=
  ∀ S, extra F S c r = extra st (Forge.Thin.storeOfT st) c r

/-- Additive correction of ReplySound2: the callback must agree across the
actual footprint and full state, as well as across its store-list argument. -/
def ReplySoundLocal (needR : Rd → ChangeId → Need)
    (reply : Rd → Input → Bool → String → String → ChangeId →
      (FState → List (Change R) → Change R → Report →
        List Action × List (String × Forge.Json.J) × Nat) →
      List (List String × String) → Bool →
      Except String (FState × Change R × Report) → List Action) : Prop :=
  ∀ (R2 : Rd) (st2 F2 : FState) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    extra dropped retry (c : Change R) (r : Report),
    st2.Inv → R2.Agrees st2 → FootOK2 F2 st2 (needR R2 c.id) → ExtraLocal extra F2 st2 c r →
      reply R2 inp json ws dir cid extra dropped retry (.ok (F2, c, r)) =
        Agent.landReplyOfO inp json ws dir cid extra dropped retry (.ok (st2, c, r))

def needReply (R : Rd) (cid : ChangeId) : Need :=
  ⟨treePath :: ((R.obj cid).map (fun o => o.reads ++ o.edits.map (·.key))).getD [], [cid]⟩

/-- One landing reply with three reader expressions. Expand at each definition so
its checked term and its specialized reads stay unchanged. The expressions
use the bound change and the predicate for membership in its past. -/
scoped macro "landingReply " R2:ident inp:ident json:ident ws:ident dir:ident cid:ident
    extra:ident dropped:ident retry:ident rep:ident " with " c:ident P:ident " => "
    past:term "," reads:term "," own:term : term =>
  `(match ($rep:ident) with
  | .error e => failA $json e
  | .ok (st, $c:ident, r) =>
    let q := $past
    let $P:ident := ReplyRd.inPastScan $R2 ($c).id q
    let src := ReplyRd.src $R2 []
    let (xev, xj, xcode) := $extra st [] $c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := $reads
    let M' := ($R2).main.toList.filter (· != ($c).id)
    let mainSet := Std.HashSet.ofList ($R2).main.toList
    let dwit := ReplyRd.witnesses $R2 (fun i => mainSet.contains i && i != ($c).id) $c $P rs
    let dstale := !dwit.isEmpty
    -- C17: the elaborated-facts gate (P1-P3), from the facts `leanfacts` wrote.
    -- The workspace's base is `WS/.mochi/base`, which is what `leanfacts write WS`
    -- labels its facts with; a workspace on the head is labelled with `main`'s tip.
    let wsBase : Option ChangeId := match Base.parse ($inp).base with
      | some (.change n) => some n
      | _ => M'.getLast?
    -- and the statement fingerprints' flags added to P1 (`withFp`, never weaker)
    -- (`leanfacts statements` writes them after the workspace's facts: `parseWsFacts`)
    let (wsf, fpf) := Facts.parseWsFacts ($inp).wsFacts
    let gv0 := Facts.gateVerdict (Facts.parsePolicy ($inp).pinned) (Facts.parseFactsFile ($inp).facts)
      wsf (M'.getLast?) wsBase r.flags
    let gv := Facts.withFp gv0 fpf wsBase
    let gvF := gv.fields ++ [("fingerprint", .bool (Facts.fpApplies gv0 fpf wsBase).isSome)]
    let lost := ($own).filter fun (f, cs) => removesB $c f || cs.contains ($c).id
    let treeBad := decide (treePath ∈ ($c).writes) && !(treeConflicts src.tree).isEmpty
    let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
      (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
    let lostText : List String := lost.map fun (f, cs) =>
      if cs.contains ($c).id then
        s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
      else
        s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
          ", ".intercalate (cs.map (ReplyRd.label $R2)) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {$ws}"
    let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
      ("changes", .arr (cs.map .num))])
    let treeText : List String := if treeBad then
      [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
        " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
    let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (ReplyRd.agent $R2 j)),
      ("decls", .arr (ds.map .str))])
    -- C14 P4: resolve proof-irrelevant conflicts on `main`
    let p4J : Json.J := .arr (($dropped).map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
    (if ($dropped).isEmpty || $retry then [] else [event ($inp).now "p4" [("workspace", .str $ws), ("change", .num ($c).id),
      ("dropped", p4J)]]) ++
    let (chg, sds) := ReplyRd.reportHunksW $R2 src $c r
    let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
    let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
      ("workspace", .str (ReplyRd.agent $R2 i)), ("diff", .str d)])
    (if $json then [outJ (.obj ([("ok", .bool true), ("workspace", .str $ws)] ++ ReplyRd.reportJ src $R2 $c r ++
      [("changed", chgJ), ("sides", sdsJ)] ++
      [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
        ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
      replyTail code))]
     else ReplyRd.reportLines src $R2 r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
      chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
      sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {ReplyRd.label $R2 i}'s side\n{d}\n") ++
      gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
      say s!"decl-stale: {ReplyRd.label $R2 j} changed {", ".intercalate ds}, which this change uses\n") ++
      ($dropped).map fun (p, n) =>
        say s!"p4: kept main's proof of {n} ({pathStr p}); this change's proof of the same statement was dropped\n") ++
    (if dstale && !$retry then [event ($inp).now "flag" [("workspace", .str $ws), ("change", .num ($c).id), ("flag", .str "decl-stale"),
      ("decl_stale", dwJ)]] else []) ++
    (if gv.how.ran then [event ($inp).now "gate" ([("workspace", .str $ws),
      ("change", .num ($c).id)] ++ gv.fields)] else []) ++
    (if gv.flagged then [event ($inp).now "flag" [("workspace", .str $ws), ("change", .num ($c).id),
      ("flag", .str "gate"), ("gate", .obj gvF)]] else []) ++
    [safeWrite (baseFile $dir) (Base.change $cid).render.toUTF8.toList, safeWrite (readsFile $dir) []] ++ landedModes $dir $inp ++
    -- the next landing's captured reads start at this one's barrier
    (if ($inp).mark.isEmpty then [] else [safeWrite (startFile $dir) (($inp).mark ++ "\n").toUTF8.toList]) ++
    (if $retry then [event ($inp).now "land_retry" [("workspace", .str $ws), ("change", .num ($c).id)]]
     else ReplyRd.landEvents ($inp).now $ws src $R2 $c r ++ xev ++
       (if lost.isEmpty then [] else [event ($inp).now "dropped" [("workspace", .str $ws), ("change", .num ($c).id),
         ("dropped", lostJ)]])) ++ [.exit code])

@[nospecialize] def replyF (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  landingReply R2 inp json ws dir cid extra dropped retry rep with c P =>
    ReplyRd.pastQ R2 c.id,
    ReplyRd.declReadsV (ReplyRd.view R2 (some c.id)) c (spanWith (ReplyRd.spanTabW R2 (ReplyRd.view R2 (some c.id)) c P)),
    ReplyRd.droppedOn R2 (ownInode c)

/-- The corrected reply contract, with no full state retained by the planner.
All non-callback observations follow from the reads' existing agreement. -/
theorem reply_sound : ReplySoundLocal needReply replyF := by
  intro R2 st F inp json ws dir cid extra dropped retry c r I hR _ hx
  have hs : showKey (srcWith st []) = showKey (srcWith st (Forge.Thin.storeOfT st)) := rfl
  have hp : pathOrInode (srcWith st []) = pathOrInode (srcWith st (Forge.Thin.storeOfT st)) := rfl
  have hin : (fun i => (Std.HashSet.ofList st.main.toList).contains i && i != c.id) =
      Agent.inMainBut st c.id := by
    funext i
    unfold Agent.inMainBut
    congr 1
    apply Bool.eq_iff_iff.2
    simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
    exact (I.mainSet i).symm
  rw [landReplyOfO_eq_V]
  unfold replyF landReplyOfOV
  simp only [ReplyRd.reportHunksW_src_eq hR I, ReplyRd.inPastScan_eq,
    ReplyRd.spanTabW_eq hR, ReplyRd.witnesses_eq, ReplyRd.droppedOn_eq,
    ReplyRd.reportLines_eq, ReplyRd.reportJ_eq, ReplyRd.landEvents_eq,
    ReplyRd.agent_eq_fun, ReplyRd.label_eq_fun, reportLines, reportJ, staleJ, landEvents,
    hs, hp,
    ReplyRd.reportHunks_src_eq hR I, ReplyRd.inPast_full_eq,
    ReplyRd.pastQ_eq hR, ReplyRd.view_eq hR I, ReplyRd.spanTab_ofView,
    ReplyRd.declReadsV_ofView, hin,
    ReplyRd.src_eq hR, ReplyRd.store_eq hR, hR.main, mainOf, hx _]
  rfl

#print axioms reply_sound
end Mochi.Foot
