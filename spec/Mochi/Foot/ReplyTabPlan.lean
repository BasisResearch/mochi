import Mochi.Foot.LandBase
import Mochi.Foot.MappedWritePlan
import Mochi.Foot.DeclNativeSkip
import Mochi.Foot.ReplyTabView
import Mochi.Foot.SnapshotArrays

set_option maxHeartbeats 2000000

namespace Mochi.Foot.ReplyTabPlan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.NativeThin

-- Keep the choice of dropped-file reader out of the public statement.
@[nospecialize] def replyIndexedWith (tab : Option TabI) (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Mochi.Forge.Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report))
    (own : Change R → List (Nat × List ChangeId)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let q := ReplyRd.pastKeys cache R2 c.id
    let P := ReplyRd.inPastScan R2 c.id q
    let src := ReplyRd.src R2 []
    let (xev, xj, xcode) := extra st [] c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := declReadsIndexed (ReplyTabView.view tab R2 (some c.id)) c (spanWith (LandSpan.spanTab R2 (ReplyTabView.view tab R2 (some c.id)) c P))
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
    let lost := (own c).filter fun (f, cs) => removesB c f || cs.contains c.id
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

@[nospecialize] def replyIndexed (tab : Option TabI) (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Mochi.Forge.Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  replyIndexedWith tab cache R2 inp json ws dir cid extra dropped retry rep (LandDrops.own cache R2)

theorem replyIndexed_eq (tab : Option TabI) {R2 : Rd} {st : FState}
    (I : st.Inv) (hR : R2.Agrees st) (ht : TabIFor st tab)
    (cache inp json ws dir cid extra dropped retry rep) :
    replyIndexed tab cache R2 inp json ws dir cid extra dropped retry rep =
      NativeThin.replyIndexed cache R2 inp json ws dir cid extra dropped retry rep := by
  simp only [replyIndexed,replyIndexedWith,NativeThin.replyIndexed,ReplyTabView.view_eq tab I hR ht]
  rfl

def replyDirect (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : PreviewRd.ReadExtra)
    (dropped : List (List String × String)) (retry : Bool) (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  replyIndexed tab cache R inp json ws dir cid (PreviewRd.extraOf extra) dropped retry (.ok (default,c,r))

theorem replyDirect_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache inp json ws dir cid extra dropped retry c r) :
    replyDirect tab cache R inp json ws dir cid extra dropped retry c r =
      NativeThin.replyDirect cache R inp json ws dir cid extra dropped retry c r := by
  simp only [replyDirect,NativeThin.replyDirect,replyIndexed_eq tab I hR ht]

def landCertified (tab : Option TabI) (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (_h : ∀ R, NativeThin.ExtraThin (extra R)) : List Action × Bool :=
  let post := match NativeThin.report cache A o.id with
    | .error e => failA json e
    | .ok (c,r) => replyDirect tab cache A inp json ws dir o.id (extra A) dropped false c r
  LandAppend.attach o on json post

theorem landCertified_eq (tab : Option TabI) {A : Rd} {st : FState}
    (I : st.Inv) (hA : A.Agrees st) (ht : TabIFor st tab)
    (cache o inp json ws dir on dropped extra h) :
    landCertified tab cache A o inp json ws dir on dropped extra h =
      NativeThin.landCertified cache A o inp json ws dir on dropped extra h := by
  simp only [landCertified,NativeThin.landCertified,replyDirect_eq tab I hA ht]
  rfl

private theorem swapChecks {α : Type} (a b : Bool) (x : Option α) :
    (if a then none else if b then x else none) =
      (if b then (if a then none else x) else none) := by
  cases a <;> cases b <;> rfl

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R)) : Option (List Action) :=
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := SnapshotArrays.snapshot tab R P (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := WriteTreeMemo.reader (PreviewRd.result R o) o.id
  -- A mode change needs the two-object compatibility path. Decline
  -- before constructing a one-object retry index and reply we cannot use.
  if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
  let added := cache.add o
  let advanced := UFlatRetry.advance tab cache R o
  let stored := landCertified advanced added A o inp json ws dir on pr.2 extra h
  let acts := stored.1
  if stored.2 then
    if UFlatRetry.retry advanced added A ag it b files == some (some o.id) then some acts else none
  else none


theorem checked_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String))
    (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R)) :
    checked tab cache R P inp json ws dir files pr b on ag it rd extra h =
      UFlatRetry.checked tab cache R P inp json ws dir files pr b on ag it rd extra h := by
  unfold checked UFlatRetry.checked
  simp only [SnapshotArrays.snapshot_eq,WriteTreeMemo.reader_eq]
  split
  · rfl
  · split
    · rfl
    · next hm =>
      have hm' : ∀ i, on = some i → R.main.contains i = true := by
        intro i hi
        cases on with
        | none => cases hi
        | some j => cases hi; simpa using hm
      split
      · rfl
      · next hh =>
        let obj := PatchFlatLand.snapshot tab R P (mkWorkspaceB pr.1) on ag it rd
        have ho : obj = UntouchedRd.snapshot R P (mkWorkspaceB pr.1) on ag it rd :=
          PatchFlatLand.snapshot_plain_eq tab I hR ht P (mkWorkspaceB pr.1) on ag it rd
        have hh' : R.hasObj (objHash (cobjC.enc obj)) = false := Bool.eq_false_iff.2 hh
        have hh'' : R.hasObj (objHash (cobjC.enc (UntouchedRd.snapshot R P (mkWorkspaceB pr.1) on ag it rd))) = false := by
          rw [← ho]; exact hh'
        obtain ⟨u,he,hA,Iu,Cu,ob2,lb2,hlu⟩ :=
          UntouchedRd.result_ok hl I hR P (mkWorkspaceB pr.1) on ag it rd hm' hh''
        rw [← ho] at he hA
        have ht' := UFlatRetry.advance_ok tab I hR ht cache hc obj he Iu hA hlu
        rw [landCertified_eq (UFlatRetry.advance tab cache R obj) Iu hA ht']
        exact swapChecks _ _ _

def acts (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    if RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files == some none &&
        UntouchedRd.retry cache R (ag.getD (wsId ws)) it b files == some none then
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := WriteReadCache.graphA tab R inp files on rd
        let fs := WriteReadCache.fields tab R on files
        let pr := LandBase.p4 tab R files on
        let us := Foot.undecidedTab tab R on []
        let la := PatchFlatLand.leftAloneIf tab R (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us))) else
        ReplyTabPlan.checked tab cache R (UntouchedRd.patch R la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
          (NativeThin.callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)
    else none


theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache : KeyCache) (hc : cache.Valid R) (inp files ws ag it rd json) :
    acts tab cache R inp files ws ag it rd json = MappedWritePlan.acts tab cache R inp files ws ag it rd json := by
  simp only [acts,MappedWritePlan.acts,LandBase.p4_eq tab I hR ht,WriteReadCache.graphA_eq_graph,
    checked_eq tab hl I hR ht cache hc]
  rfl

def tryLand (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) := acts tab cache R {inp.meta with now} inp.files ws ag it rd json


theorem tryLand_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache : KeyCache) (hc : cache.Valid R) (now ws ag it rd json inp) :
    tryLand tab cache R now ws ag it rd json inp = MappedWritePlan.tryLand tab cache R now ws ag it rd json inp := by
  simp only [tryLand,MappedWritePlan.tryLand,acts_eq tab hl I hR ht cache hc]

@[noinline] def nativePlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match tryLand tab cache D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else RdMachine.compatibilityPlanU prov rows now req S
      | none => RdMachine.compatibilityPlanU prov rows now req S
    else RdMachine.compatibilityPlanU prov rows now req S
  | _,_ => RdMachine.compatibilityPlanU prov rows now req S


theorem nativePlan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    nativePlan tab cache prov rows now req S = MappedWritePlan.nativePlan tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => simp only [nativePlan,MappedWritePlan.nativePlan,hr]
  | ok D =>
    have hd := h.2.2.2.1
    cases hs : T.st with
    | error e => rw [hr,hs] at hd; exact hd.elim
    | ok st =>
      rw [hr,hs] at hd
      have hl := h.2.2.2.2 st hs
      cases req with
      | other r => simp only [nativePlan,MappedWritePlan.nativePlan,hr]
      | agent cmd inp =>
        cases cmd <;> simp only [nativePlan,MappedWritePlan.nativePlan,hr,
          tryLand_eq tab hl (I st hs) hd.reads (ht st hs) cache (hc D hr)] <;> rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) inp =>
    let U := RdMachine.keyLandSnapshot cache S
    let V : RdMachine.SnapF := {U with rd := U.rd.map fun D => requestStore (WriteTreeMemo.store inp D)}
    nativePlan tab cache prov rows now req V
  | _ => RdMachine.planBoundedReads tab cache prov rows now req S


theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = MappedWritePlan.plan tab cache prov rows now req S := by
  cases req with
  | other r => simp only [plan,MappedWritePlan.plan]
  | agent cmd inp =>
    cases cmd <;> simp only [plan,MappedWritePlan.plan]
    case land ws ag it rd j =>
      simp only [WriteTreeMemo.store_eq]
      rw [RdMachine.keyLandSnapshot_eq cache S T h I hc,
        RdMachine.memoSnapshotFor_eq S T h I]
      exact nativePlan_eq tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I hc ht

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact MappedWritePlan.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms acts_eq
#print axioms tryLand_eq
#print axioms nativePlan_eq
#print axioms plan_eq
#print axioms plan_sound

#print axioms replyIndexed_eq
#print axioms replyDirect_eq
#print axioms landCertified_eq
#print axioms checked_eq
end Mochi.Foot.ReplyTabPlan
