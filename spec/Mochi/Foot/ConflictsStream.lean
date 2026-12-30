import Mochi.Foot.ConflictsRead
import Mochi.Foot.RefreshResult
import Mochi.Foot.LandDropsShared

/-! Conflict replies retain metadata, not the store's operation bodies. -/
namespace Mochi.Foot.ConflictsStream
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
  Mochi.Forge Mochi.Forge.Json

theorem scan_map {α : Type} (R : Rd) (f : Change Mochi.Impl.R → α) :
    (ReplyRd.scan R fun c => some (f c)) = (ReplyRd.store R).map f := by
  rw [ReplyRd.scan_eq]
  generalize ReplyRd.store R = xs
  induction xs <;> simp_all

def labels (R : Rd) : List (ChangeId × Meta) :=
  ReplyRd.scan R fun c => some (c.id,c.info)

theorem labels_eq (R : Rd) :
    labels R = (ReplyRd.store R).map (fun c => (c.id,c.info)) := by
  exact scan_map R _

def agent (L : List (ChangeId × Meta)) (i : ChangeId) : String :=
  ((L.find? (·.1 == i)).map (·.2.agent)).getD ""

def label (L : List (ChangeId × Meta)) (i : ChangeId) : String :=
  match L.find? (·.1 == i) with
  | some (_,m) => s!"change {i} (by {m.agent}{if m.intent.isEmpty then "" else ": " ++ m.intent})"
  | none => s!"change {i}"

theorem agent_map (S : List (Change Mochi.Impl.R)) (i : ChangeId) :
    agent (S.map fun c => (c.id,c.info)) i = agentOf S i := by
  simp only [agent,agentOf,List.find?_map,Option.map_map,Function.comp_def]

theorem label_map (S : List (Change Mochi.Impl.R)) (i : ChangeId) :
    label (S.map fun c => (c.id,c.info)) i = changeLabel S i := by
  simp only [label,List.find?_map,Function.comp_def,changeLabel]
  cases S.find? (·.id == i) <;> rfl

def writes (R : Rd) : List (ChangeId × WS) :=
  ReplyRd.scan R fun c => some (c.id,wsOf c)

theorem writes_eq (R : Rd) :
    writes R = (ReplyRd.store R).map (fun c => (c.id,wsOf c)) := by
  exact scan_map R _

def stale (SW : List (ChangeId × WS)) (M : Std.HashSet ChangeId)
    (c : Change Mochi.Impl.R) (q : ChangeId → Bool) : List (ChangeId × List Path) :=
  let rs := Std.HashSet.ofList c.reads
  (SW.filter fun x => M.contains x.1).filterMap fun (i,w) =>
    if i ≠ c.id ∧ q i = false ∧ w.keys.any rs.contains then
      some (i,c.reads.filter w.set.contains) else none

theorem stale_map (S : List (Change Mochi.Impl.R)) (M : Std.HashSet ChangeId)
    (c : Change Mochi.Impl.R) (q : ChangeId → Bool) :
    stale (S.map fun d => (d.id,wsOf d)) M c q =
      staleByW (S.map fun d => (d,wsOf d)) M c (Std.HashSet.ofList c.reads) q := by
  simp only [stale,staleByW,List.filter_map,List.filterMap_map,Function.comp_def]

def reads (R : Rd) (src : Repo.Src) (fo : Option (List (Nat × List String))) : List (ChangeId × RS) :=
  ReplyRd.scan R fun c => some (c.id,rsOf src fo c)

theorem reads_eq (R : Rd) (src : Repo.Src) (fo : Option (List (Nat × List String))) :
    reads R src fo = (ReplyRd.store R).map (fun c => (c.id,rsOf src fo c)) := by
  exact scan_map R _

def resolved (SR : List (ChangeId × RS)) (M : Std.HashSet ChangeId) (cid : ChangeId)
    (wit : List (ChangeId × List (Path × Bool × Option (List String))))
    (reach : ChangeId → ChangeId → Bool) : Option ChangeId :=
  (SR.find? fun (i,rs) => M.contains i && (wit.all fun (_,ps) => ps.all (rereadBY rs)) &&
    (let q := reach i; q cid && wit.all fun (j,_) => q j)).map (·.1)

theorem resolved_map (S : List (Change Mochi.Impl.R)) (src : Repo.Src)
    (fo : Option (List (Nat × List String))) (M : Std.HashSet ChangeId) (c : Change Mochi.Impl.R)
    (wit : List (ChangeId × List (Path × Bool × Option (List String)))) (reach : ChangeId → ChangeId → Bool) :
    resolved (S.map fun d => (d.id,rsOf src fo d)) M c.id wit reach =
      resolvedByY (S.map fun d => (d,rsOf src fo d)) M c wit reach := by
  simp only [resolved,resolvedByY,List.find?_map,Option.map_map,Function.comp_def]

def staleJsonWith (display : Path → String)
    (L : List (ChangeId × Meta)) (wit : List (ChangeId × List Path)) : J :=
  .arr (wit.map fun (i,ps) => .obj [("change",.num i),("workspace",.str (agent L i)),
    ("paths",.arr (ps.map fun p => .str (display p)))])

def staleJson (src : Repo.Src) (fo : Option (List (Nat × List String))) :=
  staleJsonWith (showKeyQ src fo)

theorem staleJson_map (S : List (Change Mochi.Impl.R)) (src : Repo.Src)
    (fo : Option (List (Nat × List String))) (wit : List (ChangeId × List Path)) :
    staleJson src fo (S.map fun c => (c.id,c.info)) wit = staleJQ src fo S wit := by
  simp only [staleJson,staleJsonWith,staleJQ,agent_map]

def landing (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : List (ChangeId × RS)) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← ReplyRd.findScan R (·.id == i)
  let W := Std.HashSet.ofList c.writes
  let wit := stale SW (Std.HashSet.ofList (M.takeWhile (· != i))) c
    (reachAt es (descendingEdges es) c.id (ancOf adj n c.id))
  let res := if Flag.stale ∈ fs then resolved SR (Std.HashSet.ofList M) c.id
    (witInfo src fo wit) (checkedReach es adj n (descendingEdges es)) else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f,_) => W.contains (fileKey f)) ||
    dr.any (fun (f,cs) => W.contains (fileKey f) && cs.contains c.id) ||
    (W.contains treePath && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := ResolveItems.openCached fs staleOpen cf dr tc c W
  pure ⟨s!"L{i}",isOpen,
    .obj [("id",.str s!"L{i}"),("kind",.str "landing"),("change",.num i),
      ("workspace",.str c.info.agent),("flags",.arr (fs.map fun f => .str (flagName f))),
      ("stale",staleJson src fo L wit),("open",.bool isOpen),
      ("resolved_by",match res with | some r => .num r | none => .null),
      ("open_by",.arr (ob.map .str))],
    [s!"L{i} flagged: {label L i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j,qs) => s!"  stale: {label L j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landing_eq (R : Rd) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landing R (labels R) (writes R) (reads R src fo) src fo cf dr tc es adj n M i fs =
      landingItemOnZ src fo cf dr (ReplyRd.store R)
        ((ReplyRd.store R).map fun c => (c,wsOf c))
        ((ReplyRd.store R).map fun c => (c,rsOf src fo c)) (Std.HashSet.ofList M)
        M es (descendingEdges es) (ancOf adj n) (checkedReach es adj n (descendingEdges es)) tc i fs := by
  unfold landing landingItemOnZ
  rw [ReplyRd.findScan_eq,labels_eq,writes_eq,reads_eq]
  cases hc : (ReplyRd.store R).find? (·.id == i) with
  | none => rfl
  | some c =>
    simp only [stale_map,resolved_map,staleJson_map,label_map,
      ResolveItems.openCached_eq,Std.HashSet.contains_ofList,List.contains_eq_mem,
      bind,Option.bind,pure]
    rfl

theorem source_eq (R : Rd) (S : List (Change Mochi.Impl.R)) :
    readSource R S = ReplyRd.src R S := by
  have hf : readFlat R = ReplyRd.flat R := by
    funext s
    exact flatten_ops_only _ _ s rfl
  simp only [readSource,ReplyRd.src,hf]

def inserted (R : Rd) (src : Repo.Src) (i : ChangeId) (f : Nat) : List String :=
  match ReplyRd.findScan R (·.id == i) with
  | none => []
  | some c => ((lopsAt c (fileKey f)).filter Repo.isIns).take 40 |>.filterMap fun o =>
      (src.text o.id).map fun b => String.fromUTF8! ⟨b.toArray⟩

theorem inserted_eq (R : Rd) (src : Repo.Src) (i : ChangeId) (f : Nat) :
    inserted R src i f = insertedLines {src with store := ReplyRd.store R} i f := by
  simp only [inserted,insertedLines,ReplyRd.findScan_eq]
  rfl

def droppedItem (R : Rd) (L : List (ChangeId × Meta)) (src : Repo.Src)
    (f : Nat) (cs : List ChangeId) : Item :=
  let p := pathOrInode src f
  ⟨s!"F{f}",true,.obj [("id",.str s!"F{f}"),("kind",.str "dropped"),("path",.str p),
      ("changes",.arr (cs.map .num)),("workspaces",.arr (cs.map fun i => .str (agent L i))),
      ("lines",.arr (cs.map fun i => .arr ((inserted R src i f).map .str))),("open",.bool true)],
    [s!"F{f} dropped edits: {p} was removed or re-created by a landing that had not seen " ++
      ", ".intercalate (cs.map (label L)) ++
      s!", so their lines are in no file on main. In a workspace on main, put them back into {p} (or decide against them and edit {p}), then mochi resolve F{f} --workspace WS"] ++
    cs.flatMap fun i => s!"  lines change {i} added:" :: (inserted R src i f).map ("  + " ++ ·)⟩

theorem droppedItem_eq (R : Rd) (src : Repo.Src) (f : Nat) (cs : List ChangeId) :
    droppedItem R (labels R) src f cs = Agent.droppedItem {src with store := ReplyRd.store R} f cs := by
  simp only [droppedItem,Agent.droppedItem,labels_eq,agent_map,inserted_eq]
  rw [show label ((ReplyRd.store R).map fun c => (c.id,c.info)) = changeLabel (ReplyRd.store R)
    from funext (label_map _)]
  rfl

def dropped (R : Rd) : List (Nat × List ChangeId) :=
  LandDrops.onTargets R (LandDrops.targets R (ReplyRd.written R fun _ => true))

theorem dropped_eq (R : Rd) : dropped R = readDropped (readSource R (readStore R)) := by
  have hw : dropped R = ReplyRd.droppedOn R (fun _ => true) := by
    rw [dropped,LandDrops.onTargets_eq,LandDrops.targets_eq,List.filterMap_filter]
    rfl
  rw [hw,ReplyRd.droppedOn_eq,readDropped_eq,source_eq]
  change Agent.droppedOn (ReplyRd.src R (ReplyRd.store R)) (fun _ => true) = _
  simp only [show readStore R = ReplyRd.store R from rfl,Agent.droppedOn,writtenInodesH_eq,droppedH]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

def items (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let src := ReplyRd.src R []
  let L := labels R
  let fo := Repo.files src
  let cf := RefreshRd.conflictFilesRead R ++ RefreshRd.conflictFilesLenientRead R
  let dr := dropped R
  let tc := treeConflicts src.tree
  let common := cf.map (fun (f,p) => fileItem f p) ++ tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f,cs) => droppedItem R L src f cs)
  match rows with
  | [] => .ok common
  | _ :: _ =>
    let es := ReplyRd.edges R
    let adj := adjOf es
    let n := L.length+1
    let SW := writes R
    let SR := reads R src fo
    .ok (common ++ rows.filterMap fun (i,fs) => landing R L SW SR src fo cf dr tc es adj n R.main.toList i fs)

theorem items_eq (R : Rd) (rows : List (ChangeId × List Flag)) :
    items R rows = readItems R rows := by
  unfold items readItems
  simp only [RefreshRd.conflictFilesRead_eq,RefreshRd.conflictFilesLenientRead_eq,dropped_eq]
  simp only [source_eq]
  change _ = _
  simp only [show readStore R = ReplyRd.store R from rfl]
  cases rows with
  | nil =>
    simp only [List.filterMap_nil,List.append_nil]
    simp only [droppedItem_eq]
    rfl
  | cons row rows =>
    simp only [landing_eq,droppedItem_eq]
    simp only [labels_eq,List.length_map,ReplyRd.edges_eq,landingItemOnZ_eq]
    simp only [landingItemOnW_eq]
    have hr (S : List (Change Mochi.Impl.R)) :
        checkedReach (depPairs S) (adjOf (depPairs S)) (S.length+1) (descendingEdges (depPairs S)) =
          reachA (adjOf (depPairs S)) (S.length+1) (depPairs S) := by
      funext a b
      rw [checkedReach_eq,reachA_eq]
    simp only [hr]
    rfl

#print axioms landing_eq
#print axioms source_eq
#print axioms dropped_eq
#print axioms items_eq
end Mochi.Foot.ConflictsStream

namespace Mochi.Foot.ConflictsStream
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def plan (R : Rd) (rs : List (ChangeId × List Flag)) (json : Bool) : Mochi.Remote.Plan :=
  ConflictsRd.finish json (itemsActs json (items R rs))

theorem plan_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (rs : List (ChangeId × List Flag)) (json : Bool) :
    plan R rs json = ConflictsRd.plan R rs json := by
  unfold plan ConflictsRd.plan
  congr 1
  simp only [items_eq,readItems_eq h I,ConflictsRd.acts,ConflictsRd.items_eq h I]
  rfl

#print axioms plan_eq
end Mochi.Foot.ConflictsStream
