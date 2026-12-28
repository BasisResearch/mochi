import Mochi.Hot.ReportEq
import Mochi.Hot.ReplyOwn
import Mochi.Impl.Agent.CliProof

/-!
# C27: the landing worker on the hot paths

`landWithOnH` is `landWithOn` with the report from the hot index
(`reportDataOnH`) and the reply without history (`landReplyOfO`). On a store
built by `mochi` commands it acts exactly as `landWithOn` (`landWithOnH_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json

def landWithOnH (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOn o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnH` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHFolded (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem reportDataOn_ok {st : FState} {cid : ChangeId} {x : FState × Change R × Report}
    (h : reportDataOn st cid = .ok x) :
    x.1 = st ∧ x.2.1 ∈ storeOf st ∧ (mainOf st).getLast? = some x.2.1.id := by
  unfold reportDataOn at h
  dsimp only at h
  by_cases hl : (mainOf st).getLast? = some cid
  · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte] at h
    split at h
    · cases h
    · next c hc =>
      split at h
      · cases h
      · next is r hr =>
        cases h
        have hid : c.id = cid := by simpa using List.find?_some hc
        exact ⟨rfl, List.mem_of_find?_eq_some hc, by rw [hid]; exact hl⟩
  · simp [hl] at h


/-- **The hot landing reply is the current one**, on a store built by `mochi`
commands (and no hash collisions). -/
theorem landWithOnH_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hx : ∀ st c r, extra st (Forge.Thin.storeOfT st) c r = extra st (storeOf st) c r)
    (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOnH inp json ws o l st dir ag it rd on cid extra pr =
      landWithOn inp json ws o l st dir ag it rd on cid extra pr := by
  unfold landWithOnH landWithOn
  dsimp only
  split
  · rfl
  · cases ha : afterOn st (landStoreOn o l st pr.1 dir ag it rd on cid) with
    | none => rfl
    | some y =>
    cases y with
    | error e => rfl
    | ok st2 =>
      dsimp only
      congr 1
      have hruns := landStore_runs o l pr.1 dir ag it rd on cid
      rw [← landStoreOn_eq h] at hruns
      obtain ⟨rd', htw'⟩ := twin_runsAs hF hR htw hruns
      have hl2 := afterOn_load h ha
      have hH : reportDataOnH st2 (HotIx.build st2) cid = reportDataOn st2 cid := by
        have e1 := reportDataH_eq htw' cid
        unfold reportDataH reportDataF at e1
        rw [hl2] at e1
        dsimp only at e1
        rw [e1]
        exact reportDataOnF_eq_On htw' hl2 cid
      rw [hH]
      cases hr : reportDataOn st2 cid with
      | error e => rfl
      | ok x =>
        obtain ⟨st', c, r⟩ := x
        obtain ⟨h1, h2, h3⟩ := reportDataOn_ok hr
        dsimp only at h1 h2 h3
        subst h1
        exact landReplyOfO_eq htw' hl2 h2 h3 r inp json ws dir cid extra hx pr.2 false

/-- `landCheckedOn` with the hot reply. -/
def landCheckedOnH (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := landWithOnH inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem landCheckedOnH_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hx : ∀ st c r, extra st (Forge.Thin.storeOfT st) c r = extra st (storeOf st) c r) :
    landCheckedOnH inp json ws o l st dir ag it rd b on cid extra =
      landCheckedOn inp json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnH landCheckedOn
  simp only [landWithOnH_eq hF hR htw h _ _ _ _ _ _ _ _ _ extra hx]; rfl

/-- The landing's extra reply on a plain `mochi land` does not look at the store. -/
theorem landExtra_thin (inp : Input) (json : Bool) (gr : List (List String)) fc un mg :
    ∀ st c r, (withBuildReads json gr (withFields inp json fc un mg fun _ _ _ _ => ([], [], exitOk)))
        st (Forge.Thin.storeOfT st) c r =
      (withBuildReads json gr (withFields inp json fc un mg fun _ _ _ _ => ([], [], exitOk))) st (storeOf st) c r :=
  fun _ _ _ => rfl

/-- `runAOnF` with `mochi land` on the hot paths. -/
def runAOnH (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  let json := cmd.json
    match cmd with
    | .land ws ag it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        match priorLanding st (ag.getD (wsId ws)) it b inp.files with
        | some c => retryActs inp json (wsId ws) dir o l b c fun _ _ _ _ => ([], [], exitOk)
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let us := undecided st (baseOn st b).1 []
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOnH inp json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
            b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
    | cmd => runAOnF cmd inp o l st

theorem runAOnH_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd0 : Disk}
    (htw : Twin ⟨o, l⟩ rd0) {st : FState} (h : FState.load o l = .ok st) (cmd : ACmd) (inp : Input) :
    runAOnH cmd inp o l st = runAOnF cmd inp o l st := by
  cases cmd with
  | land ws ag it rd j =>
    simp only [runAOnH, runAOnF, landCheckedOnH_eq hF hR htw h _ _ _ _ _ _ _ _ _ _ _ (landExtra_thin _ _ _ _ _ _)]; rfl
  | _ => rfl

end Mochi.Impl.Agent
