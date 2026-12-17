import Mochi.Remote.DaemonT
import Mochi.Remote.PlanTabI
import Mochi.Hot.RefreshR
import Mochi.Hot.ResolveS

/-!
# C27-S4: the daemon's planners on the lazy-objects snapshot

Each planner the daemon runs, over `SnapT`: the same text with the objects'
bytes read as `S.bytes` (only inside the thunks a plan forces on its fallback
paths, and by `pull`). Each is proved to plan as its array version plans on
the snapshot it stands for (`SnapT.ofT`): `mkOfGT_eq`, `readBT_eq`,
`wsNewOnBT_eq`, so the daemon's machine over `SnapT` (`drunT_drunR`) runs
`mkOfG`, hence `mkOf`.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnBHT (prov : Bool) (cmd : ACmd) (inp : Input) (S : SnapT) : List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGHK (prov && hotGate st) cmd inp ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planOnBHT (prov : Bool) (now : Nat) : Req → SnapT → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnBHT prov cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | .pull n h log, S => ⟨none, [], pullReply n h log S.bytes.toList S.l.toList⟩
  | .forge q, S => ⟨none, [], .acts (forgeOn q ⟨[], [], S.st⟩)⟩
  | .search a, S => ⟨none, [], .acts (searchOn a ⟨[], [], S.st⟩)⟩

theorem planOnBHT_eq (prov : Bool) (now : Nat) (req : Req) (S : SnapT) :
    planOnBHT prov now req S = planOnBH prov now req S.ofT := by
  cases req <;> rfl

def agentOnBRRT (prov : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (S : SnapT) :
    List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGRR (prov && hotGate st) rows cmd inp ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planOnBRRT (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) : Req → SnapT → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnBRRT prov rows cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOnBHT prov now r S

theorem planOnBRRT_eq (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) (req : Req) (S : SnapT) :
    planOnBRRT prov rows now req S = planOnBRR prov rows now req S.ofT := by
  cases req with
  | agent cmd inp => rfl
  | _ => simp only [planOnBRRT, planOnBRR]; exact planOnBHT_eq prov now _ S

def fixPlanKPT (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (cmd : ACmd)
    (inp : Input) (S : SnapT) (p0 : Unit → Plan) : Plan :=
  match S.st with
  | .error _ => p0 ()
  | .ok st =>
    match retryFixKP (prov && hotGate st) rows kept cmd inp ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none =>
      let p := p0 ()
      match p.reply with
      | .acts a => { p with reply := .acts (refreshSides cmd inp st a) }
      | _ => p

def planOnXKPT (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (base : Nat → Req → SnapT → Plan) (now : Nat) : Req → SnapT → Plan
  | .agent cmd inp, S => fixPlanKPT prov rows kept cmd { inp with now := now } S (fun _ => base now (.agent cmd inp) S)
  | r, S => base now r S

theorem planOnXKPT_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    {baseT : Nat → Req → SnapT → Plan} {base : Nat → Req → SnapB → Plan}
    (hb : ∀ n r S, baseT n r S = base n r S.ofT) (now : Nat) (req : Req) (S : SnapT) :
    planOnXKPT prov rows kept baseT now req S = planOnXKP prov rows kept base now req S.ofT := by
  cases req with
  | agent cmd inp =>
    simp only [planOnXKPT, planOnXKP, hb]
    rfl
  | _ => exact hb _ _ S

def fixPlanLandBT (prov : Bool) (kept : Option PreK) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapT) (p0 : Unit → Plan) : Plan :=
  match S.st with
  | .error _ => p0 ()
  | .ok st =>
    match retryLandKPB (prov && hotGate st) kept ws ag it rd j inp files ⟨fun _ => S.bytes.toList⟩
        ⟨fun _ => S.l.toList⟩ st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none => p0 ()

def agentLandGT (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapT) : List Action :=
  match S.st with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then runLandHKG tab inp files ws ag it rd j ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st
    else runAOnFK (.land ws ag it rd j) { inp with files := files.toW } ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planLandGT (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapT) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandGT tab prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

def planLandXKGT (tab : Option TabI) (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandBT prov kept ws ag it rd j inp i.files S fun _ => planLandGT tab prov ws ag it rd j inp i.files S

theorem planLandXKGT_eq (tab : Option TabI) (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    planLandXKGT tab prov kept now ws ag it rd j i S = planLandXKG tab prov kept now ws ag it rd j i S.ofT := rfl

/-- **The daemon's planner over `SnapT`**. -/
def mkOfGT (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) : ReqB → SnapT → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKGT tab prov kept now ws ag it rd j i S
  | r, S => match rows with
    | some rs => planOnXKPT prov (some rs) kept (planOnBRRT prov rs) now r.toReq S
    | none => planOnXKPT prov none kept (planOnBHT prov) now r.toReq S

theorem mkOfGT_rest (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (now : Nat) (r : ReqB) (S : SnapT) :
    (match rows with
      | some rs => planOnXKPT prov (some rs) kept (planOnBRRT prov rs) now r.toReq S
      | none => planOnXKPT prov none kept (planOnBHT prov) now r.toReq S) =
    (match rows with
      | some rs => planOnXKP prov (some rs) kept (planOnBRR prov rs) now r.toReq S.ofT
      | none => planOnXKP prov none kept (planOnBH prov) now r.toReq S.ofT) := by
  cases rows with
  | some rs => exact planOnXKPT_eq prov (some rs) kept (planOnBRRT_eq prov rs) now _ S
  | none => exact planOnXKPT_eq prov none kept (planOnBHT_eq prov) now _ S

theorem mkOfGT_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (tab : Option TabI) (now : Nat) (r : ReqB) (S : SnapT) :
    mkOfGT prov rows kept tab now r S = mkOfG prov rows kept tab now r S.ofT := by
  rcases r with ⟨cmd, i⟩ | r'
  all_goals first
    | (cases cmd <;> first
        | exact planLandXKGT_eq tab prov kept now _ _ _ _ _ _ S
        | (simp only [mkOfGT, mkOfG, mkOfB]; exact mkOfGT_rest prov rows kept now _ S))
    | (simp only [mkOfGT, mkOfG, mkOfB]; exact mkOfGT_rest prov rows kept now _ S)

def readBT (now : Nat) (req : Req) (S : SnapT) : Plan :=
  match req with
  | .pull n h log => ⟨none, [], pullReply n h log S.bytes.toList S.l.toList⟩
  | .agent .. => planOnBHT false now req S
  | _ => planOn now req ⟨[], [], S.st⟩

theorem readBT_eq (now : Nat) (req : Req) (S : SnapT) : readBT now req S = readB now req S.ofT := by
  cases req with
  | agent cmd inp => simp only [readBT, readB]; exact planOnBHT_eq false now _ S
  | _ => rfl

def wsNewOnBT (now : Nat) (rt : Http.Route) (req : Req) (S : SnapT) : Option (List Action × ByteArray) :=
  match rt, req, S.st with
  | .proto b _, .agent (.wsNew n none json) inp, .ok st =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match st.frontier with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
          WsNewB.wsNewBytes b now json n st f)
      | _ => none
    else none
  | .proto b _, .agent (.wsView n json) inp, .ok st =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match st.frontier with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
          WsNewB.wsNewBytesMark b now json n st f (viewMarker [f]))
      | _ => none
    else none
  | _, _, _ => none

theorem wsNewOnBT_eq (now : Nat) (rt : Http.Route) (req : Req) (S : SnapT) :
    wsNewOnBT now rt req S = wsNewOnB now rt req S.ofT := rfl

/-- `SnapB.hollow` of the snapshot `S` stands for. -/
def SnapT.hollow (S : SnapT) : Snap := ⟨[], [], S.st⟩

theorem SnapT.hollow_eq (S : SnapT) : S.hollow = S.ofT.hollow := rfl

/-- `PreK.ofSnapL` (it reads the log and the state only). -/
def PreK.ofSnapLT (S0 : SnapT) (b : Crash.Batch) : Option PreK :=
  match S0.st with
  | .ok st0 => some ⟨st0, thunkL S0.l, b.objs, b.recs⟩
  | .error _ => none

theorem PreK.ofSnapLT_eq (S0 : SnapT) (b : Crash.Batch) : PreK.ofSnapLT S0 b = PreK.ofSnapL S0.ofT b := rfl

end Mochi.Remote
