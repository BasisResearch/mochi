import Mochi.Remote.ReplanPrepared
import Mochi.Remote.LandCheckedShared
import Mochi.Remote.LandPayloadDeferred
import Mochi.Remote.PlanTU

/-!
# The daemon's prepared-reads land path, with the overlap-only gate

`ReplanPrepared.runLand` is the daemon's land path when the hot gate holds: the
prepared readers (`Readers`: the field status, `undecided` and P4 computed once
for the request) and the replan memo. `runLandU` keeps every bit of that where
the base carries no conflict -- `prep.undecided` empty, which is the condition
today's gate refuses on -- and otherwise plans the landing with the patch of
what it leaves alone, through `landCheckedOnHKGU`. So the fast path is
untouched and the rare one is correct.

`runLandU_eq`: the plain `runLandHKGU`'s actions, for a good `prep` and a sound
memo -- the same relation `runLand_eq` has to `runLandHKG`.
-/

namespace Mochi.Remote.ReplanPrepared

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge Mochi.Forge.Json ReplanAlign
open ReplanMemo (actsPlan)
open ReplanDelta

/-- `runLand` with the overlap-only gate. The patch is computed only when the
base actually carries a conflict -- `prep.undecided` non-empty, the condition
today's gate refuses on -- so an ordinary landing pays nothing and keeps the
memoised, prepared-reads `landChecked` bit for bit. -/
def runLandU (prep : Readers) (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) : Result (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then (failA json "a workspace cannot be inside .mochi", m) else
  match Base.parse inp.base with
  | none => (failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)", m)
  | some b =>
    match priorLandingWBU st (preSt st) (ag.getD (wsId ws)) it b files with
    | some c => (retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk), m)
    | none =>
    if !(baseOn st b).2 then
      (failA json "main has moved since this workspace was checked out from the head; make a new workspace", m)
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files st (baseOn st b).1 rd
      let fs := prep.fieldStatus st (baseOn st b).1 files
      let pr := prep.p4 st files (baseOn st b).1
      let la := leftAloneIf st (mkWorkspaceB pr.1) (baseOn st b).1
        (prep.undecided st (baseOn st b).1 [])
      let us := undecidedOf la (prep.undecided st (baseOn st b).1 [])
      if !us.isEmpty then (failA json (undecidedMsg us), m) else
      if la.isEmpty then
        landChecked prep m tab inp files json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
          b (baseOn st b).1 st.nextChange (landExtra inp files json gr fs)
      else
        (landCheckedOnHKGU (sidePatch st la) tab inp files json (wsId ws) o l st pr dir
          (ag.getD (wsId ws)) it (rd ++ gr) b (baseOn st b).1 st.nextChange
          (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk))), m)

theorem runLandU_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI)
    (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (st : FState) :
    Sound (runLandU prep m tab inp files ws ag it rd json o l st).2 := by
  unfold runLandU
  repeat first
    | exact h
    | apply landChecked_sound prep hp h
    | dsimp only
    | (split <;> try exact h)

theorem runLandU_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI)
    (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (st : FState)
    (hpl : PLAgreesB files) :
    (runLandU prep m tab inp files ws ag it rd json o l st).1 =
      runLandHKGU tab inp files ws ag it rd json o l st := by
  unfold runLandU runLandHKGU
  simp only [hp.fields, hp.undecided, hp.p4, undecidedOn, leftAloneIf_eq _ _ _ rfl]
  repeat first
    | rfl
    | (rw [landCheckedOnHKGU_empty (sidePatch_nil st) (hpl := hpl)]
       exact landCheckedExtra_eq prep hp h ..)
    | dsimp only
    | (split <;> try simp_all only [List.isEmpty_iff])

/-- `baseLand` through `runLandU` and `planLandGTU`. -/
def baseLandU (prep : Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .ok st =>
    if prov && hotGate st then
      fromActs (runLandU prep m tab {i.meta with now} i.files ws ag it rd j
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st)
    else (planLandGTU tab prov ws ag it rd j {i.meta with now} i.files S, m)
  | .error _ => (planLandGTU tab prov ws ag it rd j {i.meta with now} i.files S, m)

theorem baseLandU_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI)
    (prov : Bool) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) (hpl : PLAgreesB i.files) :
    (baseLandU prep m tab prov now ws ag it rd j i S).1 =
      planLandGTU tab prov ws ag it rd j {i.meta with now} i.files S := by
  unfold baseLandU
  cases hs : S.st <;> dsimp only <;> (try rfl)
  split
  · unfold fromActs actsPlan planLandGTU agentLandGTU
    simp only [hs, runLandU_eq prep hp h _ _ _ _ _ _ _ _ _ _ _ hpl]
    simp_all only [↓reduceIte]
  · rfl

theorem baseLandU_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI)
    (prov : Bool) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (baseLandU prep m tab prov now ws ag it rd j i S).2 := by
  unfold baseLandU
  repeat first | exact h | apply runLandU_sound prep hp h | dsimp only | (split <;> try simp_all only)

/-- `land` through `baseLandU`. -/
def landU (prep : Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .error _ => baseLandU prep m tab prov now ws ag it rd j i S
  | .ok st =>
    match retryLandKPB (prov && hotGate st) kept ws ag it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => (actsPlan acts, m)
    | none => baseLandU prep m tab prov now ws ag it rd j i S

theorem landU_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI)
    (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) (hpl : PLAgreesB i.files) :
    (landU prep m tab prov kept now ws ag it rd j i S).1 =
      planLandXKGTU tab prov kept now ws ag it rd j i S := by
  unfold landU planLandXKGTU fixPlanLandBT
  dsimp only
  try simp only [baseLandU_eq prep hp h (hpl := hpl)]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [baseLandU_eq prep hp h (hpl := hpl), actsPlan])

theorem landU_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI)
    (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (landU prep m tab prov kept now ws ag it rd j i S).2 := by
  unfold landU
  repeat first | exact h | apply baseLandU_sound prep hp h | dsimp only | (split <;> try simp_all only)

/-- **The prepared-reads planner with the overlap-only gate.** -/
def mkU (prep : Readers) (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Result Plan :=
  match req with
  | .agent (.land ws ag it rd j) i => landU prep m tab prov kept now ws ag it rd j i S
  | .agent (.resolve ids ws it rd j) i =>
    match rows with
    | some rs => resolve prep m prov rs kept now ids ws it rd j i S
    | none => ReplanMemo.mk m prov rows kept tab now req S
  | _ => ReplanMemo.mk m prov rows kept tab now req S

theorem mkU_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) (req : ReqB) (S : SnapT) (hpl : ∀ i : InputB, PLAgreesB i.files) :
    (mkU prep m prov rows kept tab now req S).1 = mkOfResolveCTU prov rows kept tab now req S := by
  cases req with
  | agent cmd i =>
    cases cmd <;> first
      | apply landU_eq prep hp h (hpl := hpl _)
      | apply ReplanMemo.mk_eq h
      | (cases rows <;> first | apply ReplanMemo.mk_eq h | apply resolve_eq prep hp h)
  | other r => exact ReplanMemo.mk_eq h prov rows kept tab now _ S

theorem mkU_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) (req : ReqB) (S : SnapT) : Sound (mkU prep m prov rows kept tab now req S).2 := by
  cases req with
  | agent cmd i =>
    cases cmd <;> first
      | apply ReplanMemo.mk_sound h
      | apply landU_sound prep hp h
      | (cases rows <;> first | apply ReplanMemo.mk_sound h | apply resolve_sound prep hp h)
  | other r => exact ReplanMemo.mk_sound h prov rows kept tab now _ S

end Mochi.Remote.ReplanPrepared
