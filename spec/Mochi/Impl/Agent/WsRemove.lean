import Mochi.Impl.Agent.ReplyEffect
import Mochi.Impl.Agent.Workspaces

/-! Workspace removal admission. The existing destructive `runAOn` remains the
reference for an admitted removal. The client first runs the read-only status
command against the workspace's base; a failed/unreadable status fails closed.
The shell decodes that reply and invokes `refusal` before dispatching removal.
No server mutation or workspace removal is dispatched on the refusal branch. -/
namespace Mochi.Impl.Agent.WsRemove
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Json

def admitted (discard : Bool) (status : Option J) : Bool :=
  discard || match status with
  | some j => match Workspaces.field j "ok", Workspaces.field j "clean" with
    | some (.bool true), some (.bool true) => true
    | _, _ => false
  | none => false

def paths (status : Option J) (key : String) : List String :=
  match status.bind (fun j => Workspaces.field j key) with
  | some (.arr xs) => xs.filterMap fun j => match j with | .str s => some s | _ => none
  | _ => []

def message (ws : String) (status : Option J) : String :=
  s!"refusing to remove workspace {ws}: unlanded edits or an unverified base; land the edits, or use --discard-unlanded.\n" ++
  String.join ([ ("changed", "M"), ("added", "A"), ("removed", "D"),
    ("base_conflicted", "conflicted on main") ].flatMap fun (key, label) =>
      (paths status key).map fun p => s!"  {label} {p}\n")

def refusal (discard json : Bool) (ws : String) (status : Option J) : Option (List Action) :=
  if admitted discard status then none
  else some (failA json (message ws status))

/-- The complete command, including its continuation. The runtime checks the
same `refusal` before invoking either local planner or sending a remote rm. -/
def command (discard json : Bool) (ws : String) (status : Option J)
    (remove : Unit → List Action) : List Action :=
  match refusal discard json ws status with
  | some acts => acts
  | none => remove ()

/-- The status JSON value, before the trusted shell's UTF-8/JSON I/O. -/
def value (ws : String) (n : ChangeId)
    (d : List (List String) × List (List String) × List (List String))
    (conf : List (List String)) : J :=
  let (chg, add, rem) := d
  let ps (l : List (List String)) : J := .arr (l.map fun p => .str (pathStr p))
  .obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("base", .num n),
    ("clean", .bool (chg.isEmpty && add.isEmpty && rem.isEmpty && conf.isEmpty)),
    ("changed", ps chg), ("added", ps add), ("removed", ps rem),
    ("base_conflicted", ps conf), ("exit", .num exitOk)]

theorem status_value (ws : String) (inp : Input) (st : FState) (n : ChangeId)
    (W : Workspace) (hb : Base.parse inp.base = some (.change n))
    (hm : st.mainSet.contains n = true) (hw : viewFiles (st.changeView n) = some W) :
    runAOn (.status ws true) inp [] [] st =
      [outJ (value ws n (wsDiff (mkWorkspace
        (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []), .exit exitOk] := by
  simp only [runAOn, ACmd.json, statusActs, hb, hm, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hw]
  rfl

/-- The admission really uses the old status comparison, including deleted
files. No content hashes or path-order assumptions are involved. -/
theorem admitted_value (ws : String) (n : ChangeId)
    (chg add rem conf : List (List String)) :
    admitted false (some (value ws n (chg, add, rem) conf)) =
      (chg.isEmpty && add.isEmpty && rem.isEmpty && conf.isEmpty) := by
  simp only [admitted, value, Workspaces.field, List.lookup, beq_self_eq_true,
    Bool.false_or]
  split <;> simp_all

theorem command_refused_no_effect (json : Bool) (ws : String) (status : Option J)
    (remove : Unit → List Action) (h : admitted false status = false) :
    NoEffect (command false json ws status remove) := by
  simp only [command, refusal, h, Bool.false_eq_true, ↓reduceIte]
  exact noEffect_of_replyOnly (failA_replyOnly json (message ws status))

/-- Command-level guarantee: with any changed, added or removed path, default
rm neither removes workspace paths nor writes/appends anything. This includes
the original removal's event log, rather than merely checking a helper. The
status agreement premise is the shell boundary: `status_value` supplies the
exact JSON printed by the existing status command on this input and base. -/
theorem rm_unlanded_no_effect (json : Bool) (ws : String) (inp : Input)
    (o l : Bytes) (st : FState) (n : ChangeId) (W : Workspace) (status : Option J)
    (hs : status = some (value ws n
      (wsDiff (mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []))
    (hd : let d := wsDiff (mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")) W
      d.1 ≠ [] ∨ d.2.1 ≠ [] ∨ d.2.2 ≠ []) :
    NoEffect (command false json ws status (fun _ => runAOn (.wsRm ws json) inp o l st)) := by
  apply command_refused_no_effect
  subst status
  rw [admitted_value]
  rcases hd with h | h | h <;> simp_all

theorem discard_eq (json : Bool) (ws : String) (status : Option J)
    (remove : Unit → List Action) :
    command true json ws status remove = remove () := by
  simp [command, refusal, admitted]

theorem clean_eq (json : Bool) (ws : String) (n : ChangeId)
    (remove : Unit → List Action) :
    command false json ws (some (value ws n ([], [], []) [])) remove = remove () := by
  simp [command, refusal, admitted_value]

theorem unknown_no_effect (json : Bool) (ws : String) (remove : Unit → List Action) :
    NoEffect (command false json ws none remove) :=
  command_refused_no_effect json ws none remove rfl

/-- The successful, clean-base status value. A conflicted/unreadable base
fails closed here; the shell may also supply status's conflicted-base report,
which has `clean = false` and is refused by the same admission function. -/
def statusOn (ws : String) (inp : Input) (st : FState) : Option J := do
  let .change n ← Base.parse inp.base | none
  if !st.mainSet.contains n then none else do
    let W ← viewFiles (st.changeView n)
    pure (value ws n (wsDiff (mkWorkspace
      (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) [])

/-- Whole command semantics, with the original command as continuation. -/
def runOn (discard : Bool) (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  match cmd with
  | .wsRm ws json => command discard json ws (statusOn ws inp st)
      (fun _ => runAOn cmd inp o l st)
  | _ => runAOn cmd inp o l st

/-- No status-agreement hypothesis: on the actual base checkout, any unlanded
path makes the whole default removal command effect-free. `status_value`
connects this model to the old status command used by the I/O shell. -/
theorem runOn_unlanded_no_effect (json : Bool) (ws : String) (inp : Input)
    (o l : Bytes) (st : FState) (n : ChangeId) (W : Workspace)
    (hb : Base.parse inp.base = some (.change n))
    (hm : st.mainSet.contains n = true) (hw : viewFiles (st.changeView n) = some W)
    (hd : let d := wsDiff (mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")) W
      d.1 ≠ [] ∨ d.2.1 ≠ [] ∨ d.2.2 ≠ []) :
    NoEffect (runOn false (.wsRm ws json) inp o l st) := by
  apply rm_unlanded_no_effect json ws inp o l st n W _ _ hd
  unfold statusOn
  rw [hb]
  dsimp
  rw [hm]
  dsimp
  rw [hw]
  rfl

theorem runOn_discard_eq (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) :
    runOn true cmd inp o l st = runAOn cmd inp o l st := by
  cases cmd <;> simp [runOn, discard_eq]

#print axioms status_value
#print axioms admitted_value
#print axioms rm_unlanded_no_effect
#print axioms discard_eq
#print axioms clean_eq
#print axioms unknown_no_effect
#print axioms runOn_unlanded_no_effect
#print axioms runOn_discard_eq
end Mochi.Impl.Agent.WsRemove
