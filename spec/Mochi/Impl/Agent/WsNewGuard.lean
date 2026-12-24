import Mochi.Impl.Agent.ReplyEffect
import Mochi.Impl.Agent.Workspaces

/-! Workspace IDs are reserved by the store's live workspace registry. There is
no separate authenticated client identity in the existing protocol. Conservatively
reserve every live ID, including legacy entries, until workspace_rm; reusing one
requires the caller's explicit adoption intent. The original command and its
statements remain unchanged. -/
namespace Mochi.Impl.Agent.WsNewGuard
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Json

def active (rows : List Workspaces.Row) (ws : String) : Bool :=
  rows.any (·.name == ws)

/-- A malformed or unreadable registry is not an empty registry. -/
def registry (log : String) : Option (List Workspaces.Row) :=
  if (log.splitOn "\n").all (fun l => l.trimAscii.isEmpty || (parse l.toList).isSome)
  then some (Workspaces.rows log) else none

/-- `registry` parses every line of the log twice -- once to decide the log is
well formed, once to build the rows -- and each `parse l.toList` materialises the
line as a list of characters. On production's 13 MB, 6,021-line event log that
cost 746 ms (p50) on the dispatch of every `workspace new`, which is what
`dispatch_ms` measures and the only thing in that span that costs anything:
with an empty log the same dispatch is 0 ms, with a 13.0 MB one 782-805 ms.
One pass over the lines decides both. -/
def registryGo : List String → List Workspaces.Row → Option (List Workspaces.Row)
  | [], rs => some rs
  | l :: ls, rs =>
    match Forge.Json.parse l.toList with
    | some e => registryGo ls (Workspaces.step rs e)
    | none => if l.trimAscii.isEmpty then registryGo ls rs else none

def registryOnce (log : String) : Option (List Workspaces.Row) :=
  registryGo (log.splitOn "\n") []

theorem registryGo_eq (ls : List String) (rs : List Workspaces.Row) :
    registryGo ls rs =
      if ls.all (fun l => l.trimAscii.isEmpty || (Forge.Json.parse l.toList).isSome)
      then some ((ls.filterMap (fun l => Forge.Json.parse l.toList)).foldl Workspaces.step rs)
      else none := by
  induction ls generalizing rs with
  | nil => simp [registryGo]
  | cons l ls ih =>
    simp only [registryGo, List.all_cons, List.filterMap_cons]
    split
    · next e hp => simp [hp, ih]
    · next hp =>
      by_cases hb : l.trimAscii.isEmpty = true
      · simp [hp, hb, ih]
      · simp [hp, hb]

/-- The same registry, one parse a line. -/
@[csimp] theorem registry_eq_registryOnce : @registry = @registryOnce := by
  funext log
  unfold registryOnce
  rw [registryGo_eq]
  unfold registry Workspaces.rows
  rfl

def message (ws : String) : String :=
  s!"workspace {ws} is already reserved in this store by an existing holder; choose a different name, or use --adopt (or --from WS) to reuse it explicitly"

def refusal (adopt : Bool) (cmd : ACmd) (rows : Option (List Workspaces.Row)) :
    Option (List Action) :=
  match cmd with
  | .wsNew ws _ json =>
    if !validWsName ws then none else
    match rows with
    | none => some (failA json "cannot verify workspace ownership: the workspace event registry is unreadable or malformed")
    | some rs => if !adopt && active rs ws then some (failA json (message ws)) else none
  | _ => none

/-- The complete command, before any store, event or checkout continuation. -/
def command (adopt : Bool) (cmd : ACmd) (rows : Option (List Workspaces.Row))
    (next : Unit → List Action) : List Action :=
  match refusal adopt cmd rows with
  | some acts => acts
  | none => next ()

def runOn (adopt : Bool) (rows : Option (List Workspaces.Row))
    (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  command adopt cmd rows (fun _ => runAOn cmd inp o l st)

theorem live_refusal (ws : String) (at_ : Option Nat) (json : Bool)
    (rows : List Workspaces.Row) (hv : validWsName ws = true) (ha : active rows ws = true) :
    refusal false (.wsNew ws at_ json) (some rows) = some (failA json (message ws)) := by
  simp [refusal, hv, ha]

/-- A reserved ID is refused by the entire command, for arbitrary stores,
inputs and bases, including a multi-head base that would otherwise land a merge.
No store append, checkout write/removal, or audit append can occur. -/
theorem runOn_live_no_effect (ws : String) (at_ : Option Nat) (json : Bool)
    (rows : List Workspaces.Row) (inp : Input) (o l : Bytes) (st : FState)
    (hv : validWsName ws = true) (ha : active rows ws = true) :
    NoEffect (runOn false (some rows) (.wsNew ws at_ json) inp o l st) := by
  simp only [runOn, command, live_refusal ws at_ json rows hv ha]
  exact noEffect_of_replyOnly (failA_replyOnly json (message ws))

theorem runOn_unknown_no_effect (adopt : Bool) (ws : String) (at_ : Option Nat)
    (json : Bool) (inp : Input) (o l : Bytes) (st : FState) (hv : validWsName ws = true) :
    NoEffect (runOn adopt none (.wsNew ws at_ json) inp o l st) := by
  simp only [runOn, command, refusal, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact noEffect_of_replyOnly (failA_replyOnly json _)

/-- Directly over the store's existing event-log semantics. A valid log with
a live name refuses; an invalid log also refuses, so no validity premise is
needed for this safety direction. -/
theorem runOn_log_live_no_effect (log ws : String) (at_ : Option Nat) (json : Bool)
    (inp : Input) (o l : Bytes) (st : FState) (hv : validWsName ws = true)
    (ha : active (Workspaces.rows log) ws = true) :
    NoEffect (runOn false (registry log) (.wsNew ws at_ json) inp o l st) := by
  unfold registry
  split
  · exact runOn_live_no_effect ws at_ json _ inp o l st hv ha
  · exact runOn_unknown_no_effect false ws at_ json inp o l st hv

/-- Opting in only bypasses the registry reservation. The original command
still protects an existing local checkout and checks the base and name. -/
theorem runOn_adopt_eq (rows : List Workspaces.Row) (cmd : ACmd) (inp : Input)
    (o l : Bytes) (st : FState) :
    runOn true (some rows) cmd inp o l st = runAOn cmd inp o l st := by
  cases cmd <;> simp [runOn, command, refusal]

theorem runOn_fresh_eq (ws : String) (at_ : Option Nat) (json : Bool)
    (rows : List Workspaces.Row) (inp : Input) (o l : Bytes) (st : FState)
    (ha : active rows ws = false) :
    runOn false (some rows) (.wsNew ws at_ json) inp o l st =
      runAOn (.wsNew ws at_ json) inp o l st := by
  simp [runOn, command, refusal, ha]

/-- After the first checkout's existing audit event is committed, a second
default creation is reserved even if both planned on one store generation. -/
theorem registered_active (rows : List Workspaces.Row) (ws : String) (now : Nat) :
    active (Workspaces.step rows (.obj [("ts", .num now),
      ("event", .str "workspace_new"), ("workspace", .str ws)])) ws = true := by
  simp [active, Workspaces.step, Workspaces.strF, Workspaces.numF, Workspaces.field, List.lookup]

theorem removed_inactive (rows : List Workspaces.Row) (ws : String) :
    active (Workspaces.step rows (.obj [("event", .str "workspace_rm"),
      ("workspace", .str ws)])) ws = false := by
  simp [active, Workspaces.step, Workspaces.strF, Workspaces.field, List.lookup, List.any_filter]

/-- Transport metadata is explicit, exact and scoped to workspace creation by
refusal's command match; ordinary protocol clients get the safe default. -/
def adoptsTarget (target : String) : Bool :=
  (((target.splitOn "?").drop 1).headD "").splitOn "&" |>.contains "mochi-adopt=1"

#guard adoptsTarget "/api/v1?mochi-adopt=1"
#guard !adoptsTarget "/api/v1"
#guard !adoptsTarget "/api/v1?mochi-adopt=0"
#guard registry "not-json\n" == none
#guard registryOnce "not-json\n" == none
#guard registryOnce "" == registry ""
#guard registryOnce "{\"event\":\"workspace_new\",\"workspace\":\"x\"}\n"
  == registry "{\"event\":\"workspace_new\",\"workspace\":\"x\"}\n"
#guard ((registry "{\"event\":\"workspace_new\",\"workspace\":\"x\"}\n").map
  (active · "x")) == some true

#print axioms live_refusal
#print axioms runOn_live_no_effect
#print axioms runOn_unknown_no_effect
#print axioms runOn_log_live_no_effect
#print axioms runOn_adopt_eq
#print axioms runOn_fresh_eq
#print axioms registered_active
#print axioms removed_inactive
#print axioms registryGo_eq
#print axioms registry_eq_registryOnce
end Mochi.Impl.Agent.WsNewGuard
