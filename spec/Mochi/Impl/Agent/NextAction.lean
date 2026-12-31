import Mochi.Coord.Resolution

/-! # The next action, from a report an agent already has

`mochi next` reduces one `--json` reply (land, resolve, refresh, conflicts,
conflict, workspace status) to the commands to run next, the ids they concern
and a bounded number of witnesses. Everything here is a function of that one
reply: no store, log, workspace or server is consulted.

* Ids are never cut: a `resolve` that leaves out a joined conflict is refused.
  Joined conflicts are the coordinator's own groups (`Coord.groupIds`).
* Witnesses are cut to `limit` rows and each path list to `pathCap`. Every cut
  is counted in the output (`omitted_witnesses`, `more_paths`,
  `omitted_diff_lines`, ...), and rows keep the reply's order. -/
-- Constants are built when used, not at the start of every `mochi` command.
set_option compiler.extract_closed false

namespace Mochi.Impl.Agent.NextAction
open Mochi.Forge.Json (J)
open Mochi.Impl.Agent.Workspaces (field strF numF)

structure Opts where
  limit : Nat := 5
  workspace : Option String := none

def maxLimit : Nat := 50
def pathCap : Nat := 3
def errorCap : Nat := 600

/-- What to do about a reply, before the witnesses are cut. -/
structure Step where
  next : List String := []
  note : String
  ids : List String := []
  rows : List J := []
  extra : List (String × J) := []

/-! ## Reading fields -/

def arrF (j : J) (k : String) : List J :=
  match field j k with
  | some (.arr xs) => xs
  | _ => []

def strs (xs : List J) : List String :=
  xs.filterMap fun x => match x with
    | .str s => some s
    | _ => none

def strsF (j : J) (k : String) : List String := strs (arrF j k)

def boolF (j : J) (k : String) : Option Bool :=
  match field j k with
  | some (.bool b) => some b
  | _ => none

def has (j : J) (k : String) : Bool := (field j k).isSome

/-- The fields `ks` of `j` that are present, unchanged. -/
def keep (j : J) (ks : List String) : List (String × J) :=
  ks.filterMap fun k => (field j k).map fun v => (k, v)

/-- Ids are pasted into commands, so only the ids `mochi conflict` accepts. -/
def validIds (ids : List String) : List String := (ids.filter Mochi.Coord.validId).eraseDups

/-! ## Commands -/

def claimCmd (id ws : String) : String := s!"mochi conflict claim {id} --workspace {ws} --json"
def refreshCmd (ws : String) : String := s!"mochi refresh {ws} --json"
def landCmd (ws : String) : String := s!"mochi land {ws} --json"
def resolveCmd (ids : List String) (ws : String) : String :=
  "mochi resolve " ++ " ".intercalate ids ++ s!" --workspace {ws} --json"

/-- The caller's workspace, else the reply's, else the placeholder `WS`. The
name goes into a command, so anything but a plain workspace name is a placeholder. -/
def workspaceOf (o : Opts) (reported : Option String) : String :=
  match o.workspace.orElse (fun _ => reported) with
  | some w => if validWsName w then w else "WS"
  | none => "WS"

/-! ## Witness rows -/

def pathsJ (ps : List String) : List (String × J) :=
  ("paths", .arr ((ps.take pathCap).map J.str)) ::
    (if ps.length ≤ pathCap then [] else [("more_paths", .num (ps.length - pathCap))])

def row (kind : String) (fields : List (String × J)) : J := .obj (("kind", .str kind) :: fields)

def pathRow (kind p : String) : J := row kind [("path", .str p)]

def staleRow (id : String) (w : J) : J :=
  row "stale" (("id", .str id) :: keep w ["change", "workspace"] ++ pathsJ (strsF w "paths"))

/-- Where a diff starts and how long it is; the diff itself stays in the reply. -/
def diffRow (kind : String) (w : J) : J :=
  let d := (strF w "diff").getD ""
  let ls := if d.isEmpty then [] else d.splitOn "\n"
  row kind (keep w ["path", "change", "workspace"] ++
    [("at", .str (ls.headD "")), ("omitted_diff_lines", .num (ls.length - 1))])

def itemRow (it : Item) : J :=
  let lines := (arrF it.json "lines").foldl (fun n x => match x with
    | .arr ys => n + ys.length
    | _ => n) 0
  .obj (keep it.json ["id", "kind", "path", "change", "changes", "workspace", "flags"] ++
    (if lines == 0 then [] else [("omitted_lines", .num lines)]))

/-! ## One step per kind of reply -/

def sidesNote (ws : String) : String :=
  s!"after refresh, read the sides in {wsDir ws}/.mochi/conflicts/, write the intended files and run the tests; "

/-- `mochi conflicts --json`: the first group of joined conflicts, files before
stale-only landings. -/
def ofConflicts (o : Opts) (xs : List J) : Step :=
  let opn : List Item := xs.filterMap fun x =>
    match strF x "id", boolF x "open" with
    | some i, some true => if Mochi.Coord.validId i then some ⟨i, true, x, []⟩ else none
    | _, _ => none
  let counts := [("open", J.arr (opn.map fun it => .str it.id)),
    ("omitted_resolved", J.num (xs.length - opn.length))]
  match opn with
  | [] => { note := "nothing open", extra := counts }
  | first :: _ =>
    let ws := workspaceOf o none
    let seed := (Mochi.Coord.joint opn).headD first.id
    let group := Mochi.Coord.groupIds opn [seed]
    let mine := opn.filter fun it => group.contains it.id
    let ids := mine.map (·.id)
    let files := ids.any (·.startsWith "F")
    { next := [claimCmd seed ws, refreshCmd ws, resolveCmd ids ws]
      note := (if files then sidesNote ws else "after refresh, rerun the tests; ") ++
        "resolve exactly the ids the claim returns"
      ids
      rows := mine.map itemRow ++
        mine.flatMap fun it => (arrF it.json "stale").map (staleRow it.id)
      extra := counts }

/-- A landed `land` or `resolve`. -/
def ofLanding (o : Opts) (j : J) (change exit : Nat) : Step :=
  let ws := workspaceOf o (strF j "workspace")
  let me := s!"L{change}"
  let flags := strsF j "flags"
  let dropped := arrF j "dropped"
  let tree := strsF j "tree_conflicts"
  let left := strsF j "open"
  let conflicted := flags.contains "conflicted" || !dropped.isEmpty || !tree.isEmpty
  let stale := flags.contains "stale"
  let flagged := flags.contains "conflicted" || stale
  let ids := validIds ((if flagged then [me] else []) ++ dropped.filterMap (strF · "id") ++ tree ++ left)
  let sided := (arrF j "sides").filterMap (strF · "path")
  let gate := match field j "gate" with
    | some g => if boolF g "ok" == some false then
        [row "gate" (keep g ["how"] ++
          [("pinned_changed", .num (arrF g "pinned_changed").length),
           ("new_axioms", .num (arrF g "new_axioms").length),
           ("theorems_lost", .num (arrF g "theorems_lost").length)])] else []
    | none => []
  let rows := gate ++
    (arrF j "sides").map (diffRow "side") ++
    ((strsF j "conflicts").filter (!sided.contains ·)).map (pathRow "conflict") ++
    dropped.map (fun d => row "dropped" (keep d ["id", "path", "changes"])) ++
    (arrF j "stale").map (staleRow me) ++
    (arrF j "changed").map (diffRow "changed") ++
    (arrF j "decl_stale").map (fun d => row "decl_stale" (keep d ["change", "workspace"] ++
      [("decls", .num (arrF d "decls").length)])) ++
    (arrF j "field_conflicts").map (fun d => row "field_conflict" (keep d ["path"] ++
      [("fields", .num (arrF d "fields").length)]))
  if exit == 0 then { note := s!"change {change} landed; nothing to resolve", rows } else
  match ids with
  | [] => { note := s!"change {change} landed, but a gate, declaration or field check flagged it; " ++
      "fix what the witnesses name and land again", rows }
  | seed :: _ =>
    if conflicted || !left.isEmpty then
      { next := [claimCmd seed ws, refreshCmd ws]
        note := sidesNote ws ++ "then resolve every id the claim returns", ids, rows }
    else
      { next := [refreshCmd ws, resolveCmd ids ws]
        note := "after refresh, rerun the tests before resolving", ids, rows }

/-- A `refresh` that moved the workspace. -/
def ofRefresh (o : Opts) (j : J) : Step :=
  let ws := workspaceOf o (strF j "workspace")
  let conflicted := strsF j "conflicted"
  let kept := strsF j "kept"
  let ids := validIds (strsF j "open")
  let rows := conflicted.map (pathRow "conflicted") ++ kept.map (pathRow "kept") ++
    (arrF j "changed").map (diffRow "changed") ++
    (strsF j "also_changed").map (pathRow "also_changed")
  if !conflicted.isEmpty then
    { next := ["mochi conflicts --json"]
      note := s!"main is conflicted: write the intended files from {wsDir ws}/.mochi/conflicts/, run the tests, " ++
        s!"then resolve the open ids with --workspace {ws}", ids, rows }
  else if !kept.isEmpty then
    { next := [landCmd ws]
      note := "kept edits are in no file on main: land them, or delete those files if the removal is right", ids, rows }
  else if !ids.isEmpty then
    { next := [resolveCmd ids ws], note := "run the tests first", ids, rows }
  else { note := "workspace is on main; run the tests and continue", rows }

/-- `workspace status`. -/
def ofStatus (o : Opts) (j : J) (clean : Bool) : Step :=
  let ws := workspaceOf o (strF j "workspace")
  let rows := (strsF j "base_conflicted").map (pathRow "base_conflicted") ++
    (strsF j "changed").map (pathRow "changed") ++ (strsF j "added").map (pathRow "added") ++
    (strsF j "removed").map (pathRow "removed")
  if clean then { note := "no unlanded edits", rows }
  else if !(strsF j "base_conflicted").isEmpty then
    { next := ["mochi conflicts --json"]
      note := "the base has conflicts: a land is refused, resolve them by id", rows }
  else { next := [landCmd ws], note := "unlanded edits: run the tests, then land", rows }

/-- A `mochi conflict` or closed `resolve` reply. `none`: not a decision, so its
message is reported as an error. -/
def ofCoord (o : Opts) (j : J) (status : String) (exit : Nat) : Option Step :=
  let owner := strF j "owner"
  let left := validIds (strsF j "remaining")
  let named := validIds (strsF j "ids")
  let ids := if left.isEmpty then named else left
  let lease := keep j ["owner", "expires_at"]
  let work := fun (ws : String) =>
    ({ next := [refreshCmd ws, resolveCmd ids ws], note := sidesNote ws ++ "then resolve",
       ids, extra := lease } : Step)
  let one := fun (cmd note : String) =>
    ({ next := (ids.take 1).map fun i => s!"mochi conflict {cmd} {i} --workspace {workspaceOf o none}" ++
         (if cmd == "wait" then " --timeout 30 --json" else " --json"),
       note, ids, extra := lease } : Step)
  match status with
  | "claimed" => some (work (workspaceOf o owner))
  | "open" => some (if owner.isSome then work (workspaceOf o owner) else one "claim" "unclaimed: claim before editing")
  | "contended" => some (one "wait" "another claim holds these ids; do other work or wait")
  | "expired" => some (one "claim" "the claim is gone: claim again before editing")
  | "timeout" => some (one "status" "the wait timed out; ownership did not change")
  | "released" => some { note := "claim released", ids }
  | "already_resolved" =>
    let rows := (arrF j "reconciliation").map fun r => row "reconciliation" (keep r ["path", "status"])
    let extra := keep j ["resolved_by"]
    some (if exit == 0 then { note := "already resolved; rerun the checks on head", ids := left, rows, extra }
      else { next := [s!"mochi workspace status {workspaceOf o none} --json"]
             note := "already resolved, but compare your edits with head; do not retry closed ids"
             ids := left, rows, extra })
  | _ => none

/-- A refused command. The reply's own message is the instruction. -/
def ofFailure (o : Opts) (j : J) (msg : String) : Step :=
  let ws := workspaceOf o (strF j "workspace")
  let named := validIds ((arrF j "conflicts").filterMap (strF · "id"))
  let paths := strsF j "conflicts"
  let error := [("error", J.str (msg.take errorCap).toString)] ++
    (if msg.length ≤ errorCap then [] else [("omitted_error_chars", .num (msg.length - errorCap))])
  match named with
  | seed :: _ =>
    let fix := ws ++ "-fix"
    { next := [s!"mochi workspace new {fix} --base head --json", claimCmd seed fix]
      note := s!"main has conflicts that are not yours and {ws} is unchanged: resolve them in {fix}, then refresh {ws}"
      ids := named
      rows := (arrF j "conflicts").map fun c => row "conflict" (keep c ["id", "path"])
      extra := error }
  | [] =>
    if paths.isEmpty then { note := "refused; follow the error message", extra := error } else
    let sided := (arrF j "sides").filterMap (strF · "path")
    { next := [s!"mochi workspace new {ws}-fix --base head --json"]
      note := s!"reconcile your edits from {ws} in {ws}-fix, then run the tests and land there"
      rows := (arrF j "sides").map (diffRow "side") ++
        (paths.filter (!sided.contains ·)).map (pathRow "conflict")
      extra := error }

/-- The step for a reply, by its shape; `none` if it is not one of the replies above. -/
def step (o : Opts) (j : J) : Option Step :=
  let exit := (numF j "exit").getD 1
  let failure := (strF j "error").map (ofFailure o j)
  match strF j "status" with
  | some s => (ofCoord o j s exit).orElse fun _ => failure
  | none =>
    if boolF j "ok" == some false then failure
    else match field j "items", boolF j "clean", numF j "change" with
    | some (.arr xs), _, _ => some (ofConflicts o xs)
    | _, some clean, _ => some (ofStatus o j clean)
    | _, _, some change => if has j "flags" then some (ofLanding o j change exit) else none
    | _, _, none => if has j "from" && has j "base" then some (ofRefresh o j) else none

/-! ## Accepting a reply -/

/-- `j` as the value of the text `s`, if it prints exactly `s`. The candidate
can come from any reader. -/
def accept (j : J) (s : String) : Option J :=
  if Mochi.Forge.Json.encS j "" = s then some j else none

/-- **An accepted value is the proved parser's**, whatever read it. -/
theorem accept_sound {j k : J} {s : String} (h : accept j s = some k) :
    Mochi.Forge.Json.parse s.toList = some k := by
  unfold accept at h
  split at h
  · rename_i he
    cases h
    rw [← he, Mochi.Forge.Json.encS_eq]
    simpa using Mochi.Forge.Json.parse_enc j
  · contradiction

/-! ## The bounded reply -/

def shown (o : Opts) (rows : List J) : List J := rows.take o.limit
def hidden (o : Opts) (rows : List J) : Nat := rows.length - o.limit

theorem shown_bounded (o : Opts) (rows : List J) : (shown o rows).length ≤ o.limit := by
  rw [shown, List.length_take]; omega

/-- The witness cut is exact: what is shown and what is counted make up every row. -/
theorem shown_hidden (o : Opts) (rows : List J) :
    (shown o rows).length + hidden o rows = rows.length := by
  rw [shown, hidden, List.length_take]; omega

def render (o : Opts) (j : J) (s : Step) : J :=
  .obj (keep j ["ok", "exit"] ++
    [("next", .arr (s.next.map J.str)), ("note", .str s.note), ("ids", .arr (s.ids.map J.str)),
     ("witnesses", .arr (shown o s.rows)), ("omitted_witnesses", .num (hidden o s.rows))] ++ s.extra)

/-- The whole command: the bounded reply and the exit code of the original one. -/
def answer (o : Opts) (j : J) : Option (J × Nat) := do
  let exit ← numF j "exit"
  let s ← step o j
  return (render o j s, exit)

end Mochi.Impl.Agent.NextAction
