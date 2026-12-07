import Mochi.Forge.Engine
import Mochi.Impl.LandingTests

/-!
# Brute-force checks of the engine queries (C8)

On the register registry of `LandingTests.lean`, every sequence of up to
five operations over a small alphabet (submits of six fixed changes, landings
with the open gate and with the proof gate, undo) is run, and on every
reachable state:

* `preview` agrees with `land`: a ready, allowed preview lands and records
  exactly the previewed flags; a ready, refused preview is refused by the
  gate; `missing`/`landed`/`blocked` match `land`'s errors;
* `landings` lists exactly the log's land entries;
* `conflicts` lists exactly the paths written by landed changes whose values
  disagree;
* `gateReportFor` is empty exactly when the proof gate allows the landing.

No proof depends on these; they are the evidence behind the statements.
-/

namespace Mochi.Forge.Tests

open Mochi.Impl Mochi.Impl.State Mochi.Impl.Tests Mochi.Forge.Engine Mochi.LeanFacts

abbrev S := State regBackend

/-- Six changes: 1 and 2 write `a` concurrently, 3 reads `a` without seeing 2,
4 proves `t`, 5 breaks `t`, 6 adds a `sorry` (value 2) to `u`. -/
def pool : List (Change RR) :=
  [ch 1 [] [] [(["a"], 1)], ch 2 [] [] [(["a"], 2)], ch 3 [1] [["a"]] [(["b"], 3)],
   ch 4 [] [] [(["t"], 0)], ch 5 [4] [] [(["t"], 1)], ch 6 [] [] [(["u"], 2)]]

inductive TOp where
  | submit (k : Nat)
  | land (i : ChangeId)
  | landP (i : ChangeId)
  | undo

def alphabet : List TOp :=
  (List.range 6).map .submit ++ [1, 2, 3, 4, 5, 6].map .land ++ [4, 5, 6].map .landP ++ [.undo]

def step (s : S) : TOp → Option S
  | .submit k => (pool[k]?).bind fun c => (s.submit c).toOption
  | .land i => (s.land openGate i none).toOption
  | .landP i => (s.land proofGate i none).toOption
  | .undo => (s.undo openGate none).toOption

/-- Every state reachable in at most `n` successful operations, each once
(identified by its op log). -/
def reach : Nat → List S
  | 0 => [State.init]
  | n + 1 =>
    let r := reach n
    let next := (r.flatMap fun s => alphabet.filterMap (step s)).filter fun s => s.log.length == n + 2
    r ++ next

def flagsEq (a b : List Flag) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def logOp (s : S) : Option LogOp := s.log.getLast?.map (·.op)

def landFlags : Option LogOp → Option (List Flag)
  | some (.land _ fs) => some fs
  | _ => none

/-- `preview` against `land`, for one gate. -/
def previewOK {g : Gate RR} (G : ExecGate regBackend g) (s : S) (i : ChangeId) : Bool :=
  match preview G s i, s.land G i none with
  | .ready fs true, .ok s' => (landFlags (logOp s')).any (flagsEq fs)
  | .ready _ false, .error .gateRefused => true
  | .missing, .error .missing => true
  | .landed, .error .alreadyLanded => true
  | .blocked d, .error (.depMissing d') => d == d'
  | _, _ => false

def landingsOK (s : S) : Bool :=
  let fromLog := (List.range s.log.length).filterMap fun k =>
    match (s.log[k]?).map (·.op) with
    | some (LogOp.land i fs) => some (k, i, fs)
    | _ => none
  landings s == fromLog

/-- Conflicts by brute force: a path written by a landed change holding two
different values. -/
def conflictsBF (s : S) : List Path :=
  let ws := s.repo.landed.flatMap fun c => c.edits.map fun e => (e.path, e.op)
  (ws.map (·.1)).eraseDups.filter fun p => !allEq ((ws.filter (·.1 == p)).map (·.2))

def conflictsOK (s : S) : Bool :=
  (conflicts s).all ((conflictsBF s).contains ·) && (conflictsBF s).all ((conflicts s).contains ·)

def gateOK (s : S) (i : ChangeId) : Bool :=
  match gateReportFor regFacts pol s i, preview proofGate s i with
  | some rep, .ready _ ok => rep.ok == ok
  | none, .missing => true
  | some _, .landed => true
  | some _, .blocked _ => true
  | _, _ => false

def allOK (s : S) : Bool :=
  [1, 2, 3, 4, 5, 6, 7].all (fun i => previewOK openGate s i && previewOK proofGate s i && gateOK s i) &&
    landingsOK s && conflictsOK s

def states : List S := reach 6

#guard states.length > 1000
#guard states.all allOK

-- Some state has a stale landing, a conflicted landing, a conflict on main,
-- a blocked preview and gate reports with violations: the checks are not vacuous.
#guard states.any fun s => !(staleLandings s).isEmpty
#guard states.any fun s => !(conflictedLandings s).isEmpty
#guard states.any fun s => !(conflicts s).isEmpty
#guard states.any fun s => (preview openGate s 3) matches .blocked _
#guard states.any fun s => match gateReportFor regFacts pol s 5 with
  | some rep => !rep.lost.isEmpty
  | none => false
#guard states.any fun s => match gateReportFor regFacts pol s 6 with
  | some rep => !rep.axioms.isEmpty
  | none => false

end Mochi.Forge.Tests
