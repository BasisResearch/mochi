import Mochi.Impl.Agent.LandRefusalAssembly

/-! Executable counterexample to removing land's `refusalUnproved` exclusion
without changing the unrestricted `runAOn` statement. This deliberately supplies
an incoherent state. It is finite executable evidence, not a kernel theorem or
a claim that a production caller can supply this state. No store is written. -/
namespace LandAStateSeparation
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def oldFiles : List (List String × Bytes) := [(["a"], [111, 108, 100, 10])]
def newFiles : List (List String × Bytes) := [(["a"], [110, 101, 119, 10])]

def state : FState :=
  match ({ (default : FState) with nextChange := 2 }).doSnapshot
      (mkWorkspace oldFiles) none "worker" "edit" [] with
  | .error _ => default
  | .ok (s, _) =>
    { s with
      nextChange := 2
      main := #[2, 3]
      changes := s.changes.insert 3 ⟨3, [2, 3], [], ⟨"other", ""⟩, [], []⟩ }

def input : Input := { files := newFiles, base := (Base.head []).render.toUTF8.toList }
def command : ACmd := .land "worker" none "edit" [] true
def actions : List Action := runAOn command input [] [] state

def reports (acts : List Action) : List String := acts.filterMap fun a => match a with
  | .out b => some (String.fromUTF8! b.toByteArray)
  | .err e => some e
  | _ => none

def check (ok : Bool) (label : String) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError s!"FAIL {label}")

def main : IO Unit := do
  check (state.frontier == [] &&
      priorLanding state "worker" "edit" (.head []) newFiles == none)
    "counterexample enters fresh-land branch"
  check (exitOf actions == some exitFailed && refusalCode exitFailed)
    "counterexample exits with a refusal code"
  check ((appendsOf actions).map (·.1) == [objFile, logFile])
    "counterexample retains both store appends"
  check ((reports actions).any (fun s => (s.splitOn "change 2 is not the last landing").length > 1))
    "counterexample reports the actual last-landing mismatch"
  let coherent := runAOn command input [] [] default
  check (exitOf coherent == some exitOk && (appendsOf coherent).length == 2)
    "coherent empty-store control succeeds"
  IO.println "land A state-separation witness: 5 checks passed (no IO effects performed)"
end LandAStateSeparation

def main : IO Unit := LandAStateSeparation.main
