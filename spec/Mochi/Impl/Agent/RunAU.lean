import Mochi.Impl.Agent.LandU
import Mochi.Impl.Agent.ResolveReads

/-!
# The client's entry, with the overlap-only gate

`runARWU` is `runARW` (`ResolveReads.lean`: a retry answered from its first
reply, a refresh's sides, and the flag reads) with `runAOnFU` in place of
`runAOnF`, so a landing from a base with conflicted files it leaves exactly as
they are goes through and leaves them alone. `runARWU_eq`: with nothing left
alone it is `runARW`.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Fast Mochi.Forge

/-- `runARW` through `runAOnFU`. -/
def runARWU (cmd : ACmd) (inp : Input) (o l : Bytes) : List Cli.Action :=
  match FState.load o l with
  | .error e => failA cmd.json e
  | .ok st =>
    let cmd := ACmd.withFlagReads st inp cmd
    match retryFix cmd inp (Thunk.pure o) (Thunk.pure l) st with
    | some acts => acts
    | none => refreshSides cmd inp st (runAOnFU cmd inp o l st)

/-- **With nothing left alone, `runARWU` is `runARW`.** -/
theorem runARWU_eq (cmd : ACmd) (inp : Input) (o l : Bytes)
    (hla : ∀ st : FState, FState.load o l = .ok st → ∀ b : Base,
      leftAlone st (Cli.mkWorkspace (p4FilesOn st inp.files (baseOn st b).1).1) (baseOn st b).1 = [])
    (hpl : PLAgrees inp.files) :
    runARWU cmd inp o l = runARW cmd inp o l := by
  unfold runARWU runARW
  cases h : FState.load o l with
  | error e => rfl
  | ok st =>
    simp only [runAOnFU_eq _ inp o l st (hla st h) hpl]
    rfl

end Mochi.Impl.Agent
