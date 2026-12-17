import Mochi.Foot.PlanRd

/-! No tree is needed when none of the requested landing IDs has a read key.
The projected key list retains original order, duplicates and missing objects. -/
namespace Mochi.Foot.FlagReadsSparse
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def keys (R : Rd) (ids : List String) : List Path :=
  ids.flatMap fun id => match landingOfId id with
    | some c => ((R.obj c).map (·.reads)).getD []
    | none => []

theorem keys_filterMap (R : Rd) (ids : List String) (f : Path → Option (List String)) :
    (keys R ids).filterMap f = ids.flatMap (fun id => match landingOfId id with
      | some c => (((R.obj c).map (·.reads)).getD []).filterMap f
      | none => []) := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    simp only [keys,List.flatMap_cons,List.filterMap_append] at ih ⊢
    cases landingOfId id <;> simp only [List.filterMap_nil,ih]

def reads (R : Rd) (ids : List String) : List (List String) :=
  match keys R ids with
  | [] => []
  | ks@(_::_) =>
    let ops := (R.head treePath).treeOps.toList
    ks.filterMap (keyPathT ops (filesT ops))

theorem reads_eq (R : Rd) (ids : List String) : reads R ids = flagReadsRd R ids := by
  rw [← show (keys R ids).filterMap (keyPathT (R.head treePath).treeOps.toList
    (filesT (R.head treePath).treeOps.toList)) = flagReadsRd R ids from keys_filterMap R ids _]
  unfold reads
  cases keys R ids <;> rfl

def command (R : Rd) (inp : Input) : ACmd → ACmd
  | .resolve ids ws it rd j =>
    let has := rd ++ parseReads inp.reads
    .resolve ids ws it (rd ++ ((reads R ids).eraseDups.filter fun p => !has.contains p)) j
  | c => c

theorem command_eq (R : Rd) (inp : Input) (cmd : ACmd) :
    command R inp cmd = withFlagReadsRd R inp cmd := by
  cases cmd <;> simp only [command,withFlagReadsRd,reads_eq]

#print axioms keys_filterMap
#print axioms reads_eq
#print axioms command_eq
end Mochi.Foot.FlagReadsSparse
