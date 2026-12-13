import Mochi.Hot.ResolveS

/-! Reuse one live-file list for all keys in an edited resolve's report and
landing events. The no-edit reply already uses these equal report functions. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def reportJPaths (src : Repo.Src) (S : List (Change R)) (c : Change R)
    (r : Report) : List (String × J) :=
  reportJQ src (Repo.files src) S c r

@[csimp] theorem reportJ_eq_Paths : @reportJ = @reportJPaths := by
  funext src S c r
  exact (reportJQ_eq src S c r).symm

def landEventsPaths (now : Nat) (ws : String) (src : Repo.Src)
    (S : List (Change R)) (c : Change R) (r : Report) : List Action :=
  landEventsQ now ws src (Repo.files src) S c r

@[csimp] theorem landEvents_eq_Paths : @landEvents = @landEventsPaths := by
  funext now ws src S c r
  exact (landEventsQ_eq now ws src S c r).symm

end Mochi.Impl.Agent
