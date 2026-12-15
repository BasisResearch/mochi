import Mochi.Remote.ResolveC
import Mochi.Remote.PlanChild
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli Mochi.Remote
namespace RefreshMemoryCheck
-- Compiled before importing the new compiler substitution.
@[noinline] def reference (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (ws : String) (json : Bool) (i : InputB) (S : SnapT) : Bytes :=
  encodePlan (mkOfResolveCT prov rows none none now (.agent (.refresh ws json) i) S)
end RefreshMemoryCheck
