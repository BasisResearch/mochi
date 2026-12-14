import Mochi.Hot.ResolveReach

namespace FlagMemoBaseline
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

-- This module imports neither ResolveThin nor StaleUnseen. Its two entry points
-- therefore compile before the new compiler equality is in scope.
@[noinline] def memo (S : List (Change R)) (M : List ChangeId) (c : Change R) :=
  ResolveReach.staleMemo S M c

@[noinline] def rows (st : FState) (m : Nat) (kept : List (ChangeId × List Flag)) :=
  Agent.extendRows st m kept

end FlagMemoBaseline
