import Mochi.Hot.ResolveThin
namespace FlagExtendBaseline
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent
-- Stable native entry point. Freeze the old executable before rebuilding its
-- dependency with the new compiler equality; do not use this as an old control
-- inside the newly linked executable.
@[noinline] def extend (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) :=
  ResolveThin.extendRows st m rows
end FlagExtendBaseline
