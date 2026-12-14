import Mochi.Hot.DeclLinesCached
import Mochi.Impl.Fast.SnapshotBA
namespace DeclMarksBaseline
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
@[noinline] def statements (v : FView) (ds : List Search.Decl) : List (List Nat) :=
  let cache := DeclLinesCached.table v.fileLines (livePairs v)
  ds.map fun e => DeclLinesCached.stmt (DeclLinesCached.lineMap cache e.path) e
@[noinline] def reads := DeclLinesCached.reads
end DeclMarksBaseline
