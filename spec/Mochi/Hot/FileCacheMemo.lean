import Mochi.Impl.Agent.Cli
namespace Mochi.Impl.Agent.FileCacheMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast
/-- The thunk is constructed before the reader closure, so repeated lookups share it. -/
@[noinline] def reader {α : Type} (read : Nat → Option α) (f : Nat) : Unit → Option α :=
  let value := Thunk.mk fun _ => read f
  fun _ => value.get

def contents {α : Type} (fs : Thunk (List (Nat × List String))) (read : Nat → Option α) :
    Thunk (Std.HashMap (List String) (Unit → Option α)) :=
  Thunk.mk fun _ => PathCache.firstMap (fs.get.map fun (f, p) => (p, reader read f))

theorem contents_eq {α : Type} (fs : Thunk (List (Nat × List String))) (read : Nat → Option α) :
    contents fs read = PathCache.contents fs read := rfl

def cache (v : FView) : FileCache :=
  let fs := Thunk.mk fun _ =>
    let tops := (v.get treePath).treeOps.toList
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t => liveFiles tops t
  ⟨fs, contents fs (fun f => (v.fileLines f).map (·.map (·.2)))⟩

theorem cache_eq (v : FView) : cache v = fileCache v := rfl
#print axioms cache_eq
end Mochi.Impl.Agent.FileCacheMemo
