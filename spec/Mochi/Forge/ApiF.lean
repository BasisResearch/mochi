import Mochi.Forge.Api

/-!
# C16-R-disk S5: the directory listing with the live files read once

`Api.dirsOut` asks `Views.entries` for each directory, and each asks `Repo.files`, which
flattens the whole tree again: on Cove that is a flatten per directory. `dirsOutF` reads the
live files once; it is the same function (`dirsOut_eq_dirsOutF`), so compiled code runs it.
-/

namespace Mochi.Forge.Api

open Mochi.Impl Mochi.Forge.Repo

def dirsOutF (src : Src) : List (String × Option (List Views.Entry)) :=
  match files src with
  | some fs => (Views.dirPaths fs).map fun p => (Cli.pathStr p, some ((Views.childNames fs p).map (Views.entryOf src fs p)))
  | none => (Views.dirPaths []).map fun p => (Cli.pathStr p, none)

@[csimp] theorem dirsOut_eq_dirsOutF : @dirsOut = @dirsOutF := by
  funext src
  unfold dirsOut dirsOutF Views.entries
  cases files src <;> rfl

end Mochi.Forge.Api
