import Mochi.Compat.StringTrim
import Mochi.Disk.KeyLsm
import Mochi.Disk.IxWrite

/-!
# C27 S1 M8: writing the writer tables' base (shell)

The base (M5's four files, written from the first `b` changes' writers) lives in
its own directory `keys.<b>`; the file `keys` names the current one and is
replaced atomically (`replaceTable`: new file, `fsync`, rename, `fsync` of the
directory) only after every base file is durable, so a crash leaves the old
base or the new one, never a mix. A landing writes nothing here: its changes
are the delta, read through the mapped index (`writersLsm`). Every `K` landings
`rebase` merges the mapped base and the delta (`baseMap`, `mergeMap`:
`nextBase_getD`, the first `b + d` changes' writers) and writes the next base.
Unverified shell like `IxWrite.lean` (`docs/TCB.md`).
-/

namespace Mochi.Disk

open Mochi.Impl

/-- The mapped base: its four files and the number of changes it covers. -/
structure KeyBase where
  b : Nat
  cm : Mmap
  kb : Mmap
  dx : Mmap
  ex : Mmap

/-- Write a base from a writers map: the four files in `keys.<b>`, then the pointer. -/
def writeBase (dir : String) (W : Std.HashMap Path (List ChangeId)) (b : Nat) : IO Bool := do
  let B := max 1 W.size
  let (kc, kbl, sp, wc) := writersTabsF W B
  let d := s!"{dir}/keys.{b}"
  IO.FS.createDirAll d
  for (n, bytes) in [("kc", encTM tabMagic kc), ("kb", kbl.toByteArray), ("ws", encIx sp), ("wc", encTM tabMagic wc)] do
    if !(← replaceTable s!"{d}/{n}" bytes) then return false
  replaceTable s!"{dir}/keys" (toString b).toUTF8

/-- Open the current base. -/
def openBase (dir : String) : IO (Option KeyBase) := do
  let p ← readArr s!"{dir}/keys"
  let some b := (String.fromUTF8? p).bind (·.trim.toNat?) | return none
  let d := s!"{dir}/keys.{b}"
  try
    return some ⟨b, ← Mmap.open s!"{d}/kc", ← Mmap.open s!"{d}/kb", ← Mmap.open s!"{d}/ws", ← Mmap.open s!"{d}/wc"⟩
  catch _ => return none

/-- **Rebase**: merge the mapped base and the delta `ids` (the changes after it,
in store order) and write the next base; the old directory is removed after the
pointer moved. -/
def rebase (dir : String) (base : KeyBase) (om xm : Mmap) (ids : List ChangeId) : IO Bool := do
  if ids.isEmpty then return true
  let W := mergeMap (baseMap base.cm base.kb base.dx base.ex) (changeAtMS om xm) ids
  if !(← writeBase dir W (base.b + ids.length)) then return false
  try IO.FS.removeDirAll s!"{dir}/keys.{base.b}" catch _ => pure ()
  return true

end Mochi.Disk
