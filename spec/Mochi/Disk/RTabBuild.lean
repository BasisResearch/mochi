import Mochi.Disk.RTab
import Mochi.Disk.IxWrite
import Mochi.Forge.Fast
import Mochi.Forge.LogF
import Mochi.Forge.Thin
import Mochi.Forge.CliText

/-!
# C27-T-D1: building the reader's rendered tables

From a state, every answer `mread` gives, rendered by the client's own text
functions (`Forge.CliText`) over the forge's own answers: `log`, and for every
live file and directory `history/P`, and for every live file `blame/P` and
`show/P` (its bytes at the head, `Views.rawOf`, the forge's `raw` answer; a
conflicted file has none). Written to `DIR/rt`, `DIR/rt.blob` (`rtBuild`) and `DIR/logends` (the
end of each log line in the `log` value).

The answers are computed once each, by reads proved equal to the forge's:
the change list by `LogF.changesF` (`changesF_eq`), a path's history from it
with the file keys in a hash set (`histFrom_eq`: it is `Views.history` on the
thin source, so `answer`'s history, `Thin.answer_srcOfT`), and a file's blame
through the owner index built once over the thin source (`Fast.blameIx_eq`,
`Thin.answer_srcOfT`: no change's texts are expanded).
-/

namespace Mochi.Disk

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo Mochi.Forge.Api
  Mochi.Forge.CliText

/-- `Views.history`, from a change list and file list computed once. -/
def histFrom (cs : List ChangeInfo) (fs : List (Nat × List String)) (p : List String) : List ChangeInfo :=
  let ks := Std.HashSet.ofList ((Views.filesUnder fs p).map fun x => fileKey x.1)
  cs.filter fun c => c.landed && c.writes.any fun w => ks.contains w

theorem contains_ofList_path (l : List Path) (x : Path) :
    (Std.HashSet.ofList l).contains x = l.contains x := by
  rw [Std.HashSet.contains_ofList]

theorem histFrom_eq (st : FState) (p : List String) :
    histFrom (LogF.changesF st) ((files (LogF.srcH st)).getD []) p = LogF.historyF st p := by
  unfold histFrom LogF.historyF
  simp only [contains_ofList_path]

/-- The rows and the log's line ends. -/
def renderRows (st : FState) : List (ByteArray × ByteArray) × List Nat :=
  let cs := LogF.changesF st
  let lines := logLines (Wire.toJ (.changes cs))
  let ends := (lines.foldl (fun (acc : Array Nat × Nat) l =>
    let e := acc.2 + l.utf8ByteSize; (acc.1.push e, e)) (#[], 0)).1.toList
  let fs := (files (LogF.srcH st)).getD []
  let dirs := Views.dirPaths fs
  let hist := (dirs ++ fs.map (·.2)).map fun p =>
    (s!"history/{pathStr p}".toUTF8,
      (historyText (Wire.toJ (.history (pathStr p) (histFrom cs fs p)))).toUTF8)
  let src := Thin.srcOfT st
  let ix := Fast.ownerIx src
  let sh := LogF.srcH st
  let bl := fs.flatMap fun (f, p) =>
    let j := Wire.toJ (.blame (pathStr p) f ((Fast.blameIx src ix f).map (·.map (hunkOut src.text))))
    let t := blameText j
    (s!"blame/{pathStr p}".toUTF8, (if t.isEmpty then "no changes\n" else t).toUTF8) ::
      match Views.rawOf sh f with
      | some b => [(s!"show/{pathStr p}".toUTF8, b.toByteArray)]
      | none => []
  (("log".toUTF8, (String.join lines).toUTF8) :: hist ++ bl, ends)

def writeRTabs (dir : String) (st : FState) : IO Bool := do
  let (rows, ends) := renderRows st
  let (t, b) := rtBuild rows
  IO.FS.createDirAll dir
  if !(← replaceTable s!"{dir}/rt.blob" b) then return false
  if !(← replaceTable s!"{dir}/logends" (encTM tabMagic ends)) then return false
  replaceTable s!"{dir}/rt" t

end Mochi.Disk
