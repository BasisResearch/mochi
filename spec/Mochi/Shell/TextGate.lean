import Mochi.Remote.TextScope
import Mochi.Remote.StatusRefs

/-! The shell half of the local source-text gate (C31-R-textgate-scope).

`mochid` refuses a land or resolve whose Lean text carries a forbidden token
before it plans anything (`Remote.TextGate.refusalB`). A local store had no such
gate: `mochi land` against a store on this disk only ever got the facts gate,
which cannot see a `sorry` that never runs, so the text rule reached a local
project only by an agent remembering to run `tools/no_sorry_text.py`. This
reads what the gate needs -- the project's setting and the base dictionary
`status` already keeps -- and hands it to the proved comparison. No policy
lives here: `Remote.TextGate` decides, this only does the IO. -/
namespace Mochi.Shell.TextGate
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent

/-- `.mochi/textgate`: the project's setting, beside `.mochi/pinned`. -/
def settingFile : String := ".mochi/textgate"

/-- Absent, unreadable or unparsed is the default: the full check. -/
def readSetting : IO Mochi.Remote.TextGate.Setting := do
  try
    let f : System.FilePath := settingFile
    if ← f.pathExists then
      if (← f.metadata).byteSize > 1048576 then return {}
      return Mochi.Remote.TextGate.parseSetting (← IO.FS.readBinFile f).toList
    else return {}
  catch _ => return {}

/-- The base the written set is taken against: the dictionary `status` keeps in
`WS/.mochi/status-basis`, which is some numbered change of this project, read
back only when it came from the URL this workspace records. Its change number is
not checked: numbered changes are immutable and every one of them landed through
this same gate, so any of them is a clean base to compare against -- what
`findingFor_written_complete` needs is that the base's files are clean, not that
they are the workspace's own base. A missing, oversized, undecodable or
foreign-URL file gives `none`, and then the gate reads every supplied file. -/
def readBasis (dir : String) : IO (Option Mochi.Remote.TextGate.Basis) := do
  try
    let rd (n : String) : IO (Option String) := do
      let f : System.FilePath := (dir : System.FilePath) / mochiDir / n
      if ← f.pathExists then
        let s := (← IO.FS.readFile f).trimAscii.toString
        return if s.isEmpty then none else some s
      else return none
    let some url ← rd "remote" | return none
    let f : System.FilePath := (dir : System.FilePath) / mochiDir / "status-basis"
    unless ← f.pathExists do return none
    if (← f.metadata).byteSize > 128 * 1024 * 1024 then return none
    let some (u, _, fs) := Mochi.Remote.StatusRefs.cacheB.decode (← IO.FS.readBinFile f)
      | return none
    if u != url then return none
    return some fs
  catch _ => return none

/-- The scope for this command: the setting, and the base to compare against
when the setting asks for one. Nothing is read for a command the gate does not
check, and nothing is read at all at the default setting. -/
def scopeFor (cmd : ACmd) :
    IO (Mochi.Remote.TextGate.Setting × Option Mochi.Remote.TextGate.Basis) := do
  unless Mochi.Remote.TextGate.checked cmd do return ({}, none)
  let st ← readSetting
  match st.on, st.scope, cmd.dir? with
  | true, .written, some d => return (st, ← readBasis d)
  | _, _, _ => return (st, none)

/-- **The check, before any planning.** `none` means carry on; `some acts` is the
refusal, which `refusalForB_no_effect` says appends nothing, writes nothing,
removes nothing and records no event. -/
def check (cmd : ACmd) (files : List (List String × ByteArray)) :
    IO (Option (List Action)) := do
  let (st, bs) ← scopeFor cmd
  return Mochi.Remote.TextGate.refusalSetB st bs cmd files cmd.json

/-- The same for the loaded local path, whose files are byte lists
(`refusalForB_eq`: the same refusal). -/
def checkBytes (cmd : ACmd) (files : List (List String × Bytes)) :
    IO (Option (List Action)) := do
  let (st, bs) ← scopeFor cmd
  return Mochi.Remote.TextGate.refusalSet st bs cmd files cmd.json

end Mochi.Shell.TextGate
