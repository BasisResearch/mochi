import Mochi.Remote.Projects
import Mochi.Shell.Retry
import Mochi.Shell.Tool
import Mochi.Shell.Telemetry

/-!
# The client's token and its GETs (shell)

Every GET that `mochi` sends to a project's daemon goes through `spawnGet`, so a private
project's reads carry its token whichever module asks (`Main.lean`, `Disk/MirrorCli.lean`).
Unverified shell (`docs/TCB.md`).
-/

namespace Mochi.Shell.RemoteGet

/-- The remote's bearer token: `MOCHI_TOKEN`; else, for a project's URL
(`https://HOST/NAME`, `Projects.projectOfUrl`), `~/.config/mochi/tokens/NAME`; else
`~/.config/mochi/token`. -/
def remoteToken (url : String) : IO (Option String) := do
  if let some t ← IO.getEnv "MOCHI_TOKEN" then return some t
  let some home ← IO.getEnv "HOME" | return none
  let files := (match Mochi.Remote.Projects.projectOfUrl url with
    | some n => [s!"{home}/.config/mochi/tokens/{n}"] | none => []) ++ [home ++ "/.config/mochi/token"]
  for f in files do
    if ← pathExistsR f then return some (← retryIntr (IO.FS.readFile f))
  return none

/-- Start a `curl` GET of `url`, with the remote's token (`remoteToken`) when there is one:
a private project answers a read only with it (`Remote.checkHeadP`), and a public one
ignores it. The token goes through curl's standard input (`-K -`), so it is in no command
line and no file. -/
def spawnGet (args : Array String) (url : String) :
    IO (IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }) := do
  let child ← IO.Process.spawn
    { cmd := ← Mochi.Shell.Tool.curl, args := #["-K", "-"] ++ args ++ (← Telemetry.requestHeaders) ++ #[url], stdin := .piped, stdout := .piped, stderr := .piped }
  let (cfg, child) ← child.takeStdin
  if let some t ← remoteToken url then
    let t := (t.trimAscii.toString.replace "\\" "\\\\").replace "\"" "\\\""
    cfg.putStr s!"header = \"Authorization: Bearer {t}\"\n"
    cfg.flush
  return child

end Mochi.Shell.RemoteGet
