import Mochi.Shell.Disk
import Mochi.Shell.Build
import Mochi.Shell.BuildCache
import Mochi.Shell.Toolchains
import Mochi.Shell.Upgrade
import Mochi.Shell.NextAction
import Mochi.Disk.MirrorCli
import Mochi.Coord.Protocol
import Mochi.Forge.Api

/-!
# What each command takes

One entry per command, for `mochi COMMAND --help`, `mochi help COMMAND` and the message
after arguments that do not parse. Asking for help runs nothing: it needs no store, takes
no lock and sends no telemetry.
-/

namespace Mochi.Shell.Help

structure Entry where
  words : List String
  usage : String
  does : String := ""

private def entry (words args does : String) : Entry :=
  { words := words.splitOn " ", does
    usage := s!"usage: mochi {words}{if args.isEmpty then "" else " " ++ args}\n" }

def entries : List Entry := [
  entry "workspace new" "NAME --base N|head|green [--from WS] [--reuse WS] [--view] [--adopt] [--json] [--remote URL]"
    "make ws/NAME from change N or main's head. --from carries WS's edits over; --reuse takes unchanged files from WS; --view is read-only and needs --base head; --adopt takes a name the store already knows",
  entry "workspace status" "NAME [--json] [--remote URL]" "list the files you added, changed or removed",
  entry "workspace rm" "NAME [--discard-unlanded] [--json] [--remote URL]" "delete ws/NAME; refused while it holds edits that have not landed",
  { words := ["workspace", "list"], usage := Disk.listUsage, does := "the workspaces here (or on the server) and when each was last used" },
  { words := ["workspace", "gc"], usage := Disk.gcUsage, does := "delete workspaces that are idle and hold no unlanded edits" },
  entry "diff" "[NAME] [--json] [--remote URL]" "your edits against the workspace's base; NAME may be left out inside ws/NAME",
  entry "land" "[--agent A] [--intent TEXT] [--read PATH]... [--json] [--remote URL] NAME"
    "put the workspace's edits on main. Exit 0: clean, done. Exit 3: stale or conflicted, and the report says what to do",
  entry "refresh" "NAME [--json] [--remote URL]" "move the workspace onto main, keeping your edits",
  entry "resolve" "ID... --workspace NAME [--intent TEXT] [--read PATH]... [--json] [--remote URL]"
    "settle the flags ID (L12, F7) with the workspace's files. Exit 5: something you named is still open",
  entry "conflicts" "[--all] [--json] [--remote URL]" "open files and stale reviews. --all includes resolved items and full intents. A successful listing exits 0",
  entry "log" "[-n N] [--json] [--remote URL]" "the newest N changes (20 without -n)",
  entry "show" "N|PATH [--json] [--remote URL]" "a change (N, needs a remote) or a file on main (PATH). In a local store also: mochi show [--at N] [PATH]",
  entry "history" "PATH [--json] --remote URL" "the changes that wrote PATH",
  entry "blame" "PATH [--json] --remote URL" "the change behind each line of PATH",
  entry "search" "WORDS... [--remote URL]" "find WORDS in main's files",
  entry "obligations" "[--json] [--remote URL]" "the proof obligations open on main",
  entry "claim" "O --workspace NAME [--json] [--remote URL]" "take obligation O",
  entry "release" "O --workspace NAME [--json] [--remote URL]" "give obligation O back",
  { words := ["conflict"], usage := Mochi.Coord.usage, does := "share out the work of settling conflicts" },
  { words := ["next"], usage := NextAction.usage },
  entry "build" "[OPTIONS] [TARGET ...]" "build the current Lake package through Mochi",
  { words := ["build-cache"], usage := BuildCache.usage, does := "fetch or store a Lean package's build outputs" },
  { words := ["toolchain"], usage := Toolchains.usage },
  entry "status" "" "the disk space workspaces and caches use",
  entry "clone" "[--head|--checkpoint|--full] URL [DIR]" "copy a store",
  entry "pull" "[URL]" "bring a clone up to date",
  entry "fetch-history" "" "add the history to a checkpoint clone",
  { words := ["mirror"], usage := Mochi.Disk.mirrorUsage },
  { words := ["forge"], usage := Mochi.Forge.Api.usage },
  entry "init" "" "make a store here",
  entry "snapshot" "[--on N] [--agent A] [--intent TEXT] [--read PATH]... DIR" "record DIR as a change",
  entry "merge" "N" "merge change N into main",
  entry "merge-heads" "[--agent A] [--intent TEXT]" "join main's heads",
  entry "recover" "" "finish or undo an interrupted write",
  { words := ["upgrade"], usage := Upgrade.usage },
  entry "version" "[--build]" "the protocol version, or this client's build"]

def Entry.text (e : Entry) : String :=
  e.usage ++ (if e.does.isEmpty then "" else s!"  {e.does}\n")

/-- The entries under `ws`: one command, or the family `workspace`. -/
def under (ws : List String) : List Entry := entries.filter (ws.isPrefixOf ·.words)

def overviewOf (commands : List Entry) : String :=
  "usage: mochi COMMAND ...   (mochi COMMAND --help says what it does)\n" ++
  String.join (commands.map fun e => (e.usage.drop 7).toString) ++
  "install client: curl -fsSL https://mochi.kirancodes.me/dl/install.sh | sh\n"

def overview : String := overviewOf entries

/-- The command help is asked for: `help LAND`, or `--help` straight after the command.
Anywhere later it may be an option's value (`land --intent --help NAME`). -/
def asked : List String → Option (List String)
  | "help" :: ws => some ws
  | args =>
    let ws := args.takeWhile fun a => a != "--help" && a != "-h"
    if ws.length < args.length && !(under ws).isEmpty then some ws else none

/-- What to print for arguments that did not parse. -/
def forArgs (args : List String) : String :=
  let known := ((entries.filter (·.words.isPrefixOf args)).map (·.text)) ++
    (match args with | w :: _ => (under [w]).map (·.text) | [] => [])
  match known with
  | t :: ts => if (entries.any (·.words.isPrefixOf args)) then t else String.join (t :: ts)
  | [] => (match args with | w :: _ => s!"error: no command {w}\n" | [] => "") ++ overview

def answer (ws : List String) : IO UInt32 := do
  let active ← Build.enabled
  if active && ws.head? == some "build-cache" then
    (← IO.getStderr).putStrLn "error: use mochi build"
    return 2
  if ws.isEmpty then
    let hidden := if active then "build-cache" else "build"
    (← IO.getStdout).putStr (overviewOf (entries.filter fun e => e.words.head? != some hidden))
    return 0
  let es := under ws
  if es.isEmpty then (← IO.getStderr).putStr (forArgs ws); return 2
  (← IO.getStdout).putStr (String.join (es.map (·.text))); return 0

#guard entries.all fun e => e.usage.startsWith "usage: mochi " && e.usage.endsWith "\n"
#guard asked ["land", "--help"] == some ["land"]
#guard asked ["workspace", "-h"] == some ["workspace"]
#guard asked ["--help"] == some []
#guard asked ["land", "--intent", "--help", "w"] == none
#guard asked ["land", "w"] == none
#guard (forArgs ["log", "-n", "x"]).startsWith "usage: mochi log [-n N]"
#guard (forArgs ["commit"]).startsWith "error: no command commit\n"

end Mochi.Shell.Help
