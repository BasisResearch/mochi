import Mochi.Impl.Agent.Cli
import Mochi.Impl.Fast.LoadB
import Mochi.Foot.LandRead
import Mochi.Foot.ReplyRead

/-! Native differential check of the actual path-cache helpers. No store writes.
`fixtures` covers duplicate/missing/empty paths. STORE COUNT old|new OUTPUT writes
encoded path results for byte comparison; STORE COUNT stream OUTPUT compares the
head view and its landed change view while releasing each rendered file. -/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def rss : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  return " ".intercalate ((s.splitOn "\n").filter fun l => l.startsWith "VmHWM:" || l.startsWith "VmRSS:")

def main (args : List String) : IO UInt32 := do
  if args == ["fixtures"] then
    let fs := Thunk.pure [(1, ["dup"]), (2, ["dup"]), (3, ["ok"]), (4, ["ok"]),
      (5, ["empty"]), (6, [".mochi", "visible-to-fileAt"])]
    let c : FileCache := ⟨fs, PathCache.contents fs (fun f =>
      if f == 1 then none else if f == 5 then some [] else some [[UInt8.ofNat f]])⟩
    let qs := [[], ["missing"], ["dup"], ["ok"], ["ok"], ["empty"], [".mochi", "visible-to-fileAt"]]
    let expected : List (Option (List Bytes)) := [none, none, none, some [[3]], some [[3]], some [], some [[6]]]
    if qs.map c.lookup != expected then throw (IO.userError "first-wins cache fixtures differ")
    let empty : FileCache := ⟨Thunk.pure [], PathCache.contents (Thunk.pure []) (fun _ => some [])⟩
    if (empty.lookup ["missing"]).isSome then throw (IO.userError "empty cache found a path")
    IO.println "PASS duplicate-first-none, duplicate-first-some, missing, empty file, empty index, hidden path, repeated queries"
    return 0
  if args.length != 4 || !(args[2]! == "old" || args[2]! == "new" || args[2]! == "stream" || args[2]! == "check") then
    throw (IO.userError "usage: pathcachecheck fixtures | STORE COUNT old|new|stream|check OUTPUT")
  let dir := args[0]!
  let count := args[1]!.toNat!
  let fast := args[2]! == "new"
  let started ← IO.monoMsNow
  let o ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let l ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let st ← match FState.loadB o l with
    | .error e => throw (IO.userError e)
    | .ok st => pure st
  IO.println s!"load_ms={(← IO.monoMsNow) - started} main={st.main.size} {(← rss)}"
  let v := st.headView
  let ps := (((fileCache v).paths.get.filter fun (_, p) => !p.contains ".mochi").map (·.2)).take count
  IO.println s!"paths={ps.length} mode={args[2]!}"
  (← IO.getStdout).flush
  let t ← IO.monoMsNow
  let c := fileCache v
  if args[2]! == "check" then
    let R := Mochi.Foot.Rd.ofState st
    let reply := Mochi.Foot.ReplyRd.lazyCache (Thunk.mk fun _ => Mochi.Foot.ReplyRd.view R none)
    let read := Mochi.Foot.readCache R R.head
    let result := ps.foldl (fun n p =>
      let a := fileAt v p
      let b := c.lookup p
      n + if a == b && a == reply.lookup p && a == read.lookup p then 0 else 1) 0
    IO.FS.writeFile args[3]! s!"mismatches {result}\n"
    IO.println s!"check_ms={(← IO.monoMsNow) - t} mismatches={result} {(← rss)}"
    return if result == 0 then 0 else 1
  if args[2]! == "stream" then
    let h := st.frontier.headD 0
    let other := fileCache (st.changeView h)
    let result := ps.foldl (fun n p =>
      let a := c.lookup p
      let b := other.lookup p
      (n.1 + if a == b then 0 else 1,
       n.2 + ((a.getD []).foldl (fun total bs => total + bs.length) 0))) (0, 0)
    IO.FS.writeFile args[3]! s!"mismatches {result.1}, bytes {result.2}\n"
    IO.println s!"stream_ms={(← IO.monoMsNow) - t} mismatches={result.1} bytes={result.2} {(← rss)}"
    return if result.1 == 0 then 0 else 1
  let results := ps.map fun p => (p, if fast then c.lookup p else fileAt v p)
  let enc := Codec.list (Codec.prod (Codec.list Codec.string) (Codec.option (Codec.list Codec.bytes)))
  let result := (enc.enc results).toByteArray
  IO.FS.writeBinFile args[3]! result
  IO.println s!"query_ms={(← IO.monoMsNow) - t} bytes={result.size} {(← rss)}"
  return 0
