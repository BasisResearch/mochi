import Mochi.Git.Mogi

/-!
# Profiling the history import (development only, not shipped)

`mogiprof GIT-DIR [N]`: imports the first-parent history (last N commits)
window by window, like `mogi import --mochi`, and adds up the time of each
phase per commit: resolving the commit, building the workspace, `wfB`, the
fast snapshot (`FView.snapshot`), and the rest of `doSnapshot` (encoding,
hashing, submit, land). Prints totals and the slowest commits.
-/

open Mochi.Git Mochi.Git.Mogi Mochi.Impl Mochi.Impl.Cli

def gitText (dir : String) (args : List String) : IO String := do
  let out ← IO.Process.output { cmd := "git", args := (["-C", dir] ++ args).toArray }
  pure out.stdout

def gitBatchCommits (dir : String) (commits : List String) : IO ByteArray := do
  let script := "d=\"$1\"; shift; git -C \"$d\" rev-list --objects --no-object-names --no-walk \"$@\" | git -C \"$d\" cat-file --batch"
  let child ← IO.Process.spawn
    { cmd := "sh", args := (["-c", script, "sh", dir] ++ commits).toArray, stdout := .piped }
  let out ← child.stdout.readBinToEnd
  let _ ← child.wait
  pure out

/-- Force a value and time it (the `IO` boundary keeps the compiler from moving it). -/
@[noinline] def timed {α : Type} (x : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let t ← IO.monoNanosNow
  let r := x ()
  let n := force r
  if n == 123456789 then IO.print ""
  pure (r, (← IO.monoNanosNow) - t)

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  let limit := (args.getD 1 "").toNat?
  let format ← gitText dir ["rev-parse", "--show-object-format"]
  let head ← gitText dir ["rev-parse", "HEAD"]
  let revs ← gitText dir ["rev-list", "--first-parent", "--reverse", head.trimAscii.toString]
  let some H := HashFn.ofFormat format.trimAscii.toString | IO.println "bad format"
  let .ok ws := planWindows { dir := dir, limit := limit, window := 256 } revs | IO.println "bad revs"
  let mut st : Fast.FState := default
  let mut tot : Array Nat := #[0, 0, 0, 0, 0, 0]
  let mut worst : Array (Nat × String) := #[]
  let mut ncommits := 0
  let detail := (args.getD 2 "") == "detail"
  let mut det : Array Nat := #[0, 0, 0]
  let tbatch0 ← IO.monoNanosNow
  let mut tbatch := 0
  for w in ws do
    let t0 ← IO.monoNanosNow
    let batch ← gitBatchCommits dir (windowArgs w)
    let (store, tstore) ← timed (fun _ => ofBatch H batch) (·.size)
    tbatch := tbatch + ((← IO.monoNanosNow) - t0) - tstore
    tot := tot.modify 0 (· + tstore)
    let mut cache : Cache := {}
    for c in w do
      let (r, t1) ← timed (fun _ => readCommit H store.fetch cache c) fun r => match r with
        | .ok (_, es, _) => es.length | .error _ => 0
      let .ok (hd, es, cache') := r | IO.println s!"{hexString c}: cannot read"; return
      cache := cache'
      let (W, t2) ← timed (fun _ => mkWorkspace (entriesFiles [] es)) (·.length)
      let (ok, t3) ← timed (fun _ => wfB W) fun b => if b then 1 else 0
      if !ok then IO.println s!"{hexString c}: not wf"; return
      let v := st.headView
      if detail then
        let tops := (v.get Mochi.Impl.treePath).treeOps.toList
        let files : List (Mochi.Tree.Inode × List String) := match Mochi.Impl.TreeK.flatten ⟨tops⟩ with
          | none => []
          | some t => Mochi.Impl.liveFiles tops t
        let (fl, ta) ← timed (fun _ => files.map fun (f, p) => (p, v.fileLines f))
          (fun l => l.foldl (fun n x => n + (x.2.map (·.length)).getD 0) 0)
        let (sl, tb) ← timed (fun _ => W.map fun (p, b) => (p, Mochi.Impl.splitLines b)) (fun l => l.foldl (fun n x => n + x.2.length) 0)
        let (_, tc) ← timed (fun _ => fl.filterMap fun (p, old) => match old, sl.lookup p with
            | some o, some nw => some (Mochi.Impl.Fast.diffLinesF o nw 0).1.size
            | _, _ => none) (fun l => l.foldl (· + ·) 0)
        det := ((det.modify 0 (· + ta)).modify 1 (· + tb)).modify 2 (· + tc)
      let (o, t4) ← timed (fun _ => v.snapshot W st.nextChange st.frontier ⟨"a", "b"⟩ st.nextId [])
        (·.edits.length)
      let (r2, t5) ← timed (fun _ => st.doSnapshot W none "a" "b" []) fun r => match r with
        | .ok (s, _) => s.main.size | .error _ => 0
      let .ok (st', _) := r2 | IO.println s!"{hexString c}: snapshot failed"; return
      st := st'
      tot := (((tot.modify 1 (· + t1)).modify 2 (· + t2)).modify 3 (· + t3)).modify 4 (· + t4)
      tot := tot.modify 5 (· + (t5 - t4))
      ncommits := ncommits + 1
      worst := (worst.push (t1 + t2 + t3 + t5, s!"{hexString c} ({W.length} files, {o.edits.length} edits)"))
      if ncommits % 100 == 0 then
        IO.println s!"{ncommits} commits, {((← IO.monoNanosNow) - tbatch0) / 1000000000} s"
  let ms := fun (n : Nat) => n / 1000000
  IO.println s!"commits {ncommits}; git batch (outside the core) {ms tbatch} ms"
  IO.println s!"verified store (ofBatch) {ms tot[0]!} ms"
  IO.println s!"readCommit (decode + resolveMemo) {ms tot[1]!} ms"
  IO.println s!"workspace (entriesFiles + mkWorkspace) {ms tot[2]!} ms"
  IO.println s!"wfB {ms tot[3]!} ms"
  IO.println s!"FView.snapshot {ms tot[4]!} ms"
  IO.println s!"rest of doSnapshot (snapshot again + encode + hash + submit + land) {ms tot[5]!} ms"
  if detail then
    IO.println s!"  inside: fileLines of every live file {ms det[0]!} ms, splitLines of the workspace {ms det[1]!} ms, diff of every file {ms det[2]!} ms"
  let w := (worst.qsort (fun a b => a.1 > b.1)).toList.take 5
  for (t, s) in w do IO.println s!"  slow: {ms t} ms {s}"
