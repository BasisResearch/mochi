import Mochi.Remote.CkptServe
import Mochi.Remote.CkptStream
import Mochi.Impl.Fast.LoadB

/-! C27-R-clone-ckpt: the checkpoint a clone receives, sized and timed on a store.

Diagnostic only, not part of either executable. Every size is read off a forced
`ByteArray`, and the clock is read AFTER forcing: a term bound in a `let` is a
thunk, so timing it before it is consumed reports 0 ms whatever it costs.

Usage: ckptprof DIR  (DIR holding .mochi/objects and .mochi/log)
-/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote.CkptClone

/-- Peak resident set, as the kernel has it. -/
def peakKB : IO String := do
  unless ← System.FilePath.pathExists "/proc/self/status" do return "unavailable"
  let s ← IO.FS.readFile "/proc/self/status"
  let l := (s.splitOn "\n").find? (·.startsWith "VmHWM")
  return ((l.getD "VmHWM: ?").splitOn ":").getLast!.trimAscii.toString

/-- Time a `ByteArray`, forced *inside* the clocked region. `IO.lazyPure` is what
makes that certain: a pure `let` is strict but the compiler may still hoist it out
of the `do` block, and then the reading is 0 ms whatever the term costs (the third
trap on this item). -/
def sized (name : String) (f : Unit → ByteArray) : IO Nat := do
  let t ← IO.monoMsNow
  let arr ← IO.lazyPure f
  let n ← IO.lazyPure fun _ => arr.size
  let d := (← IO.monoMsNow) - t
  IO.println s!"{name}: {n} bytes, {d} ms"
  (← IO.getStdout).flush
  return n

/-- The client's side: decode a received checkpoint, rebuild it, and check the
commitment. This is what `clone --checkpoint` pays on top of the transfer. -/
def decodeMode (file : String) : IO Unit := do
  let body ← IO.FS.readBinFile file
  IO.println s!"received: {body.size} bytes"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let some (claimed, b) ← IO.lazyPure fun _ => bodyB.decode body
    | throw (IO.userError "the body does not decode")
  let counts ← IO.lazyPure fun _ => (b.docs.length, b.texts.length, b.hashes.length, b.tree.length)
  IO.println s!"decode: {(← IO.monoMsNow)-t0} ms docs={counts.1} texts={counts.2.1} hashes={counts.2.2.1} tree={counts.2.2.2}"
  (← IO.getStdout).flush
  IO.println s!"peak rss after decode (spines only -- `decode` forces to WHNF, so each
  text's own bytes are still unread): {← peakKB}"
  (← IO.getStdout).flush
  let t2 ← IO.monoMsNow
  let bytes ← IO.lazyPure fun _ =>
    b.texts.foldl (fun n x => n + (x.2.getD ByteArray.empty).toList.length) 0
      + b.docs.foldl (fun n x => n + (x.2.getD []).length) 0
  IO.println s!"materialise every text as a list and every doc: {(← IO.monoMsNow)-t2} ms ({bytes} line bytes + ids)"
  IO.println s!"peak rss materialised: {← peakKB}"
  (← IO.getStdout).flush
  let t1 ← IO.monoMsNow
  let ck ← IO.lazyPure fun _ => toCkpt b
  let acc ← IO.lazyPure fun _ => (acceptCkpt ck claimed).isOk
  IO.println s!"accept (recompute the commitment): {(← IO.monoMsNow)-t1} ms accepted={acc}"
  IO.println s!"peak rss: {← peakKB}"

/-- Time one phase, forced inside the clocked region. -/
def phase {α : Type} (name : String) (f : Unit → α) (size : α → Nat) : IO α := do
  let t ← IO.monoMsNow
  let a ← IO.lazyPure f
  let n ← IO.lazyPure fun _ => size a
  IO.println s!"{name}: {(← IO.monoMsNow)-t} ms ({n})"
  (← IO.getStdout).flush
  return a

/-- The server's reply, phase by phase: which term of `ckptBOf` costs what. Each
phase is built from `st` alone, so no phase is paid before its clock starts and
none is shared with another (the compiler shares a repeated expression with the
`let` it came from; that is why each one is written out). -/
def phasesMode (dir : String) : IO Unit := do
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  IO.println s!"store: objects={ob.size} log={lb.size}"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let st ← match FState.loadB ob lb with
    | Except.ok st => pure st
    | Except.error e => throw (IO.userError e)
  let _ ← IO.lazyPure fun _ => st.changes.size
  IO.println s!"load: {(← IO.monoMsNow)-t0} ms changes={st.changes.size} texts={st.texts.size} headKeys={st.head.size}"
  (← IO.getStdout).flush
  let _ ← phase "  tree" (fun _ => (st.head.get treePath).treeOps.toList) List.length
  let _ ← phase "  docs (flatten every head key)"
    (fun _ => tab st.head.keys fun p => FL.flatten st.env (st.head.get p).asLines) List.length
  let _ ← phase "  texts, whole table (pre-B1 shape)"
    (fun _ => tab st.texts.keys fun x => st.texts[x]?) List.length
  let _ ← phase "  ckptTextIds (B1: main's line ids, flatten + dedup)"
    (fun _ => ckptTextIds st) List.length
  let _ ← phase "  texts, main's only (B1: what a checkpoint now ships)"
    (fun _ => Mochi.Remote.CkptClone.textsOf st) List.length
  let _ ← phase "  hashes, as landed: objHash (cobjC.enc o) per change"
    (fun _ => tab st.changes.keys fun i => (st.changes[i]?).map fun o => objHash (cobjC.enc o))
    List.length
  let _ ← phase "  hashes, through the array codec: objHashB (cobjB.enc o)"
    (fun _ => tab st.changes.keys fun i => (st.changes[i]?).map fun o =>
      objHashB (cobjB.enc o (ByteArray.emptyWithCapacity 4096)))
    List.length
  let _ ← phase "  commitment, as landed (contentHash: hashes the history again)"
    (fun _ => contentHash (checkpointOf st)) List.length
  let _ ← phase "whole reply body, as landed (ckptBody)" (fun _ => ckptBody st) ByteArray.size
  let _ ← phase "whole reply body, hashed once (ckptBodyF)" (fun _ => ckptBodyF st) ByteArray.size
  let parts ← phase "  the kept parts (Parts.of: hashes + docs)"
    (fun _ => Parts.of st) (fun p => p.hashes.length + p.docs.length)
  -- Option B's size: the texts MAIN uses, rather than the whole table. Main's line ids
  -- are the ids in the docs the checkpoint carries; a line belongs to one key, so they
  -- need no deduplication, and `tab` takes the first entry for a repeated key anyway.
  let mainIds ← IO.lazyPure fun _ => (docsF st).flatMap fun q => (q.2).getD []
  IO.println s!"  main's line ids: {mainIds.length} of {st.texts.size} texts in the store"
  (← IO.getStdout).flush
  let mainTexts ← IO.lazyPure fun _ => tab mainIds fun x => st.texts[x]?
  let nMain ← sized "  texts main uses (encoded)" fun _ =>
    (BCodec.list textB).enc mainTexts (ByteArray.emptyWithCapacity 16)
  let nAll ← sized "  texts, whole table (encoded)" fun _ =>
    (BCodec.list textB).enc (tab st.texts.keys fun x => st.texts[x]?) (ByteArray.emptyWithCapacity 16)
  IO.println s!"  so option B replaces {nAll} text bytes with {nMain} ({nAll - nMain} saved)"
  (← IO.getStdout).flush
  let _ ← phase "whole reply body from kept parts (ckptBodyOn)"
    (fun _ => ckptBodyOn st (toOpt parts.hashes) parts.docs) ByteArray.size
  let _ ← phase "whole reply body from kept parts, again (a second clone)"
    (fun _ => ckptBodyOn st (toOpt parts.hashes) parts.docs) ByteArray.size
  let _ ← phase "  extending the kept hashes with nothing new"
    (fun _ => hashesExt st parts.hashes) List.length
  -- what a landing actually costs the kept hashes: one change the list does not answer
  -- for. Dropping the newest id and extending is that, exactly.
  let newest := st.storeOrder.toList.getLast?.getD 0
  let dropped ← IO.lazyPure fun _ => parts.hashes.filter fun q => q.1 != newest
  let _ ← phase s!"  extending after one landing (change {newest} missing from the kept list)"
    (fun _ => hashesExt st dropped) List.length
  let _ ← phase "the reply after one landing, docs REBUILT (extend + docsF + encode)"
    (fun _ => ckptBodyOn st (toOpt (hashesExt st dropped)) (docsF st)) ByteArray.size
  -- what the daemon does now: the landing wrote one key, so only that key is re-flattened
  let wrote ← IO.lazyPure fun _ => (st.head.keys.filter fun p => p != treePath).take 1
  let kept ← IO.lazyPure fun _ => docsF st
  let _ ← phase "  docs EXTENDED by one written key (docsExt)"
    (fun _ => (BCodec.list docB).enc (docsExt st kept wrote) (ByteArray.emptyWithCapacity 16))
    ByteArray.size
  let _ ← phase "the reply after one landing, docs EXTENDED (extend + docsExt + encode)"
    (fun _ => ckptBodyOn st (toOpt (hashesExt st dropped)) (docsExt st kept wrote)) ByteArray.size
  -- where does the after-landing reply actually spend its time? One variant per hypothesis,
  -- each forced, rather than attributing from the phase table (which is what misled me).
  let hsKept ← IO.lazyPure fun _ => toOpt parts.hashes
  let hsExt ← IO.lazyPure fun _ => toOpt (hashesExt st dropped)
  let _ ← phase "  commitment from the KEPT hashes"
    (fun _ => (BCodec.bytes).enc (contentHashB (toCkpt (ckptBOn st hsKept kept)))
      (ByteArray.emptyWithCapacity 16)) ByteArray.size
  let _ ← phase "  commitment from the EXTENDED hashes"
    (fun _ => (BCodec.bytes).enc (contentHashB (toCkpt (ckptBOn st hsExt kept)))
      (ByteArray.emptyWithCapacity 16)) ByteArray.size
  let _ ← phase "  reply with KEPT hashes and KEPT docs (the warm pair, again)"
    (fun _ => ckptBodyOn st hsKept kept) ByteArray.size
  let _ ← phase "  reply with EXTENDED hashes and KEPT docs"
    (fun _ => ckptBodyOn st hsExt kept) ByteArray.size
  IO.println s!"peak rss: {← peakKB}"

/-- Replay a kept `.mochi/ckpt` stream the way the client reads it -- frame by frame off
the array, never as a list -- reporting the peak after each stage, so the client's
remaining peak is attributed rather than guessed. (Reading the whole stream as a `List
UInt8` to unframe it costs 3.1 GB on a 72 MB stream; the client does not do that, and
neither does this.) -/
def streamMode (file : String) : IO Unit := do
  let arr ← IO.FS.readBinFile file
  IO.println s!"kept stream: {arr.size} bytes; peak after reading it: {← peakKB}"
  (← IO.getStdout).flush
  let mut i : Nat := 0
  let mut k : Nat := 0
  let mut hdr : Option Hdr := none
  let mut tr : List Tree.Op := []
  let mut ds : List (Path × Option Lines.Doc) := []
  let mut want : Std.HashSet Nat := ∅
  let mut keep : List (Nat × Option ByteArray) := []
  while i < arr.size do
    match Mochi.Impl.BCodec.barr.dec arr i with
    | none => break
    | some (p, j) =>
      i := j
      if k == 0 then
        hdr := hdrB.decode p
        IO.println s!"header: peak {← peakKB}"
      else if k == 1 then
        tr := (treeB.decode p).getD []
        IO.println s!"tree decoded ({tr.length} ops): peak {← peakKB}"
      else if k == 2 then
        ds := (docsB.decode p).getD []
        want := ds.foldl (fun w q => (q.2.getD []).foldl (fun (w : Std.HashSet Nat) x => w.insert x) w) ∅
        IO.println s!"docs decoded ({ds.length} keys, {want.size} line ids): peak {← peakKB}"
      else
        keep := ((chunkB.decode p).getD []).filter (fun t => want.contains t.1) ++ keep
      k := k + 1
    (← IO.getStdout).flush
  IO.println s!"all {k} frames read, {keep.length} texts kept: peak {← peakKB}"
  (← IO.getStdout).flush
  let some h := hdr | throw (IO.userError "no header")
  let b : CkptB := ⟨h.order, h.main, tr, ds, keep, h.hashes⟩
  let bytes ← IO.lazyPure fun _ =>
    (ckptFilesM b).foldl (fun n x => n + (x.2.getD ByteArray.empty).size) 0
  IO.println s!"files built ({bytes} bytes): peak {← peakKB}"

/-- ONE variant, in its own process: load the store, build the inputs the variant needs
BEFORE the clock, time exactly one expression, print, exit. Nothing is shared with another
variant, because no other variant exists in this process -- which is the only way a
differential between variants that share work can be trusted (trap 3 on this item: an
in-process phase reads as free or as full price depending on what ran before it). -/
def oneMode (which dir : String) : IO Unit := do
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let st ← match FState.loadB ob lb with
    | Except.ok st => pure st
    | Except.error e => throw (IO.userError e)
  let _ ← IO.lazyPure fun _ => st.changes.size
  -- the inputs, all before the clock
  let p ← IO.lazyPure fun _ => Parts.of st
  let _ ← IO.lazyPure fun _ => p.hashes.length + p.docs.length
  let newest := st.storeOrder.toList.getLast?.getD 0
  let dropped ← IO.lazyPure fun _ => p.hashes.filter fun q => q.1 != newest
  let _ ← IO.lazyPure fun _ => dropped.length
  let stale : Parts := ⟨p.n, p.m, dropped, p.docs⟩
  let wrote ← IO.lazyPure fun _ => (st.head.keys.filter fun q => q != treePath).take 1
  let _ ← IO.lazyPure fun _ => wrote.length
  let t ← IO.monoMsNow
  let n ← IO.lazyPure fun _ =>
    match which with
    | "warm" => (ckptBodyOn st (toOpt p.hashes) p.docs).size
    | "after-ext" =>
      let q := stale.extendOn st wrote
      (ckptBodyOn st (toOpt q.hashes) q.docs).size
    | "after-reb" =>
      let q := stale.extend st
      (ckptBodyOn st (toOpt q.hashes) q.docs).size
    | "hashesext" => (hashesExt st dropped).length
    | "docsf" => (docsF st).length
    | "docsext" => (docsExt st p.docs wrote).length
    | "commit" => (contentHashB (toCkpt (ckptBOn st (toOpt p.hashes) p.docs))).length
    | _ => 0
  IO.println s!"{which} {(← IO.monoMsNow) - t} ms ({n})"

def main (args : List String) : IO Unit := do
  if let ["--decode", f] := args then return ← decodeMode f
  if let ["--one", w, d] := args then return ← oneMode w d
  if let ["--stream", f] := args then return ← streamMode f
  if let ["--phases", d] := args then return ← phasesMode d
  let dir := args.headD "."
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  IO.println s!"store: objects={ob.size} log={lb.size}"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let st ← match FState.loadB ob lb with
    | Except.ok st => pure st
    | Except.error e => throw (IO.userError e)
  let nc := st.changes.size
  IO.println s!"load: {(← IO.monoMsNow)-t0} ms changes={nc} texts={st.texts.size} headKeys={st.head.size} main={st.main.size} order={st.storeOrder.size}"
  (← IO.getStdout).flush
  let t1 ← IO.monoMsNow
  let b ← IO.lazyPure fun _ => ckptBOf st
  let counts ← IO.lazyPure fun _ => (b.docs.length, b.texts.length, b.hashes.length, b.tree.length)
  IO.println s!"ckptBOf: {(← IO.monoMsNow)-t1} ms docs={counts.1} texts={counts.2.1} hashes={counts.2.2.1} tree={counts.2.2.2}"
  (← IO.getStdout).flush
  let e (n : Nat) := ByteArray.emptyWithCapacity n
  let _ ← sized "  order" fun _ => (BCodec.list BCodec.nat).enc b.order (e 16)
  let _ ← sized "  main" fun _ => (BCodec.list BCodec.nat).enc b.main (e 16)
  let _ ← sized "  tree" fun _ => (BCodec.list Mochi.Remote.HeadCk.topB).enc b.tree (e 16)
  let _ ← sized "  docs" fun _ => (BCodec.list docB).enc b.docs (e 16)
  let _ ← sized "  texts" fun _ => (BCodec.list textB).enc b.texts (e 16)
  let _ ← sized "  hashes" fun _ => (BCodec.list hashB).enc b.hashes (e 16)
  let total ← sized "ckptBody (whole reply body)" fun _ => ckptBody st
  IO.println s!"ratio: objects/checkpoint = {ob.size * 100 / total}%  (over 100% means the checkpoint is smaller)"
  IO.println s!"peak rss: {← peakKB}"
  if let [_, out] := args then
    IO.FS.writeBinFile out (ckptBody st)
    IO.println s!"wrote {out}"
