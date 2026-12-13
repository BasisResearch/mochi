import Mochi.Impl.Fast.LoadB
import Mochi.Foot.After

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def status : IO Unit := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if ["VmRSS:", "VmHWM:", "RssAnon:", "RssFile:"].any (fun p : String => line.startsWith p) then
      IO.println line

def main (args : List String) : IO Unit := do
  let mode :: dir :: rest := args | throw (IO.userError "usage: boottrace load|small|valid|prefix SOURCE [NEW_OUTPUT]")
  let ob ← IO.FS.readBinFile (System.FilePath.mk dir / ".mochi/objects")
  let lb ← IO.FS.readBinFile (System.FilePath.mk dir / ".mochi/log")
  IO.println s!"objects_bytes={ob.size} log_bytes={lb.size}"
  let t0 ← IO.monoMsNow
  match mode with
  | "small" =>
    let result ← IO.wait (Task.spawn (prio := .dedicated) fun _ => Mochi.Foot.bootScan ob lb)
    let .ok s := result | throw (IO.userError "small scan failed")
    let hold ← IO.mkRef s
    IO.println s!"small_scan_ms={(← IO.monoMsNow) - t0}"
    status
    let s ← hold.get
    IO.println s!"scan_only=true objects={s.storeOrder.size} main={s.main.size} nextChange={s.nextChange}"
  | "load" =>
    let result ← IO.wait (Task.spawn (prio := .dedicated) fun _ => FState.loadB ob lb)
    let .ok st := result | throw (IO.userError "load failed")
    IO.println s!"load_ms={(← IO.monoMsNow) - t0}"
    let hold ← IO.mkRef st
    status
    let st ← hold.get
    IO.println s!"objects={st.storeOrder.size} main={st.main.size} tree_ops={(st.headView.get treePath).treeOps.size}"
    let cells : Nat := st.treeOps.fold (fun n _ tops =>
      tops.foldl (fun (n : Nat) op => n + op.past.length) n) 0
    IO.println s!"expanded_tree_past_cells={cells} env_ops={st.env.ops.size} texts={st.texts.size}"
    for (id,tops) in st.treeOps.toList do
      let n : Nat := tops.foldl (fun (n : Nat) op => n + op.past.length) 0
      if n > 1000000 then IO.println s!"tree_change={id} ops={tops.size} past_cells={n}"
  | "valid" =>
    let ok ← IO.wait (Task.spawn (prio := .dedicated) fun _ => validB ob && validB lb)
    IO.println s!"valid={ok} ms={(← IO.monoMsNow) - t0}"
    status
  | "prefix" =>
    let [out] := rest | throw (IO.userError "prefix needs new output directory")
    let dst := System.FilePath.mk out
    if ← dst.pathExists then throw (IO.userError "output exists")
    let wanted := [690,704,707,727]
    let mut ends : List (Nat × Nat) := []
    let mut pos := 0
    let mut prev := 0
    while pos < ob.size do
      let some (p, next) := unframeB ob pos | throw (IO.userError "bad object frame")
      let some (id, _) := BCodec.decNatB p 0 | throw (IO.userError "bad object id")
      unless id > prev do throw (IO.userError "object ids not monotone")
      if id ≥ 680 then IO.println s!"object={id} payload_bytes={p.size} prefix_end={next}"
      if wanted.contains id then ends := (id,next)::ends
      prev := id
      pos := next
    let mut lpos := 0
    while lpos < lb.size do
      let some (p,next) := unframeB lb lpos | throw (IO.userError "bad log frame")
      let some rec := (Record.codec Codec.bytes).decode p.toList | throw (IO.userError "bad log record")
      if let .land id := rec then
        if wanted.contains id then
          let some oend := ends.lookup id | throw (IO.userError "land missing object")
          let d := dst / toString id / ".mochi"
          IO.FS.createDirAll d
          IO.FS.writeBinFile (d / "objects") (ob.extract 0 oend)
          IO.FS.writeBinFile (d / "log") (lb.extract 0 next)
          IO.println s!"prefix={id} objects={oend} log={next}"
      lpos := next
    IO.println s!"prefix_ms={(← IO.monoMsNow)-t0}"
  | _ => throw (IO.userError "unknown mode")
