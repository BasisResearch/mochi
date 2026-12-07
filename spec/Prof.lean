import Mochi.Impl.Fast.Ckpt
open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli
def time {α} (n : String) (x : Unit → IO α) : IO α := do
  let t ← IO.monoMsNow
  let r ← x ()
  IO.println s!"{n}: {(← IO.monoMsNow) - t} ms"
  return r
def main1 (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  let ob ← time "read objs" fun _ => do return (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let lb ← time "read log" fun _ => do return (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let fr ← time "readFrames" fun _ => do let r := readFrames ob; IO.println r.1.length; return r
  let os ← time "put objs" fun _ => do
    let r := fr.1.foldlM (fun s b => (ObjStore.put objHash b s).map (·.2)) ObjStore.empty
    IO.println r.isSome; return r.getD ObjStore.empty
  let rs ← time "records" fun _ => do let r := readRecords Codec.bytes lb; IO.println r.2; return r.1.getD []
  let o ← time "decode obj" fun _ => do
    let r := os.objs.map fun (_, b) => cobjC.decode b
    IO.println (r.map (·.isSome)); return r
  let st ← time "replay" fun _ => do
    match rs.foldlM FState.replay { (default : FState) with objs := os } with
    | .ok st => IO.println st.main.size; return st
    | .error e => throw (IO.userError e)
  let _ ← time "flatten head" fun _ => do
    let r := FL.flatten st.env (st.head.get (fileKey 1)).asLines
    IO.println (r.map (·.length)); return r
  let _ ← time "checkout" fun _ => do
    let r := st.headView.checkout
    IO.println (r.map (·.length)); return r

def main2 (dir : String) : IO Unit := do
  let ob := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let lb := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← time "load" fun _ => do
    match FState.load ob lb with
    | .ok st => IO.println st.main.size; return st
    | .error e => throw (IO.userError e)
  let content := (← IO.FS.readBinFile (dir ++ "/w/big.txt")).toList
  let W : Workspace := [(["big.txt"], content)]
  let v := st.headView
  let _ ← time "fileLines" fun _ => do IO.println ((v.fileLines 1).map (·.length)); return ()
  let old := (v.fileLines 1).getD []
  let newL := splitLines content
  let _ ← time "lcsPairs" fun _ => do IO.println (lcsPairs (old.map (·.2)) newL).length; return ()
  let _ ← time "diffLinesF" fun _ => do IO.println (diffLinesF old newL 99999999).1.size; return ()
  let _ ← time "frontier" fun _ => do IO.println st.frontier.length; return ()
  let o ← time "snapshot" fun _ => do
    let o := v.snapshot W st.nextChange st.frontier ⟨"a", "b"⟩ st.nextId []
    IO.println o.edits.length; return o
  let enc ← time "encode" fun _ => do let e := cobjC.enc o; IO.println e.length; return e
  let _ ← time "hash" fun _ => do IO.println (objHash enc).length; return ()
  let _ ← time "doSnapshot" fun _ => do
    match st.doSnapshot W none "a" "b" [] with
    | .ok (s, _) => IO.println s.main.size
    | .error e => IO.println e

def main3 (dir : String) : IO Unit := do
  let ob := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let fr := (readFrames ob).1
  let _ ← time "sha only" fun _ => do IO.println ((fr.map objHash).length); return ()
  let _ ← time "sha via ByteArray" fun _ => do IO.println ((fr.map fun b => (Hash.Sha256.sha256 b.toByteArray).toList.length).length); return ()
  let os ← time "put (list store)" fun _ => do
    let r := fr.foldlM (fun s b => (ObjStore.put objHash b s).map (·.2)) ObjStore.empty
    return r.getD ObjStore.empty
  let _ ← time "get all" fun _ => do IO.println ((os.objs.map fun (h, _) => (os.get h).isSome).length); return ()
  let _ ← time "decode all" fun _ => do IO.println ((os.objs.map fun (_, b) => (cobjC.decode b).isSome).length); return ()

def main4 (dir : String) : IO Unit := do
  let ob := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let lb := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let ck := (← IO.FS.readBinFile (dir ++ "/.mochi/head")).toList
  let st ← match FState.load ob lb with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  let k ← time "toCkpt" fun _ => do let k := st.toCkpt ob.length lb.length []; IO.println k.changes.length; return k
  let e ← time "ckptC.enc" fun _ => do let e := ckptC.enc k; IO.println e.length; return e
  let _ ← time "frame" fun _ => do IO.println (frame e).length; return ()
  let k2 ← time "readCkpt" fun _ => do let r := readCkpt ck; IO.println r.isSome; return r
  let _ ← time "toState" fun _ => do IO.println ((k2.bind (·.toState)).map (·.main.size)); return ()
  let _ ← time "loadC" fun _ => do
    match loadC ck lb none with
    | .ok st _ _ => IO.println st.main.size
    | _ => IO.println "not ok"

def mainLoop (dir : String) : IO Unit := do
  let ob := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let lb := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← match FState.load ob lb with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  for i in [0:40] do
    let e := ckptC.enc (st.toCkpt (ob.length + i) lb.length [])
    IO.println (frame e).length

def loadLoop (dir : String) : IO Unit := do
  let lb := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let ck := (← IO.FS.readBinFile (dir ++ "/.mochi/head")).toList
  for _ in [0:60] do
    match loadC ck lb none with
    | .ok st _ _ => IO.println st.main.size
    | .needObjects => IO.println "need"
    | .err e => IO.println e

def main (args : List String) : IO Unit := do
  if args.getD 1 "" == "loadloop" then loadLoop (args.getD 0 ".") else
  if args.getD 1 "" == "loop" then mainLoop (args.getD 0 ".") else
  if args.getD 1 "" == "ckpt" then main4 (args.getD 0 ".") else
  main1 args
  main2 (args.getD 0 ".")
  main3 (args.getD 0 ".")
