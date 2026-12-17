import Mochi.Shell.FlatBootStamp
import Mochi.Foot.PackedKeys
import Mochi.Foot.LandTextCache
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Disk Mochi.Foot

def mem (key : String) : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for line in s.splitOn "\n" do
    if line.startsWith key then
      return ((line.drop key.length).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

def timed (name : String) (f : Unit → Nat) : IO Unit := do
  let before ← mem "VmRSS:"
  let t ← IO.monoMsNow
  let r ← IO.mkRef (f ())
  let v ← r.get
  IO.println s!"{name} value={v} ms={(← IO.monoMsNow)-t} before_kib={before} after_kib={← mem "VmRSS:"} hwm_kib={← mem "VmHWM:"}"
  (← IO.getStdout).flush

@[noinline] def oldMake (tab : Option TabI) (R : Rd) : Thunk (Array (Option ByteArray)) :=
  Thunk.mk fun _ =>
    let ids := match tab with | none => [] | some t => t.m.toList.flatMap fun (_,v) => v
    LandTextCache.fill R.text ids (min R.nextId (8*1024*1024))

theorem oldMake_eq (tab : Option TabI) (R : Rd) : oldMake tab R = LandTextCache.make tab R := rfl

def check : IO UInt32 := do
  let mut count := 0
  for n in [0,1,2,8,32] do
    for rows in ([[],[(0,[])],[(0,[0,1,2,3])],[(0,[1,1,0]),(1,[1,2,0])],
        [(9,[0,33,2^80,3]),(9,[2,3,2]),(0,[])]] : List (List (Nat × List Nat))) do
      for k in [0,1,2,3,4] do
        let get := fun i => if i % 5 = k then none else some (String.toUTF8 (if i % 3 = 0 then "" else s!"line {i}\n"))
        let a := LandTextCache.fill get (rows.flatMap fun r => r.2) n
        let b := LandTextCache.fillRows get rows n
        unless a.toList.map (fun o => o.map ByteArray.toList) == b.toList.map (fun o => o.map ByteArray.toList) do
          IO.eprintln s!"mismatch n={n} k={k}"
          return 1
        count := count + 1
  IO.println s!"checks {count}; mismatches 0"
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["--check"] then return ← check
  let [dir,kind] := args | IO.eprintln "usage: profile STORE list|slots|old|new"; return 1
  let root := System.FilePath.mk dir
  let foot := root / ".mochi/footprint"
  let ob ← IO.FS.readBinFile (root/".mochi/objects")
  let lb ← IO.FS.readBinFile (root/".mochi/log")
  let some st := stampB.decode (← IO.FS.readBinFile (foot/"stamp")) | return 2
  let .ok small := bootScan ob lb | return 3
  let D : RdTables := {
    objects := ← Mmap.open (root/".mochi/objects").toString
    index := ← Mmap.open (foot/"index").toString
    keyCells := ← Mmap.open (foot/"kc").toString
    keyBytes := ← Mmap.open (foot/"kb").toString
    writerIndex := ← Mmap.open (foot/"wi").toString
    writerCells := ← Mmap.open (foot/"wc").toString
    buckets := st.buckets, base := st.base, small
    locs := locatedFrames ob
    owners := st.owners.toArray
    mono := st.monoB }
  let tx ← Mmap.open (foot/"text-index").toString
  let get := changeAtMS D.objects D.index
  let tabs := fuseTabs get small.storeOrder.toList small.nextId
  let keys ← IO.mkRef (PackedKeys.cells tabs.keyCache)
  let pk ← keys.get
  let R := (PackedKeys.prepare D (some tx) tabs.op tabs.anc (depIndex get tabs.op.order) pk tabs.cols).store.reads
  let some saved := flatSavedDataB.decode (← IO.FS.readBinFile (foot/"flat-parent")) | return 4
  let t := Mochi.Shell.FlatBoot.table (some saved)
  IO.println s!"ready landings={small.storeOrder.size} nextId={R.nextId} tab={repr (t.map (·.c))} files={(t.map (·.m.size)).getD 0}"
  (← IO.getStdout).flush
  match kind with
  | "list" => timed "list" fun _ => (t.map fun t => t.m.toList.flatMap fun (_,v) => v).getD [] |>.length
  | "slots" => timed "slots" fun _ => (Array.replicate (min R.nextId (8*1024*1024)) (none : Option ByteArray)).size
  | "old" => timed "old" fun _ => (oldMake t R).get.size
  | "new" => timed "new" fun _ => (LandTextCache.makeRows t R).get.size
  | _ => return 1
  return 0
