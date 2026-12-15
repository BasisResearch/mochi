import Mochi.Foot.FlatBootWarm
import Mochi.Shell.FlatBoot
import Mochi.Remote.RdStart
import Mochi.Disk.BootCache
import Mochi.Foot.ReaderIxFuse

/-! Preserve the flat-prefix cache bytes without forcing a copy of the mapped
objects prefix. Its size/hash are computed while the checked boot array is
already live. Publications fold only the appended tail into that hash. -/
set_option maxHeartbeats 2000000
namespace Mochi.Shell.FlatBootStamp
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Foot Mochi.Foot.FlatBootReuse

structure Prefix where
  size : Nat
  hash : UInt64

def ofBytes (ob : ByteArray) : Prefix := ⟨ob.size,FootRead.tabHash ob⟩

def Prefix.Valid (p : Prefix) (ob : Thunk ByteArray) : Prop := p = ofBytes ob.get

def append (p : Prefix) (tail : ByteArray) : Prefix :=
  ⟨p.size + tail.size,tail.foldl (fun r a => mixHash r (hash a)) p.hash⟩

theorem append_eq (ob tail : ByteArray) :
    append (ofBytes ob) tail = ofBytes (ob ++ tail) := by
  have hh : tail.foldl (fun r a => mixHash r (hash a)) (FootRead.tabHash ob) =
      FootRead.tabHash (ob ++ tail) := by
    simp only [FootRead.tabHash,Mochi.Impl.Fast.foldl_eq,
      Mochi.Impl.BA.toList_append,List.foldl_append]
  simpa only [append,ofBytes,ByteArray.size_append] using
    congrArg (fun h => (⟨ob.size+tail.size,h⟩ : Prefix)) hh

theorem snapshot_eq (p : Prefix) (S : Remote.RdMachine.SnapF) (h : p.Valid S.o) :
    append p S.ot = ofBytes S.bytes := by
  rw [h]
  exact append_eq _ _

theorem extend_prefix (p : Prefix) (F : Remote.RdMachine.FOps)
    (S : Remote.RdMachine.SnapF) (b : Crash.Batch) (h : p.Valid S.o) :
    p.Valid (S.extendBy F b).o := h

/-- Same writes, stamp, ordering and failure behavior as FlatBoot.write. -/
def write (ob : Prefix) (lb : ByteArray) (R : Rd) (r : SavedRows) : IO Bool := do
  try
    IO.FS.createDirAll FootRead.dir
    let data := flatSavedDataB.enc r ByteArray.empty
    unless ← Mochi.Disk.replaceTable FootRead.flatTabFile data do return false
    let stamp : Mochi.Disk.HeadTreeStamp :=
      { objLen := ob.size, objH := ob.hash.toNat
        logLen := lb.size, logH := (FootRead.tabHash lb).toNat
        dataH := (FootRead.tabHash data).toNat, base := R.main.size }
    Mochi.Disk.replaceTable FootRead.flatTabStampFile
      (Mochi.Impl.Fast.frameB (Mochi.Disk.headTreeStampB.enc stamp ByteArray.empty))
  catch _ => return false

theorem write_eq (ob lb : ByteArray) (R : Rd) (r : SavedRows) :
    write (ofBytes ob) lb R r = FlatBoot.write ob lb R r := rfl

/-- The retained stamp substitutes only the full-prefix size/hash calculation. -/
def publish (ref : IO.Ref (Option SavedRows)) (ob : Prefix) (lb : ByteArray)
    (cache : KeyCache) (R : Rd) : IO (Option Mochi.Impl.Fast.TabI) := do
  let old ← ref.get
  if (old.map (·.1)) == R.main.back? then return FlatBoot.table old
  let t0 ← IO.monoMsNow
  let next := advance cache R old
  let wrote ← match next with | none => pure true | some r => write ob lb R r
  ref.set next
  IO.eprintln s!"mochid: flat prefix publication: base={repr (next.map (·.1))} saved={wrote} wall_ms={(← IO.monoMsNow)-t0}"
  return FlatBoot.table next

theorem publish_eq (ref : IO.Ref (Option SavedRows)) (ob : Thunk ByteArray) (lb : ByteArray)
    (cache : KeyCache) (R : Rd) :
    publish ref (ofBytes ob.get) lb cache R = FlatBoot.publish ref ob lb cache R := rfl

theorem publish_snapshot_eq (ref : IO.Ref (Option SavedRows)) (p : Prefix)
    (S : Remote.RdMachine.SnapF) (h : p.Valid S.o) (cache : KeyCache) (R : Rd) :
    publish ref (append p S.ot) S.l cache R =
      FlatBoot.publish ref (Thunk.mk fun _ => S.bytes) S.l cache R := by
  exact (congrArg (fun x => publish ref x S.l cache R) (snapshot_eq p S h)).trans
    (publish_eq ref (Thunk.mk fun _ => S.bytes) S.l cache R)

/-- Identical prefix validation without copying the covered object array. -/
def covers (st : Mochi.Disk.HeadTreeStamp) (ob lb : ByteArray) (changes : Nat) : Bool :=
  st.objLen ≤ ob.size && st.logLen ≤ lb.size && st.base ≤ changes &&
    st.logH == (Mochi.Disk.prefixFold lb st.logLen (fun r a => mixHash r (hash a)) 7).toNat &&
    st.objH == (Mochi.Disk.prefixFold ob st.objLen (fun r a => mixHash r (hash a)) 7).toNat

theorem covers_eq (st : Mochi.Disk.HeadTreeStamp) (ob lb : ByteArray) (changes : Nat) :
    covers st ob lb changes = st.covers (fun b => (FootRead.tabHash b).toNat) ob lb changes := by
  simp only [covers,Mochi.Disk.HeadTreeStamp.covers,Mochi.Disk.prefixFold_eq,FootRead.tabHash]

def readUsing (check : Mochi.Disk.HeadTreeStamp → ByteArray → ByteArray → Nat → Bool) (ob lb : ByteArray) (main : Array Nat) : IO (Option SavedRows × String) := do
  try
    let raw ← IO.FS.readBinFile FootRead.flatTabStampFile
    let (frames,endPos) := Mochi.Impl.Fast.readFramesB raw 0
    unless endPos == raw.size do return (none,"torn stamp")
    let [one] := frames | return (none,"invalid stamp frame")
    let some st := Mochi.Disk.headTreeStampB.decode one | return (none,"invalid stamp")
    unless check st ob lb main.size do
      return (none,"store prefix changed")
    let data ← IO.FS.readBinFile FootRead.flatTabFile
    unless (FootRead.tabHash data).toNat == st.dataH do return (none,"payload hash mismatch")
    let some (c,rows) := flatSavedDataB.decode data | return (none,"invalid payload")
    unless st.base > 0 && main[st.base-1]? == some c do
      return (none,"historical base mismatch")
    return (some (c,rows),if st.coversExact (fun b => (FootRead.tabHash b).toNat) ob lb main.size
      then "exact" else "prefix")
  catch _ => return (none,"missing or unreadable cache")

def readFor (ob lb : ByteArray) (main : Array Nat) : IO (Option SavedRows × String) :=
  readUsing covers ob lb main

theorem readFor_eq (ob lb : ByteArray) (R : Rd) :
    readFor ob lb R.main = FlatBoot.read ob lb R := by
  have he : covers = fun st ob lb changes =>
      st.covers (fun b => (FootRead.tabHash b).toNat) ob lb changes := by
    funext st ob lb changes
    exact covers_eq st ob lb changes
  exact (congrArg (fun check => readUsing check ob lb R.main) he).trans rfl

/-- Finish the old boot after its cache read. Only its main array is needed
by the read, so the checked objects array can be released before reader construction. -/
def finish (t0 : Nat) (ob : Prefix) (lb : ByteArray) (cache : KeyCache) (R : Rd)
    (old : Option SavedRows) (reason : String) : IO (Option SavedRows) := do
  let next := advance cache R old
  -- Force all row IDs before recording the phase or writing a stamp.
  let count := next.map (fun r => r.2.length) |>.getD 0
  let wrote ← if reason == "exact" then pure true else
    match next with | none => pure true | some r => write ob lb R r
  IO.eprintln s!"mochid: boot cache flat prefix: {if reason == "exact" then "reused" else if old.isSome then "advanced" else s!"rebuilt: {reason}"}; files={count} saved={wrote} wall_ms={(← IO.monoMsNow)-t0}"
  return next


def start (ob lb : ByteArray) (cache : KeyCache) (R : Rd) : IO (Option SavedRows) := do
  let t0 ← IO.monoMsNow
  let (old,reason) ← readFor ob lb R.main
  finish t0 (ofBytes ob) lb cache R old reason

theorem start_eq (ob lb : ByteArray) (cache : KeyCache) (R : Rd) :
    start ob lb cache R = FlatBoot.start ob lb cache R := by
  simp only [start,readFor_eq,finish,write_eq,FlatBoot.start]
  rfl

theorem prepared_main (D : Mochi.Disk.RdTables) (textIndex : Option Mochi.Disk.Mmap)
    (O : OpTable) (A : Std.HashMap Nat NSet) (deps : Std.HashMap ChangeId (List Nat))
    (keys : KeyCache) (dense : PackedColumns) :
    (preparedRunDataWith D textIndex O A deps keys dense).store.reads.main = D.small.main := by cases textIndex <;> rfl

#print axioms covers_eq
#print axioms readFor_eq
#print axioms start_eq
#print axioms prepared_main

#print axioms append_eq
#print axioms snapshot_eq
#print axioms extend_prefix
#print axioms write_eq
#print axioms publish_eq
#print axioms publish_snapshot_eq
end Mochi.Shell.FlatBootStamp
