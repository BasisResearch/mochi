import Mochi.Shell.FlatBoot

/-! Persist a flat-prefix publication without forcing the immutable objects
thunk or appending a copy of the entire objects file just to hash its stamp.
The prefix summary is computed from the already checked boot bytes. -/
namespace Mochi.Shell.FlatPublishStamp
open Mochi.Foot Mochi.Foot.FlatBootReuse Mochi.Impl.Fast Mochi.Impl.Codec

structure Prefix where
  size : Nat
  hash : UInt64
  deriving Repr, BEq

def ofBytes (b : ByteArray) : Prefix := ⟨b.size,FootRead.tabHash b⟩

def extend (p : Prefix) (tail : ByteArray) : Prefix :=
  ⟨p.size+tail.size,tail.foldl (fun r a => mixHash r (hash a)) p.hash⟩

theorem extend_eq (front tail : ByteArray) :
    extend (ofBytes front) tail = ofBytes (front ++ tail) := by
  have hh : FootRead.tabHash (front++tail) =
      tail.foldl (fun r a => mixHash r (hash a)) (FootRead.tabHash front) := by
    simp only [FootRead.tabHash,Mochi.Impl.Fast.foldl_eq,Mochi.Impl.BA.toList_append,List.foldl_append]
  simp only [extend,ofBytes,hh,ByteArray.size_append]

def stamp (p : Prefix) (tail lb data : ByteArray) (base : Nat) : Mochi.Disk.HeadTreeStamp :=
  let objects := extend p tail
  {objLen := objects.size,objH := objects.hash.toNat,
   logLen := lb.size,logH := (FootRead.tabHash lb).toNat,
   dataH := (FootRead.tabHash data).toNat,base}

theorem stamp_eq (front tail lb data : ByteArray) (base : Nat) :
    stamp (ofBytes front) tail lb data base =
      ({objLen := (front++tail).size,objH := (FootRead.tabHash (front++tail)).toNat,
        logLen := lb.size,logH := (FootRead.tabHash lb).toNat,
        dataH := (FootRead.tabHash data).toNat,base} : Mochi.Disk.HeadTreeStamp) := by
  rw [stamp,extend_eq]
  rfl

def write (p : Prefix) (tail lb : ByteArray) (R : Rd) (r : SavedRows) : IO Bool := do
  try
    IO.FS.createDirAll FootRead.dir
    let data := flatSavedDataB.enc r ByteArray.empty
    unless ← Mochi.Disk.replaceTable FootRead.flatTabFile data do return false
    Mochi.Disk.replaceTable FootRead.flatTabStampFile
      (Mochi.Impl.Fast.frameB (Mochi.Disk.headTreeStampB.enc
        (stamp p tail lb data R.main.size) ByteArray.empty))
  catch _ => return false

theorem write_eq (front tail lb : ByteArray) (R : Rd) (r : SavedRows) :
    write (ofBytes front) tail lb R r = FlatBoot.write (front++tail) lb R r := by
  simp only [write,FlatBoot.write,stamp_eq]

def publish (ref : IO.Ref (Option SavedRows)) (p : Prefix) (tail lb : ByteArray)
    (cache : KeyCache) (R : Rd) : IO (Option Mochi.Impl.Fast.TabI) := do
  let old ← ref.get
  if (old.map (·.1)) == R.main.back? then return FlatBoot.table old
  let t0 ← IO.monoMsNow
  let next := advance cache R old
  let wrote ← match next with | none => pure true | some r => write p tail lb R r
  ref.set next
  IO.eprintln s!"mochid: flat prefix publication: base={repr (next.map (·.1))} saved={wrote} wall_ms={(← IO.monoMsNow)-t0}"
  return FlatBoot.table next

theorem publish_eq (ref : IO.Ref (Option SavedRows)) (front tail lb : ByteArray)
    (cache : KeyCache) (R : Rd) :
    publish ref (ofBytes front) tail lb cache R =
      FlatBoot.publish ref (Thunk.mk fun _ => front++tail) lb cache R := by
  simp only [publish,FlatBoot.publish,write_eq]
  rfl

#print axioms extend_eq
#print axioms stamp_eq
#print axioms write_eq
#print axioms publish_eq
end Mochi.Shell.FlatPublishStamp
