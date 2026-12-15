import Mochi.Shell.FlatPublishStamp

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Foot Mochi.Shell

@[noinline] def bootSummary (path : String) : IO FlatPublishStamp.Prefix := do
  let bytes ← IO.FS.readBinFile path
  return FlatPublishStamp.ofBytes bytes

@[noinline] def oldWrite (path : String) (tail lb : ByteArray) (R : Rd)
    (rows : FlatBootReuse.SavedRows) : IO Bool := do
  let mm ← Mochi.Disk.Mmap.open path
  let size := mm.size
  let bytes : Thunk ByteArray := Thunk.mk fun _ => mm.slice 0 size
  let wrote ← FlatBoot.write (bytes.get++tail) lb R rows
  -- SnapF retains the forced immutable prefix after publication too.
  IO.println s!"immutable prefix bytes {bytes.get.size}"
  return wrote

def main (args : List String) : IO UInt32 := do
  let [mode,objects,log,rowsFile] := args
    | throw (IO.userError "stampcheck old|new OBJECTS LOG SAVED_ROWS; cwd is a private store")
  let p ← bootSummary objects
  let lb ← IO.FS.readBinFile log
  let raw ← IO.FS.readBinFile rowsFile
  let some rows := flatSavedDataB.decode raw | throw (IO.userError "invalid rows")
  let R := {Rd.ofState (default : FState) with main := #[rows.1]}
  let tail := "private causal append: stamp-only allocation comparison".toUTF8
  let t0 ← IO.monoMsNow
  let wrote ← if mode == "old" then oldWrite objects tail lb R rows else
    FlatPublishStamp.write p tail lb R rows
  IO.println s!"mode {mode} saved {wrote} wall_ms {(← IO.monoMsNow)-t0}"
  IO.println (← IO.FS.readFile "/proc/self/status")
  return if wrote then 0 else 1
