import Mochi.Disk.BootCache

/- Test-only: keep checksums and framing valid while making rows noncanonical.
   This distinguishes semantic validation from torn-write detection. -/
open Mochi.Impl Mochi.Impl.Fast Mochi.Disk

def cacheHash (b : ByteArray) : Nat :=
  (b.foldl (fun (r : UInt64) a => mixHash r (hash a)) 7).toNat

def main (args : List String) : IO Unit := do
  let [dir,kind] := args | throw (IO.userError "usage: forge-cache DIR index|locator|text|text-state")
  if kind == "index" || kind == "locator" then
    let raw ← IO.FS.readBinFile s!"{dir}/boot-index-v1"
    let some (locs,ix) := bootIndexDataB.decode raw | throw (IO.userError "bad index data")
    let data ← if kind == "index" then
      match ix with
      | [] => throw (IO.userError "empty index")
      | (c,p,n)::xs => pure (locs,(c,p+1,n)::xs)
     else
      match locs with
      | [] => throw (IO.userError "empty locator")
      | (h,p,n)::xs => pure ((h,p+1,n)::xs,ix)
    let out := bootIndexDataB.enc data ByteArray.empty
    IO.FS.writeBinFile s!"{dir}/boot-index-v1" out
    let sr ← IO.FS.readBinFile s!"{dir}/boot-index-stamp-v1"
    let some (payload,_) := unframeB sr 0 | throw (IO.userError "bad index frame")
    let some stamp := bootIndexStampB.decode payload | throw (IO.userError "bad index stamp")
    IO.FS.writeBinFile s!"{dir}/boot-index-stamp-v1"
      (frameB (bootIndexStampB.enc {stamp with dataH := cacheHash out} ByteArray.empty))
  else
    let raw ← IO.FS.readBinFile s!"{dir}/text-index"
    if raw.size ≤ 24 then throw (IO.userError "no text row")
    let out := if kind == "text-state" then raw else raw.set! 24 (raw[24]! ^^^ 1)
    IO.FS.writeBinFile s!"{dir}/text-index" out
    let sr ← IO.FS.readBinFile s!"{dir}/boot-text-stamp-v1"
    let some (payload,_) := unframeB sr 0 | throw (IO.userError "bad text frame")
    let some stamp := bootTextStampB.decode payload | throw (IO.userError "bad text stamp")
    let stamp := {stamp with dataH := cacheHash out}
    let stamp := if kind == "text-state" then {stamp with prev := some (256^8)} else stamp
    IO.FS.writeBinFile s!"{dir}/boot-text-stamp-v1"
      (frameB (bootTextStampB.enc stamp ByteArray.empty))
