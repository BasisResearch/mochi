import Mochi.Shell.AppendCheckB

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Crash.ArrayWal

/-- Native filesystem controls for the existing mapped comparator, independent
of the Lean equality proofs. Both original and new checks must match the exact
expected bytes, including short/extra tails and nonexistent files. -/
def main (args : List String) : IO UInt32 := do
  let [root] := args | throw (IO.userError "usage: append_check NEW_SCRATCH_DIR")
  let root : System.FilePath := root
  if ← root.pathExists then throw (IO.userError "scratch directory already exists")
  IO.FS.createDirAll (root / ".mochi")
  IO.Process.setCurrentDir root
  let mut cases := 0
  let mut mismatches := 0
  let check (p : String) (start : Nat) (want : ByteArray) (expected : Bool) : IO Bool := do
    let old ← Mochi.Shell.tailIs p start want.toList
    let new ← Mochi.Shell.tailIsB p start want
    return old == expected && new == expected
  for size in [0, 1, 2, 127, 128, 257, 4096] do
    let want := ByteArray.mk ((Array.range size).map fun n => (n % 256).toUInt8)
    for prefixSize in [0, 1, 17] do
      let leading := ByteArray.mk (Array.replicate prefixSize 173)
      for variant in [0, 1, 2, 3] do
        let body := match variant with
          | 0 => leading ++ want
          | 1 => leading ++ want ++ ⟨#[99]⟩
          | 2 => leading ++ want.extract 0 (want.size - 1)
          | _ => leading ++ ByteArray.mk (want.data.map fun b => b + 1)
        IO.FS.writeBinFile "tail.bin" body
        for start in [0, prefixSize, prefixSize + 1, 2 ^ 100] do
          let expected := decide (body.size = start + want.size) &&
            eqB (body.extract start (start + want.size)) want
          cases := cases + 1
          if !(← check "tail.bin" start want expected) then mismatches := mismatches + 1
  cases := cases + 1
  if !(← check "not-here" 0 ByteArray.empty false) then mismatches := mismatches + 1
  for size in [0, 1, 127, 128, 4096] do
    let payload := (List.range size).map fun n => (n % 256).toUInt8
    let b := BatchB.ofBatch ⟨[[], payload, [0, 255]], [payload, []]⟩
    for op in [0, 3] do
      for lp in [0, 5] do
        let ob := ByteArray.mk (Array.replicate op 123) ++ b.objs
        let lb := ByteArray.mk (Array.replicate lp 111) ++ b.recs
        for variant in [0, 1, 2, 3] do
          IO.FS.writeBinFile objFile (if variant == 1 then ob ++ ⟨#[0]⟩ else ob)
          IO.FS.writeBinFile logFile (if variant == 2 then lb ++ ⟨#[0]⟩
            else if variant == 3 then lb.extract 0 (lb.size - 1) else lb)
          let old ← Mochi.Shell.appendedIs op lp b.toBatch
          let new ← Mochi.Shell.appendedIsB op lp b
          cases := cases + 1
          if old != (variant == 0) || new != (variant == 0) then
            mismatches := mismatches + 1
  IO.println s!"cases {cases}, mismatches {mismatches}"
  return if mismatches == 0 then 0 else 1
