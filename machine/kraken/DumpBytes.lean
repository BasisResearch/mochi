import MochiMmap.EqBytes
open Mochi.Machine.Mmap

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected an output directory")
  let dir := System.FilePath.mk dir
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "foreach.bin") ⟨foreachBytes.toArray⟩
  IO.FS.writeBinFile (dir / "u8.bin") ⟨u8Bytes.toArray⟩
  IO.FS.writeBinFile (dir / "size.bin") ⟨sizeBytes.toArray⟩
  IO.FS.writeBinFile (dir / "u64.bin") ⟨u64Bytes.toArray⟩
  IO.FS.writeBinFile (dir / "eq-prefix.bin") ⟨eqPrefixBytes.toArray⟩
  IO.FS.writeBinFile (dir / "eq-suffix.bin") ⟨eqSuffixBytes.toArray⟩
  IO.FS.writeBinFile (dir / "eq-false.bin") ⟨eqFalseBytes.toArray⟩
