import MochiMmap.OpenPrologue
import MochiMmap.OpenEpilogue
import MochiMmap.Canary
import MochiMmap.InitCode
import MochiMmap.SlicePayloadBytes
import MochiMmap.SliceSetupBytes
import MochiMmap.SliceCopyBytes
import MochiMmap.HeaderBytes
import MochiMmap.EqBytes
import MochiMmap.SliceBytes
import MochiMmap.VectorBytes
import MochiMmap.HeaderScalarBytes
import MochiMmap.FinalizeBytes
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
  IO.FS.writeBinFile (dir / "slice-entry.bin") ⟨sliceEntryBytes.toArray⟩
  IO.FS.writeBinFile (dir / "model-entry.bin") ⟨modelEntryBytes.toArray⟩
  IO.FS.writeBinFile (dir / "vector-movq.bin") ⟨vectorMovqBytes.toArray⟩
  IO.FS.writeBinFile (dir / "vector-unpack.bin") ⟨vectorUnpackBytes.toArray⟩
  IO.FS.writeBinFile (dir / "vector-store.bin") ⟨vectorStoreBytes.toArray⟩
  IO.FS.writeBinFile (dir / "legacy-movq.bin") ⟨legacyMovqBytes.toArray⟩
  IO.FS.writeBinFile (dir / "legacy-unpack.bin") ⟨legacyUnpackBytes.toArray⟩
  IO.FS.writeBinFile (dir / "legacy-store.bin") ⟨legacyStoreBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-body-prefix.bin") ⟨sliceBodyPrefixBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-short-return.bin") ⟨sliceShortReturnBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-payload-return.bin") ⟨slicePayloadReturnBytes.toArray⟩
  IO.FS.writeBinFile (dir / "header-count.bin") ⟨headerCountBytes.toArray⟩
  IO.FS.writeBinFile (dir / "header-pointer.bin") ⟨headerPointerBytes.toArray⟩
  IO.FS.writeBinFile (dir / "header-tag-value.bin") ⟨headerTagValueBytes.toArray⟩
  IO.FS.writeBinFile (dir / "header-tag-store.bin") ⟨headerTagStoreBytes.toArray⟩
  IO.FS.writeBinFile (dir / "vex-header.bin") ⟨vexHeaderBytes.toArray⟩
  IO.FS.writeBinFile (dir / "legacy-header.bin") ⟨legacyHeaderBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-copy-loop.bin") ⟨sliceCopyLoopBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-vex-setup.bin") ⟨sliceVexSetupBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-legacy-setup.bin") ⟨sliceLegacySetupBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-payload-prefix.bin") ⟨slicePayloadPrefixBytes.toArray⟩
  IO.FS.writeBinFile (dir / "slice-payload-reload.bin") ⟨slicePayloadReloadBytes.toArray⟩
  IO.FS.writeBinFile (dir / "finalize-prefix.bin") ⟨finalizePrefixBytes.toArray⟩
  IO.FS.writeBinFile (dir / "finalize-prepare.bin") ⟨finalizePrepareBytes.toArray⟩
  IO.FS.writeBinFile (dir / "finalize-reload.bin") ⟨finalizeReloadBytes.toArray⟩
  IO.FS.writeBinFile (dir / "init-prefix.bin") ⟨initPrefixBytes.toArray⟩
  IO.FS.writeBinFile (dir / "init-return.bin") ⟨initReturnBytes.toArray⟩
  IO.FS.writeBinFile (dir / "init-foreach.bin") ⟨initForeachBytes.toArray⟩
  IO.FS.writeBinFile (dir / "init-finalizer.bin") ⟨initFinalizerBytes.toArray⟩
  IO.FS.writeBinFile (dir / "init-class-local.bin") ⟨initClassLocalBytes.toArray⟩
  IO.FS.writeBinFile (dir / "init-class-legacy.bin") ⟨initClassLegacyBytes.toArray⟩
  IO.FS.writeBinFile (dir / "init-class-client.bin") ⟨initClassClientBytes.toArray⟩
  IO.FS.writeBinFile (dir / "canary-load.bin") ⟨canaryLoadBytes.toArray⟩
  IO.FS.writeBinFile (dir / "canary-sub.bin") ⟨canarySubBytes.toArray⟩
  IO.FS.writeBinFile (dir / "open-epilogue-small.bin") ⟨(openEpilogueBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "open-epilogue-large.bin") ⟨(openEpilogueBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "open-prologue-small.bin") ⟨(openPrologueBytes false 0 0 0 0 0 0 0 0).toArray⟩
  IO.FS.writeBinFile (dir / "open-prologue-large.bin") ⟨(openPrologueBytes true 0 0 0 0 0 0 0 0).toArray⟩
