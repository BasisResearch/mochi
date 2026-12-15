import MochiMread.TextBytes
import MochiMread.PutSliceCode
import MochiMmap.ErrorRoute
import MochiMread.Bytes
import MochiMread.MemcpyCode
import MochiMread.FillDecode
import MochiMread.RowsCode
import MochiMread.NeedCountCode
import MochiMread.ParseCode
import MochiMread.LineCode
import MochiMread.FlushCode
import MochiMread.PutCharCode
import MochiMread.StringCode
import MochiMread.NumberCode
import MochiMread.SpanCode
import MochiMread.ErrorCode
import MochiMread.ErrorSpec
import MochiMmap.ErrorClose
import MochiMmap.ErrorFree
import MochiMmap.DecodeError
import MochiMmap.ErrorAlloc
import MochiMmap.IOFinish
import MochiMmap.ObjectAllocCode
import MochiMmap.ClassLoad
import MochiMmap.ExternalLegacyWrap
import MochiMmap.ConstructorVector
import MochiMmap.IOResultWords
import MochiMmap.CloseRuntime
import MochiMmap.MapHeaderSmall
import MochiMmap.MapHeaderTiny
import MochiMmap.MapHeaderDispatch
import MochiMmap.MapHeaderBulkCode
import MochiMmap.OpenInitial
import MochiMmap.MapHeaderPrepare
import MochiMmap.MapHeaderWords
import MochiMmap.MmapCode
import MochiMmap.MallocCode
import MochiMmap.MapAllocInit
import MochiMmap.StatResult
import MochiMmap.StatPrepare
import MochiMmap.OpenTag
import MochiMmap.OpenArgs
import MochiMmap.OpenErrno
import MochiMmap.OpenResult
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
  IO.FS.writeBinFile (dir / "mread-put_slice.bin") ⟨Mochi.Machine.Mread.readerPutSliceBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-put_text.bin") ⟨Mochi.Machine.Mread.readerPutTextBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-die3.bin") ⟨Mochi.Machine.Mread.readerDie3Bytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-die.bin") ⟨Mochi.Machine.Mread.readerDieBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-damaged.bin") ⟨Mochi.Machine.Mread.readerDamagedBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-diagnostic.bin") ⟨(Mochi.Machine.Mread.errorDiagnosticBytes++[0]).toArray⟩
  IO.FS.writeBinFile (dir / "error-path.bin") ⟨errorPathBytes.toArray⟩
  IO.FS.writeBinFile (dir / "no-memory-args.bin") ⟨noMemoryArgsBytes.toArray⟩
  IO.FS.writeBinFile (dir / "open-error-jump.bin") ⟨openErrorJumpBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mmap-error-jump.bin") ⟨mmapErrorJumpBytes.toArray⟩
  IO.FS.writeBinFile (dir / "no-memory-error-jump.bin") ⟨noMemoryErrorJumpBytes.toArray⟩
  IO.FS.writeBinFile (dir / "error-saved-errno.bin") ⟨savedErrnoBytes.toArray⟩
  IO.FS.writeBinFile (dir / "error-free-args.bin") ⟨errorFreeArgsBytes.toArray⟩
  IO.FS.writeBinFile (dir / "decode-error-args.bin") ⟨decodeErrorArgsBytes.toArray⟩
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
  IO.FS.writeBinFile (dir / "open-result-small.bin") ⟨(openResultBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "open-result-large.bin") ⟨(openResultBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "open-errno-template.bin") ⟨(openErrnoBytes 0 0 0 0).toArray⟩
  IO.FS.writeBinFile (dir / "open-args-small.bin") ⟨(openArgsBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "open-args-large.bin") ⟨(openArgsBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "open-tag-small.bin") ⟨(openTagBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "open-tag-large.bin") ⟨(openTagBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "stat-prepare-small.bin") ⟨(statPrepareBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "stat-prepare-large.bin") ⟨(statPrepareBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "stat-result-small.bin") ⟨(statResultBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "stat-result-large.bin") ⟨(statResultBytes true).toArray⟩

  IO.FS.writeBinFile (dir / "malloc-args.bin") ⟨mallocArgsBytes.toArray⟩
  IO.FS.writeBinFile (dir / "malloc-result-small.bin") ⟨(mallocResultBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "malloc-result-large.bin") ⟨(mallocResultBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "map-alloc-init-small.bin") ⟨(mapAllocInitBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "map-alloc-init-large.bin") ⟨(mapAllocInitBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "mmap-args.bin") ⟨mmapArgsBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mmap-result-small.bin") ⟨(mmapResultBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "mmap-result-large.bin") ⟨(mmapResultBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-prepare.bin") ⟨mapHeaderPrepareBytes.toArray⟩
  IO.FS.writeBinFile (dir / "map-header-last-word.bin") ⟨mapHeaderLastWordBytes.toArray⟩
  IO.FS.writeBinFile (dir / "map-header-first-word.bin") ⟨mapHeaderFirstWordBytes.toArray⟩
  IO.FS.writeBinFile (dir / "map-header-bulk-small.bin") ⟨(mapHeaderBulkBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-bulk-large.bin") ⟨(mapHeaderBulkBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "open-initial-small.bin") ⟨(openInitialBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "open-initial-large.bin") ⟨(openInitialBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-dispatch-small.bin") ⟨(mapHeaderDispatchBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-dispatch-large.bin") ⟨(mapHeaderDispatchBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-four-small.bin") ⟨(mapHeaderFourBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-four-large.bin") ⟨(mapHeaderFourBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-nonzero-small.bin") ⟨(mapHeaderNonzeroBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-nonzero-large.bin") ⟨(mapHeaderNonzeroBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-small-small.bin") ⟨(mapHeaderSmallBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-small-large.bin") ⟨(mapHeaderSmallBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-tiny-small.bin") ⟨(mapHeaderTinyBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "map-header-tiny-large.bin") ⟨(mapHeaderTinyBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "close-args.bin") ⟨closeArgsBytes.toArray⟩
  IO.FS.writeBinFile (dir / "io-result-ok.bin") ⟨(ioResultWordsBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "io-result-error.bin") ⟨(ioResultWordsBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "constructor-insert.bin") ⟨constructorInsertBytes.toArray⟩
  IO.FS.writeBinFile (dir / "constructor-load.bin") ⟨constructorLoadBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-header-value.bin") ⟨externalHeaderValueBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-header-store.bin") ⟨externalHeaderStoreBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-vex-store.bin") ⟨externalVexStoreBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-map-move.bin") ⟨externalMapMoveBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-unpack.bin") ⟨externalUnpackBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-legacy-store.bin") ⟨externalLegacyStoreBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-wrap-small.bin") ⟨externalVexWrapBytes.toArray⟩
  IO.FS.writeBinFile (dir / "external-wrap-large.bin") ⟨externalLegacyWrapBytes.toArray⟩
  IO.FS.writeBinFile (dir / "constructor-class-spill.bin") ⟨constructorClassSpillBytes.toArray⟩
  IO.FS.writeBinFile (dir / "object-alloc-args-external.bin") ⟨(objectAllocArgsBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "object-alloc-args-io.bin") ⟨(objectAllocArgsBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "external-alloc-guard-small.bin") ⟨(externalAllocGuardBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "external-alloc-guard-large.bin") ⟨(externalAllocGuardBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "io-alloc-guard-small.bin") ⟨(ioAllocGuardBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "io-alloc-guard-large.bin") ⟨(ioAllocGuardBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "io-success-jump-small.bin") ⟨(ioSuccessJumpBytes false).toArray⟩
  IO.FS.writeBinFile (dir / "io-success-jump-large.bin") ⟨(ioSuccessJumpBytes true).toArray⟩
  IO.FS.writeBinFile (dir / "error-alloc-guard.bin") ⟨errorAllocGuardBytes.toArray⟩
  IO.FS.writeBinFile (dir / "error-object-move.bin") ⟨errorObjectMoveBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-word.bin") ⟨Mochi.Machine.Mread.readWordBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-cell.bin") ⟨Mochi.Machine.Mread.cellPartBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-memcpy.bin") ⟨Mochi.Machine.Mread.readerMemcpyBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-memset.bin") ⟨Mochi.Machine.Mread.readerMemsetBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-need_count.bin") ⟨Mochi.Machine.Mread.readerNeedCountBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-rows.bin") ⟨Mochi.Machine.Mread.readerRowsBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-parse.bin") ⟨Mochi.Machine.Mread.readerParseBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-line.bin") ⟨Mochi.Machine.Mread.readerLineBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-flush.bin") ⟨Mochi.Machine.Mread.Syscall.flushBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-put_char.bin") ⟨Mochi.Machine.Mread.Syscall.putCharBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-put_string.bin") ⟨Mochi.Machine.Mread.putStringBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-put_number.bin") ⟨Mochi.Machine.Mread.putNumberBytes.toArray⟩
  IO.FS.writeBinFile (dir / "mread-span.bin") ⟨Mochi.Machine.Mread.readerSpanBytes.toArray⟩
