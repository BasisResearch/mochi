module

public import MochiMmap.SliceCopyBytes
public import MochiMmap.DecodeF

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_copy_loop_decodes :
    (Encoding.scanF sliceCopyLoopBytes.length 0 sliceCopyLoopBytes).isSome = true := by decide

end Mochi.Machine.Mmap
