module

public import MochiMmap.SliceBytes
public import MochiMmap.DecodeF

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_body_prefix_decodes :
    (Encoding.scanF sliceBodyPrefixBytes.length 0 sliceBodyPrefixBytes).isSome = true := by decide

end Mochi.Machine.Mmap
