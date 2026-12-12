module

public import MochiMmap.SliceBytes
public import MochiMmap.DecodeF

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_short_return_decodes :
    (Encoding.scanF sliceShortReturnBytes.length 0 sliceShortReturnBytes).isSome = true := by decide

theorem slice_payload_return_decodes :
    (Encoding.scanF slicePayloadReturnBytes.length 0 slicePayloadReturnBytes).isSome = true := by decide

end Mochi.Machine.Mmap
