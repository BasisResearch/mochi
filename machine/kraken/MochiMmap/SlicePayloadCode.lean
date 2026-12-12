module

public import MochiMmap.SlicePayloadBytes
public import MochiMmap.DecodeF

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_payload_prefix_decodes :
    (Encoding.scanF slicePayloadPrefixBytes.length 0 slicePayloadPrefixBytes).isSome = true := by decide

theorem slice_payload_reload_decodes :
    (Encoding.scanF slicePayloadReloadBytes.length 0 slicePayloadReloadBytes).isSome = true := by decide

end Mochi.Machine.Mmap
