module

public import MochiMmap.Bytes
public import MochiMmap.DecodeC

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem u64_prefix_size : u64Bytes.length = 134 := rfl

theorem u64_prefix_decodes : (Encoding.scanC u64Bytes.length 0 u64Bytes).isSome = true := by decide

end Mochi.Machine.Mmap
