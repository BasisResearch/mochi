module

public import MochiMmap.SliceBytes
public import MochiMmap.DecodeE

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_entry_decodes :
    (Encoding.scanE sliceEntryBytes.length 0 sliceEntryBytes).isSome = true := by decide

theorem model_entry_decodes :
    (Encoding.scanE modelEntryBytes.length 0 modelEntryBytes).isSome = true := by decide

end Mochi.Machine.Mmap
