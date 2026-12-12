module

public import MochiMmap.SliceSetupBytes
public import MochiMmap.DecodeF

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_vex_setup_decodes :
    (Encoding.scanF sliceVexSetupBytes.length 0 sliceVexSetupBytes).isSome = true := by decide

theorem slice_legacy_setup_decodes :
    (Encoding.scanF sliceLegacySetupBytes.length 0 sliceLegacySetupBytes).isSome = true := by decide

end Mochi.Machine.Mmap
