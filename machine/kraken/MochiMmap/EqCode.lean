module

public import MochiMmap.EqBytes
public import MochiMmap.DecodeD

@[expose] public section
namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_prefix_decodes : (Encoding.scanD eqPrefixBytes.length 0 eqPrefixBytes).isSome = true := by decide

theorem eq_suffix_decodes : (Encoding.scanD eqSuffixBytes.length 0 eqSuffixBytes).isSome = true := by decide

theorem eq_false_decodes : (Encoding.scanD eqFalseBytes.length 0 eqFalseBytes).isSome = true := by decide

end Mochi.Machine.Mmap
