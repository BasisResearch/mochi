module

public import MochiMmap.HeaderScalarBytes
public import MochiMmap.DecodeF

@[expose] public section
namespace Mochi.Machine.Mmap

theorem header_count_decodes :
    (Encoding.scanF headerCountBytes.length 0 headerCountBytes).isSome = true := by decide

theorem header_pointer_decodes :
    (Encoding.scanF headerPointerBytes.length 0 headerPointerBytes).isSome = true := by decide

theorem header_tag_value_decodes :
    (Encoding.scanF headerTagValueBytes.length 0 headerTagValueBytes).isSome = true := by decide

theorem header_tag_store_decodes :
    (Encoding.scanF headerTagStoreBytes.length 0 headerTagStoreBytes).isSome = true := by decide

end Mochi.Machine.Mmap
