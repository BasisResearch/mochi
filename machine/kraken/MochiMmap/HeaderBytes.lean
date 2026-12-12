module

public import MochiMmap.HeaderScalarBytes
public import MochiMmap.VectorBytes

@[expose] public section
namespace Mochi.Machine.Mmap

def vexHeaderBytes : List UInt8 :=
  vectorMovqBytes ++ headerCountBytes ++ headerPointerBytes ++ vectorUnpackBytes ++
    headerTagValueBytes ++ headerTagStoreBytes ++ vectorStoreBytes

def legacyHeaderBytes : List UInt8 :=
  legacyMovqBytes ++ headerCountBytes ++ headerPointerBytes ++ legacyUnpackBytes ++
    headerTagValueBytes ++ headerTagStoreBytes ++ legacyStoreBytes

end Mochi.Machine.Mmap
