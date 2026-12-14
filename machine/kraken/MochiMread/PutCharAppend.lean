import MochiMread.PutCharBuffer

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The two exact stores extend the represented buffer by precisely the argument byte. -/
theorem put_char_append_bytes (mem : DataMem) (base : Int64) (length : UInt64)
    (payload : ByteArray) (byte : UInt8) (shortBuffer : length.toNat < 65536)
    (size : payload.size=length.toNat)
    (readable : BytesAt mem (base+2121216).toBitVec payload.toList) :
    BytesAt (putCharMemory mem base length byte) (base+2121216).toBitVec (payload.toList++[byte]) := by
  intro index bounded
  by_cases before : index < payload.toList.length
  · have inside : index < length.toNat := by
      simpa only [Mochi.Impl.BA.length_toList,size] using before
    rw [put_char_prefix_byte mem base length byte index shortBuffer inside]
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left before] using readable index before
  · have last : index=payload.size := by
      simp only [List.length_append,List.length_singleton,Mochi.Impl.BA.length_toList] at bounded
      simp only [Mochi.Impl.BA.length_toList] at before
      omega
    subst index
    have value : (payload.toList++[byte])[payload.size]! =byte := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (by
        simpa only [Mochi.Impl.BA.length_toList] using Nat.le_refl payload.size)]
      simp only [Mochi.Impl.BA.length_toList,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
    rw [value]
    have word : BitVec.ofNat 64 length.toNat=length.toBitVec := by simp
    simpa only [size,word] using put_char_last_byte mem base length byte shortBuffer

/-- The buffer representation is the existing ByteArray push. -/
theorem put_char_append_array (mem : DataMem) (base : Int64) (length : UInt64)
    (payload : ByteArray) (byte : UInt8) (shortBuffer : length.toNat < 65536)
    (size : payload.size=length.toNat)
    (readable : BytesAt mem (base+2121216).toBitVec payload.toList) :
    BytesAt (putCharMemory mem base length byte) (base+2121216).toBitVec (payload.push byte).toList := by
  simpa only [Mochi.Impl.BA.toList_push] using
    put_char_append_bytes mem base length payload byte shortBuffer size readable

end Mochi.Machine.Mread.Syscall
