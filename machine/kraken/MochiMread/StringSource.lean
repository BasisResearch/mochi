import MochiMread.StringFrame
import MochiMmap.Fragments

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- A loaded source head supplies the exact one-byte MOVZX result. -/
theorem put_string_source_head (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (rest : List UInt8) (source : BytesAt mem address (byte::rest)) :
    Mem.loadInt mem address 1=some (byte.toNat : Int) := by
  have first := source 0 (by simp)
  change mem.get? (address+0#64)=some byte at first
  rw [BitVec.add_zero] at first
  rw [Mem.loadInt_one,first]
  rfl

/-- Incrementing the native pointer exposes the remaining protected bytes, including NUL. -/
theorem put_string_source_tail (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (rest : List UInt8) (source : BytesAt mem address (byte::rest)) :
    BytesAt mem (address+1#64) rest := by
  exact bytesAt_fragment address (byte::rest) rest 1 source (by simp) (by simp; omega)

/-- Ownership of the whole current source includes ownership of the shifted suffix. -/
theorem put_string_source_tail_owned (owned : BitVec 64 → Prop) (address : BitVec 64)
    (byte : UInt8) (rest : List UInt8)
    (sourceOwned : ∀ index, index < (byte::rest).length → owned (address+BitVec.ofNat 64 index)) :
    ∀ index, index < rest.length → owned ((address+1#64)+BitVec.ofNat 64 index) := by
  intro index bounded
  have next := sourceOwned (1+index) (by simp only [List.length_cons]; omega)
  simpa only [BitVec.ofNat_add,show BitVec.ofNat 64 1=1#64 by rfl,BitVec.add_assoc] using next

/-- The suffix of a terminated source has a first byte, including the final zero. -/
theorem put_string_source_next (mem : DataMem) (address : UInt64) (byte : UInt8)
    (rest : List UInt8) (source : BytesAt mem address.toBitVec (byte::(rest++[0]))) :
    Mem.loadInt mem (address+1).toBitVec 1=some (((rest.headD 0).toNat : Nat) : Int) := by
  have tail := put_string_source_tail mem address.toBitVec byte (rest++[0]) source
  have shifted : (address+1).toBitVec=address.toBitVec+1#64 := rfl
  rw [←shifted] at tail
  cases rest with
  | nil => exact put_string_source_head mem (address+1).toBitVec 0 [] tail
  | cons next rest => exact put_string_source_head mem (address+1).toBitVec next (rest++[0]) (by simpa only [List.cons_append] using tail)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_source_head
#print axioms Mochi.Machine.Mread.put_string_source_tail
#print axioms Mochi.Machine.Mread.put_string_source_tail_owned
#print axioms Mochi.Machine.Mread.put_string_source_next
