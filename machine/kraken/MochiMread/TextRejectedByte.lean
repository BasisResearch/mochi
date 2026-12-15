import MochiMread.TextFill

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- An unsupported first opcode remains unsupported after arbitrary lookahead. -/
theorem text_fetch_reject_prefix (decoder : ByteDecoder) (read : Nat → Option UInt8)
    (pc : Int64) (byte : UInt8) (fuel : Nat) (tail : List UInt8)
    (reject : ∀ suffix, decoder pc (byte::suffix)=none) :
    fetchAuxWith decoder read pc fuel (byte::tail)=none := by
  induction fuel generalizing tail with
  | zero => simp only [fetchAuxWith,exactWith,reject]
  | succ fuel induction =>
    rw [fetchAuxWith]
    simp only [exactWith,reject]
    cases next : read (byte::tail).length with
    | none => rfl
    | some value => exact induction (tail++[value])

/-- Rejection depends on the actual first byte, including at the end of a function quote. -/
theorem text_fetch_reject_first (decoder : ByteDecoder) (mem : DataMem) (pc : Int64)
    (byte : UInt8) (first : mem.get? pc.toBitVec=some byte)
    (empty : decoder pc []=none) (reject : ∀ suffix, decoder pc (byte::suffix)=none) :
    fetchWith decoder mem pc=none := by
  unfold fetchWith
  rw [fetchAuxWith]
  simp only [exactWith,empty,List.length_nil,show BitVec.ofNat 64 0=0#64 by rfl,
    BitVec.add_zero,first]
  exact text_fetch_reject_prefix decoder _ pc byte 14 [] reject

theorem text_divide_reject_prefix (read : Nat → Option UInt8) (byte : UInt8)
    (fuel : Nat) (tail : List UInt8) (reject : ∀ suffix, divide64Exact (byte::suffix)=none) :
    divide64FetchAux read fuel (byte::tail)=none := by
  induction fuel generalizing tail with
  | zero => simp only [divide64FetchAux,reject]
  | succ fuel induction =>
    rw [divide64FetchAux]
    simp only [reject]
    cases next : read (byte::tail).length with
    | none => rfl
    | some value => exact induction (tail++[value])

theorem text_stack_fill_decode_reject (pc : Int64) (byte : UInt8) (tail : List UInt8)
    (opcode : byte∈[0x55,0x53,0x5b,0x5d]) : decodeFillScalar pc (byte::tail)=none := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at opcode
  rcases opcode with rfl | rfl | rfl | rfl <;> cases tail <;> rfl

theorem text_stack_string_decode_reject (pc : Int64) (byte : UInt8) (tail : List UInt8)
    (opcode : byte∈[0x55,0x53,0x5b,0x5d]) : decodeStringScalar pc (byte::tail)=none := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at opcode
  rcases opcode with rfl | rfl | rfl | rfl <;> cases tail <;> rfl

theorem text_stack_divide_decode_reject (byte : UInt8) (tail : List UInt8)
    (opcode : byte∈[0x55,0x53,0x5b,0x5d]) : divide64Exact (byte::tail)=none := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at opcode
  rcases opcode with rfl | rfl | rfl | rfl <;> cases tail <;> rfl

theorem text_stack_fill_fetch_reject (mem : DataMem) (pc : Int64) (byte : UInt8)
    (opcode : byte∈[0x55,0x53,0x5b,0x5d]) (first : mem.get? pc.toBitVec=some byte) :
    fetchFillScalar mem pc=none :=
  text_fetch_reject_first decodeFillScalar mem pc byte first (by rfl)
    (fun tail => text_stack_fill_decode_reject pc byte tail opcode)

theorem text_stack_string_fetch_reject (mem : DataMem) (pc : Int64) (byte : UInt8)
    (opcode : byte∈[0x55,0x53,0x5b,0x5d]) (first : mem.get? pc.toBitVec=some byte) :
    fetchWith decodeStringScalar mem pc=none :=
  text_fetch_reject_first decodeStringScalar mem pc byte first (by rfl)
    (fun tail => text_stack_string_decode_reject pc byte tail opcode)

theorem text_stack_divide_fetch_reject (mem : DataMem) (pc : Int64) (byte : UInt8)
    (opcode : byte∈[0x55,0x53,0x5b,0x5d]) (first : mem.get? pc.toBitVec=some byte) :
    divide64Fetch mem pc=none := by
  unfold divide64Fetch
  rw [divide64FetchAux]
  change (match mem.get? (pc.toBitVec+BitVec.ofNat 64 0) with
    | none => none
    | some value => divide64FetchAux (fun i => mem.get? (pc.toBitVec+BitVec.ofNat 64 i)) 14 [value])=none
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero,first]
  exact text_divide_reject_prefix _ byte 14 [] (fun tail => text_stack_divide_decode_reject byte tail opcode)

end Mochi.Machine.Mread
