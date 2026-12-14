import MochiMread.MemcpyLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith

/-- The complete nonempty path copies every byte and pops the original return address. -/
theorem reader_memcpy_nonempty_returns (owned : BitVec 64 → Prop) (source : Nat → UInt8)
    (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (codeOwned : ∀ offset, offset < readerMemcpyBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (sourceOwned : ∀ offset, offset < d.regs.rdx.toNat → owned (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < d.regs.rdx.toNat →
      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,9,11,16,20,23,27,30,32,35] → base+.ofNat offset ≠ stop)
    (nonempty : d.regs.rdx ≠ 0)
    (readable : ∀ offset, offset < d.regs.rdx.toNat → Mem.loadInt d.dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (writable : ∀ offset, offset < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (MemcpyReturn owned d source) (5*d.regs.rdx.toNat+7) ⟨d,base⟩ := by
  have nonzero : d.regs.rdx.toBitVec ≠ 0#64 := by
    intro word
    exact nonempty (UInt64.toBitVec_inj.mp word)
  have positive : 0 < d.regs.rdx.toNat := by
    apply Nat.pos_of_ne_zero
    intro number
    apply nonzero
    exact BitVec.eq_of_toNat_eq number
  rw [show 5*d.regs.rdx.toNat+7=(2+5*d.regs.rdx.toNat)+5 by omega]
  refine returns_step (by simpa using outside 0 (by decide))
    (by simpa using reader_memcpy_fetch_0 base code) ?_
  simp_mmap_at
  refine returns_step (outside 4 (by decide)) (reader_memcpy_fetch_4 base code) ?_
  simp_mmap_at
  intro testFlag
  refine returns_step (outside 7 (by decide)) (reader_memcpy_fetch_7 base code) ?_
  simp_mmap_at
  simp only [nonzero,↓reduceIte,Effects.All]
  refine returns_step (outside 9 (by decide)) (reader_memcpy_fetch_9 base code) ?_
  simp_mmap_at
  intro zeroFlag
  refine returns_step (outside 11 (by decide)) (reader_memcpy_fetch_11 base code) ?_
  simp_mmap_at
  rw [←returnsWith_base]
  apply reader_memcpy_loop owned d.regs.rdx.toNat
    (len := d.regs.rdx.toNat) (index := 0) (fuel := 2) (source := source)
  · exact code
  · exact codeOwned
  · exact sourceOwned
  · exact disjoint
  · intro offset member
    apply outside offset
    simp at member ⊢
    omega
  · rfl
  · rfl
  · exact positive
  · omega
  · exact readable
  · exact writable
  · intro offset member
    omega
  · intro current frame vectors registers index copied
    have output : current.regs.rdi=d.regs.rdi := by rw [registers]
    have stack : current.regs.rsp=d.regs.rsp := by rw [registers]
    have afterCode := bytesAt_frame frame codeOwned code
    have afterReturn : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt := by
      rw [stack,loadInt_frame d.regs.rsp.toBitVec 8 frame stackOwned]
      exact returnWord
    rw [returnsWith_base]
    refine returns_step (outside 32 (by decide)) (reader_memcpy_fetch_32 base afterCode) ?_
    simp_mmap_at
    refine returns_step (outside 35 (by decide)) (reader_memcpy_fetch_35 base afterCode) ?_
    simp_mmap_at
    simp [afterReturn,Effects.All,returns]
    refine ⟨output,?_,frame,?_,?_,?_,?_,?_,?_,?_⟩
    · intro offset small
      change Mem.loadInt current.dmem (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=
        some ((source offset).toNat : Int)
      simpa only [output] using copied offset small
    · change (current.regs.rsp+8).toBitVec=d.regs.rsp.toBitVec+8
      rw [stack]
      rfl
    · have preserved := congrArg Reg64s.rbx registers
      exact preserved
    · have preserved := congrArg Reg64s.rbp registers
      exact preserved
    · have preserved := congrArg Reg64s.r12 registers
      exact preserved
    · have preserved := congrArg Reg64s.r13 registers
      exact preserved
    · have preserved := congrArg Reg64s.r14 registers
      exact preserved
    · have preserved := congrArg Reg64s.r15 registers
      exact preserved

end Mochi.Machine.Mread
