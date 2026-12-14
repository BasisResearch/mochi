import MochiMread.FillTailComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- The leading vector store changes exactly its first 32 destination bytes. -/
theorem fill_leading_window_load (mem : DataMem) (destination : BitVec 64) (byte : UInt8)
    (count offset : Nat) (fits : count < 2^64) (wide : 32 ≤ count) (small : offset < count) :
    Mem.loadInt (Mem.storeInt mem destination 32 (byte.toBitVec.replicate 32).toInt)
      (destination+BitVec.ofNat 64 offset) 1=
        if offset < 32 then some (byte.toNat : Int)
        else Mem.loadInt mem (destination+BitVec.ofNat 64 offset) 1 := by
  by_cases headChunk : offset < 32
  · rw [ite_eq_left headChunk]
    exact repeated_byte_load mem destination byte 32 offset (by decide) headChunk
  · rw [ite_eq_right headChunk]
    have other := load_store_offsets_disjoint mem destination 0 offset 32 1
      (byte.toBitVec.replicate 32).toInt (by omega) (by omega) (by omega)
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using other

/-- The optional leading vector and the unrolled loop fill every aligned block. -/
theorem fill_vector_all (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (len fuel : Nat)
    (byte : UInt8) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [57,61,65,68,70,80,84,88,93,96] → base+.ofNat offset ≠ stop)
    (bound : len < 2^64) (positive : 0 < len) (blocks : len%32=0)
    (counter : data.regs.rdx=data.regs.rdi)
    (endpoint : data.regs.r8.toBitVec=data.regs.rdi.toBitVec+BitVec.ofNat 64 len)
    (lanes : data.zmms.get (.ymm .mm0)=byte.toBitVec.replicate 32)
    (writable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      current.zmms=data.zmms → current.regs={data.regs with rdx := current.regs.rdx} →
      current.regs.rdx.toBitVec=data.regs.rdi.toBitVec+BitVec.ofNat 64 len →
      (∀ offset, offset < len → Mem.loadInt current.dmem
        (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int)) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+98⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5*len+5)
      ⟨data,base+(if len/32%2=0 then 80 else 57)⟩ := by
  have wide : 32 ≤ len := by omega
  by_cases even : len/32%2=0
  · simp only [even,↓reduceIte]
    have count : 64*(len/64)=len := by omega
    apply runsWith_fuel_mono (n := fuel+5*(len/64)) (by omega)
    refine fill_vector_loop owned (len/64) data base stop data.regs.rdi.toBitVec len 0 fuel byte post
      code codeOwned disjoint ?_ bound ?_ endpoint positive (by omega) lanes writable ?_ ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega
    · simp only [counter,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
    · intro offset small
      omega
    · intro final frame finalVectors finalRegisters finalCounter finalCopied
      apply resume final frame finalVectors finalRegisters finalCounter
      have destination : final.regs.rdi=data.regs.rdi := by rw [finalRegisters]
      simpa only [destination] using finalCopied
  · simp only [even,↓reduceIte]
    have odd : len/32%2=1 := by omega
    obtain ⟨old,slot⟩ := writable_word_of_bytes data.dmem data.regs.rdi.toBitVec 32 (by
      intro offset small
      exact writable offset (by omega))
    apply runsWith_fuel_mono (n := (fuel+5*len)+5) (by omega)
    refine fill_leading_block owned data base stop (byte.toBitVec.replicate 32) old (fuel+5*len) post
      code codeOwned ?_ ?_ lanes slot ?_
    · intro address member offset small
      exact disjoint address member offset (by omega)
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega
    · intro leading memory vectors registers frame
      have nextCounter : leading.regs.rdx.toBitVec=data.regs.rdi.toBitVec+32#64 := by
        rw [registers]
        rfl
      have selectedByte (offset : Nat) (small : offset < len) :
          Mem.loadInt leading.dmem (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=
            if offset < 32 then some (byte.toNat : Int)
            else Mem.loadInt data.dmem (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1 := by
        rw [memory]
        exact fill_leading_window_load _ _ _ len offset bound wide small
      have copied : ∀ offset, offset < 32 → Mem.loadInt leading.dmem
          (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := by
        intro offset small
        rw [selectedByte offset (by omega),ite_eq_left small]
      have last : data.regs.r8.toBitVec=data.regs.rdi.toBitVec+32#64 ↔ len=32 := by
        rw [endpoint]
        constructor
        · intro equal
          apply Classical.byContradiction
          intro different
          exact (offset_address_ne data.regs.rdi.toBitVec len 32 bound (by decide) different) equal
        · intro equal
          rw [equal]
      simp only [last]
      by_cases done : len=32
      · simp only [done,↓reduceIte]
        apply runsWith_fuel_mono (n := fuel) (by omega)
        apply resume leading frame vectors
        · rw [registers]
        · simpa only [done] using nextCounter
        · have destination : leading.regs.rdi=data.regs.rdi := by rw [registers]
          simpa only [done,destination] using copied
      · simp only [done,↓reduceIte]
        have count : 32+64*((len-32)/64)=len := by omega
        apply runsWith_fuel_mono (n := fuel+5*((len-32)/64)) (by omega)
        refine fill_vector_loop owned ((len-32)/64) leading base stop data.regs.rdi.toBitVec len 32 fuel byte post
          (bytesAt_frame frame codeOwned code) codeOwned disjoint ?_ bound nextCounter ?_ (by omega)
          count ?_ ?_ copied ?_
        · intro offset member
          apply outside
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
          omega
        · rw [registers]
          exact endpoint
        · rw [vectors]
          exact lanes
        · intro offset small
          rw [selectedByte offset small]
          split
          · exact ⟨byte.toNat,rfl⟩
          · exact writable offset small
        · intro final finalFrame finalVectors finalRegisters finalCounter finalCopied
          apply resume final
          · intro address member
            exact (finalFrame address member).trans (frame address member)
          · exact finalVectors.trans vectors
          · simpa only [registers] using finalRegisters
          · exact finalCounter
          · have destination : final.regs.rdi=data.regs.rdi := by rw [finalRegisters,registers]
            simpa only [destination] using finalCopied

end Mochi.Machine.Mread
