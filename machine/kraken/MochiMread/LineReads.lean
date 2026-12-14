import MochiMread.LineGuards

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The end-word CALL, the actual two-instruction callee and the return branch compose exactly. -/
theorem reader_line_word_52_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 offset))
    (readOwned : ∀ offset, offset < 8 → owned
      (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : base+52 ≠ stop ∧ base+57 ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+57)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value)} →
      runsWith execute stop post fuel ⟨current,base+110⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+52⟩ := by
  apply runsWith_fuel_mono (n := ((fuel+1)+2)+1) (by omega)
  refine reader_line_call_52_exec execute executor data base stop old ((fuel+1)+2) post code outside.1 slot ?_
  let called := nearCallData data (base+57)
  have frame : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address :=
    nearCallData_memory owned data (base+57) disjoint
  have codeAfter := bytesAt_frame frame codeOwned code
  have helperAfter := bytesAt_frame frame helperOwned helper
  obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC data (base+57)
  refine rows_word_continue_encoded_exec execute executor called (base-1696) (base+57) stop value
    returnValue (fuel+1) post helperAfter helperOutside ?_ returnLoaded encoded ?_
  · change Mem.loadInt called.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value
    rw [loadInt_frame _ 8 frame readOwned]
    exact readable
  · intro loaded memory vectors registers
    refine reader_line_jump_57_exec execute executor loaded base stop fuel post
      (by simpa only [memory] using codeAfter) outside.2 ?_
    apply resume
    · exact memory
    · simpa only [called,nearCallData,eqCallData] using vectors
    · simp only [registers,called,nearCallData,eqCallData,UInt64.sub_add_cancel]

/-- The start-word CALL, the actual two-instruction callee and the return branch compose exactly. -/
theorem reader_line_word_168_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 offset))
    (readOwned : ∀ offset, offset < 8 → owned
      (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : base+168 ≠ stop ∧ base+173 ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+173)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value)} →
      runsWith execute stop post fuel ⟨current,base+86⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+168⟩ := by
  apply runsWith_fuel_mono (n := ((fuel+1)+2)+1) (by omega)
  refine reader_line_call_168_exec execute executor data base stop old ((fuel+1)+2) post code outside.1 slot ?_
  let called := nearCallData data (base+173)
  have frame : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address :=
    nearCallData_memory owned data (base+173) disjoint
  have codeAfter := bytesAt_frame frame codeOwned code
  have helperAfter := bytesAt_frame frame helperOwned helper
  obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC data (base+173)
  refine rows_word_continue_encoded_exec execute executor called (base-1696) (base+173) stop value
    returnValue (fuel+1) post helperAfter helperOutside ?_ returnLoaded encoded ?_
  · change Mem.loadInt called.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value
    rw [loadInt_frame _ 8 frame readOwned]
    exact readable
  · intro loaded memory vectors registers
    refine reader_line_jump_173_exec execute executor loaded base stop fuel post
      (by simpa only [memory] using codeAfter) outside.2 ?_
    apply resume
    · exact memory
    · simpa only [called,nearCallData,eqCallData] using vectors
    · simp only [registers,called,nearCallData,eqCallData,UInt64.sub_add_cancel]

/-- Every end-word path reaches the output block through the real guards and linked load. -/
theorem reader_line_end_read_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size payload : UInt64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 offset))
    (readOwned : data.regs.rsi.toNat+8 ≤ size.toNat → ∀ offset, offset < 8 →
      owned (payload.toBitVec+data.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 194 → base+.ofNat offset ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int))
    (readable : data.regs.rsi.toNat+8 ≤ size.toNat →
      Mem.loadInt data.dmem (payload.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(if data.regs.rsi.toNat+8 ≤ size.toNat then (nearCallData data (base+57)).dmem else data.dmem) →
      current.zmms=data.zmms →
      current.regs={data.regs with
        rax := if data.regs.rsi.toNat+8 ≤ size.toNat then UInt64.ofBitVec (BitVec.ofInt 64 value) else 0,
        rdi := if data.regs.rsi.toNat+8 ≤ size.toNat then payload else data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+110⟩) :
    runsWith execute stop post (fuel+11) ⟨data,base+23⟩ := by
  refine reader_line_global_23_exec execute executor data base stop size (fuel+10) post code
    (outside 23 (by decide)) sizeWord ?_
  intro sized sizeMemory sizeVectors sizeRegisters
  have sizedCode : BytesAt sized.dmem base.toBitVec readerLineBytes := by
    simpa only [sizeMemory] using code
  by_cases short : size.toNat ≤ 7
  · have invalid : ¬data.regs.rsi.toNat+8 ≤ size.toNat := by omega
    have next := resume
    simp only [invalid,↓reduceIte] at next
    apply runsWith_fuel_mono (n := (fuel+1)+2) (by omega)
    refine reader_line_end_short_exec execute executor sized base stop (fuel+1) post sizedCode
      ⟨outside 30 (by decide),outside 34 (by decide)⟩ (by simpa only [sizeRegisters] using short) ?_
    intro checked checkedMemory checkedVectors checkedRegisters
    refine reader_line_end_zero_exec execute executor checked base stop fuel post
      (by simpa only [checkedMemory,sizeMemory] using code) (outside 108 (by decide)) ?_
    intro finished memory vectors registers
    apply next finished
    · exact memory.trans (checkedMemory.trans sizeMemory)
    · exact vectors.trans (checkedVectors.trans sizeVectors)
    · rw [registers,checkedRegisters,sizeRegisters]
  · have long : 8 ≤ size.toNat := by omega
    refine reader_line_end_capacity_exec execute executor sized base stop (fuel+5) post sizedCode ?_
      (by simpa only [sizeRegisters] using long) ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · intro checked checkedMemory checkedVectors checkedRegisters
      have checkedCode : BytesAt checked.dmem base.toBitVec readerLineBytes := by
        simpa only [checkedMemory,sizeMemory] using code
      simp only [sizeRegisters]
      by_cases valid : data.regs.rsi.toNat+8 ≤ size.toNat
      · have fits : ¬size.toNat-8 < data.regs.rsi.toNat := by omega
        simp only [fits,↓reduceIte]
        have next := resume
        simp only [valid,↓reduceIte] at next
        refine reader_line_global_45_exec execute executor checked base stop payload (fuel+4) post checkedCode
          (outside 45 (by decide)) (by simpa only [checkedMemory,sizeMemory] using pointerWord) ?_
        intro pointed pointerMemory pointerVectors pointerRegisters
        have pointedMemory : pointed.dmem=data.dmem := pointerMemory.trans (checkedMemory.trans sizeMemory)
        have pointedCode : BytesAt pointed.dmem base.toBitVec readerLineBytes := by
          simpa only [pointedMemory] using code
        have pointedHelper : BytesAt pointed.dmem (base-1696).toBitVec readWordBytes := by
          simpa only [pointedMemory] using helper
        refine reader_line_word_52_exec execute executor owned pointed base stop old value fuel post
          pointedCode pointedHelper codeOwned helperOwned ?_ ?_
          ⟨outside 52 (by decide),outside 57 (by decide)⟩ helperOutside ?_ ?_ ?_
        · intro offset bounded
          simpa only [pointerRegisters,checkedRegisters,sizeRegisters] using readOwned valid offset bounded
        · simpa only [pointerRegisters,checkedRegisters,sizeRegisters] using disjoint
        · simpa only [pointedMemory,pointerRegisters,checkedRegisters,sizeRegisters] using readable valid
        · simpa only [pointedMemory,pointerRegisters,checkedRegisters,sizeRegisters] using slot
        · intro finished memory vectors registers
          apply next finished
          · simpa only [nearCallData,eqCallData,pointedMemory,pointerRegisters,checkedRegisters,sizeRegisters] using memory
          · exact vectors.trans (pointerVectors.trans (checkedVectors.trans sizeVectors))
          · rw [registers,pointerRegisters,checkedRegisters,sizeRegisters]
      · have past : size.toNat-8 < data.regs.rsi.toNat := by omega
        simp only [past,↓reduceIte]
        have next := resume
        simp only [valid,↓reduceIte] at next
        apply runsWith_fuel_mono (n := fuel+1) (by omega)
        refine reader_line_end_zero_exec execute executor checked base stop fuel post checkedCode
          (outside 108 (by decide)) ?_
        intro finished memory vectors registers
        apply next finished
        · exact memory.trans (checkedMemory.trans sizeMemory)
        · exact vectors.trans (checkedVectors.trans sizeVectors)
        · rw [registers,checkedRegisters,sizeRegisters]

/-- The start-word path covers short files, capacity failures and the actual linked load. -/
theorem reader_line_start_read_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size payload offset : UInt64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ index, index < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 index))
    (readOwned : offset.toNat+8 ≤ size.toNat → ∀ index, index < 8 →
      owned (payload.toBitVec+offset.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outside : ∀ pc : Nat, pc < 194 → base+.ofNat pc ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (zeroDefault : data.regs.rax=0)
    (computed : offset=UInt64.ofBitVec (data.regs.rdi.toBitVec*8#64+16#64))
    (sizeWord : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int))
    (readable : offset.toNat+8 ≤ size.toNat →
      Mem.loadInt data.dmem (payload.toBitVec+offset.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(if offset.toNat+8 ≤ size.toNat then (nearCallData data (base+173)).dmem else data.dmem) →
      current.zmms=data.zmms →
      (∃ pointer position : UInt64, current.regs={data.regs with
        rax := if offset.toNat+8 ≤ size.toNat then UInt64.ofBitVec (BitVec.ofInt 64 value) else 0,
        rdi := pointer,rsi := position}) →
      runsWith execute stop post fuel ⟨current,base+86⟩) :
    runsWith execute stop post (fuel+13) ⟨data,base+128⟩ := by
  refine reader_line_global_128_exec execute executor data base stop size (fuel+12) post code
    (outside 128 (by decide)) sizeWord ?_
  intro sized sizeMemory sizeVectors sizeRegisters
  have sizedCode : BytesAt sized.dmem base.toBitVec readerLineBytes := by
    simpa only [sizeMemory] using code
  by_cases short : size.toNat ≤ 7
  · have invalid : ¬offset.toNat+8 ≤ size.toNat := by omega
    have next := resume
    simp only [invalid,↓reduceIte] at next
    apply runsWith_fuel_mono (n := fuel+2) (by omega)
    refine reader_line_start_short_exec execute executor sized base stop fuel post sizedCode
      ⟨outside 135 (by decide),outside 139 (by decide)⟩ (by simpa only [sizeRegisters] using short) ?_
    intro checked memory vectors registers
    apply next checked
    · exact memory.trans sizeMemory
    · exact vectors.trans sizeVectors
    · refine ⟨data.regs.rdi,size,?_⟩
      rw [registers,sizeRegisters,←zeroDefault]
  · have long : 8 ≤ size.toNat := by omega
    refine reader_line_start_capacity_exec execute executor sized base stop offset (fuel+6) post sizedCode ?_
      (by simpa only [sizeRegisters] using long) (by simpa only [sizeRegisters] using computed) ?_
    · intro pc member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · intro checked checkedMemory checkedVectors checkedRegisters
      have checkedCode : BytesAt checked.dmem base.toBitVec readerLineBytes := by
        simpa only [checkedMemory,sizeMemory] using code
      simp only [sizeRegisters]
      by_cases valid : offset.toNat+8 ≤ size.toNat
      · have fits : ¬size.toNat-8 < offset.toNat := by omega
        simp only [fits,↓reduceIte]
        have next := resume
        simp only [valid,↓reduceIte] at next
        refine reader_line_word_offset_exec execute executor checked base stop (fuel+5) post checkedCode
          (outside 158 (by decide)) ?_
        intro moved moveMemory moveVectors moveRegisters
        have movedCode : BytesAt moved.dmem base.toBitVec readerLineBytes := by
          simpa only [moveMemory,checkedMemory,sizeMemory] using code
        refine reader_line_global_161_exec execute executor moved base stop payload (fuel+4) post movedCode
          (outside 161 (by decide)) (by simpa only [moveMemory,checkedMemory,sizeMemory] using pointerWord) ?_
        intro pointed pointerMemory pointerVectors pointerRegisters
        have pointedMemory : pointed.dmem=data.dmem :=
          pointerMemory.trans (moveMemory.trans (checkedMemory.trans sizeMemory))
        have pointedCode : BytesAt pointed.dmem base.toBitVec readerLineBytes := by
          simpa only [pointedMemory] using code
        have pointedHelper : BytesAt pointed.dmem (base-1696).toBitVec readWordBytes := by
          simpa only [pointedMemory] using helper
        refine reader_line_word_168_exec execute executor owned pointed base stop old value fuel post
          pointedCode pointedHelper codeOwned helperOwned ?_ ?_
          ⟨outside 168 (by decide),outside 173 (by decide)⟩ helperOutside ?_ ?_ ?_
        · intro index bounded
          simpa only [pointerRegisters,moveRegisters,checkedRegisters,sizeRegisters] using readOwned valid index bounded
        · simpa only [pointerRegisters,moveRegisters,checkedRegisters,sizeRegisters] using disjoint
        · simpa only [pointedMemory,pointerRegisters,moveRegisters,checkedRegisters,sizeRegisters] using readable valid
        · simpa only [pointedMemory,pointerRegisters,moveRegisters,checkedRegisters,sizeRegisters] using slot
        · intro finished memory vectors registers
          apply next finished
          · simpa only [nearCallData,eqCallData,pointedMemory,pointerRegisters,moveRegisters,checkedRegisters,sizeRegisters] using memory
          · exact vectors.trans (pointerVectors.trans (moveVectors.trans (checkedVectors.trans sizeVectors)))
          · refine ⟨payload,offset,?_⟩
            rw [registers,pointerRegisters,moveRegisters,checkedRegisters,sizeRegisters]
      · have past : size.toNat-8 < offset.toNat := by omega
        simp only [past,↓reduceIte]
        have next := resume
        simp only [valid,↓reduceIte] at next
        apply runsWith_fuel_mono (n := fuel) (by omega)
        apply next checked
        · exact checkedMemory.trans sizeMemory
        · exact checkedVectors.trans sizeVectors
        · refine ⟨offset,size-8,?_⟩
          rw [checkedRegisters,sizeRegisters,←zeroDefault]

end Mochi.Machine.Mread
