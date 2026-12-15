import MochiMread.TextTouched
import MochiMread.TextAdviceSetup

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The actual advice-loop entry selects the empty table or its first descriptor. -/
theorem text_latin_advice_begin_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ offset : Nat, offset∈[122,130,137,142] → base+.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2117992).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbx := (base+2118016).toUInt64,rdx := 4} →
      runsWith execute stop post fuel ⟨current,base+(if count=0 then 175 else 144)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+122⟩ := by
  apply text_latin_advice_count_exec execute executor data base stop count (fuel+3) post code
    (outside 122 (by decide)) word
  intro counted countMemory countVectors countRegisters countFlag
  apply text_latin_advice_setup_exec execute executor counted base stop (fuel+1) post
    (by simpa only [countMemory] using code)
    ⟨outside 130 (by decide),outside 137 (by decide)⟩
  intro prepared memory vectors registers flags
  apply text_latin_advice_empty_guard_exec execute executor prepared base stop fuel post
    (by simpa only [memory,countMemory] using code) (outside 142 (by decide))
  have empty : (prepared.status.zf=true) ↔ count=0 := by
    rw [flags,countFlag,beq_iff_eq]
    constructor
    · exact UInt64.toBitVec_inj.mp
    · intro zero
      rw [zero]
      rfl
  have next := resume prepared (memory.trans countMemory) (vectors.trans countVectors)
    (by rw [registers,countRegisters])
  simpa only [empty] using next

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_begin_exec
