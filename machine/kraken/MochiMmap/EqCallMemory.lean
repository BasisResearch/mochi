import MochiMmap.EqPayloadSpec

namespace Mochi.Machine.Mmap

/-- Caller-supplied RAM and ABI resources at a point with the shim's forty-byte
stack reservation active. These assumptions describe the call environment. -/
structure EqCallMemory (owned : BitVec 64 → Prop) (available : DataMem → Prop)
    (d : MachineData) (base : Int64) : Prop where
  slot : ∃ saved : Int, Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved
  disjoint : ∀ p, owned p → ∀ j, j < 8 →
    p ≠ (d.regs.rsp.toBitVec-8#64)+BitVec.ofNat 64 j
  resource : available (eqCallData d base).dmem
  alignment : (eqCallData d base).regs.rsp.toNat % 16 = 8
  code : ∀ j, j < eqSuffixBytes.length → owned ((base+216).toBitVec+BitVec.ofNat 64 j)
  returnAddress : ∀ j, j < 8 → owned ((d.regs.rsp+40).toBitVec+BitVec.ofNat 64 j)

/-- Read-only shim blocks preserve all of these call-resource premises. -/
theorem EqCallMemory.frame {owned : BitVec 64 → Prop} {available : DataMem → Prop}
    {d e : MachineData} {base : Int64} (h : EqCallMemory owned available d base)
    (hf : WordFrame d e) : EqCallMemory owned available e base := by
  refine ⟨?_,?_,?_,?_,h.code,?_⟩
  · simpa only [hf.memory,hf.stack] using h.slot
  · simpa only [hf.stack] using h.disjoint
  · simpa only [eqCallData,hf.memory,hf.stack] using h.resource
  · simpa only [eqCallData,hf.stack] using h.alignment
  · simpa only [hf.stack] using h.returnAddress

end Mochi.Machine.Mmap
