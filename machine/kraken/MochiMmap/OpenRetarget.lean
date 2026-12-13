import MochiMmap.ElfOpenRetry
import MochiMmap.ElfOpenInitial

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- A fetched retry loop retains its original runtime resources under equal CPU effects. -/
def OpenRetryContext.retarget (ctx : OpenRetryContext)
    (cpuAfter : MachineState → Option Effects)
    (hWindow : ∀ e : MachineData, ∀ offset,
      offset < (if ctx.large then 44 else 43) →
      optionalCpuEngine cpuAfter ⟨e,ctx.pc+.ofNat offset⟩=
        optionalCpuEngine ctx.cpuStep ⟨e,ctx.pc+.ofNat offset⟩)
    (hQuery : ∀ e : MachineData,
      optionalCpuEngine cpuAfter ⟨e,ctx.queryEntry⟩=
        optionalCpuEngine ctx.cpuStep ⟨e,ctx.queryEntry⟩)
    (hOpen : ∀ e : MachineData, cpuAfter ⟨e,ctx.entry⟩=ctx.cpuStep ⟨e,ctx.entry⟩) :
    OpenRetryContext := by
  refine { ctx with
    cpuStep := cpuAfter
    argsCode := ?_
    callCode := ?_
    resultCode := ?_
    queryCode := ?_
    queryRuntimeCode := ?_
    decisionCode := ?_
    tagCode := ?_
    entryAbsent := ?_
  }
  · intro e offset member bytes
    have bound : offset < (if ctx.large then 44 else 43) := by
      cases h : ctx.large <;> simp [h] at member ⊢ <;> omega
    exact (hWindow e offset bound).trans (ctx.argsCode e offset member bytes)
  · intro e bytes
    have preserved := hWindow e (if ctx.large then 11 else 10) (by cases ctx.large <;> decide)
    have point : optionalCpuEngine cpuAfter ⟨e,ctx.callPC⟩=
        optionalCpuEngine ctx.cpuStep ⟨e,ctx.callPC⟩ := by
      simpa only [←ctx.callPC_eq] using preserved
    exact point.trans (ctx.callCode e bytes)
  · intro e offset member bytes
    have bound : (if ctx.large then 11 else 10)+5+offset < (if ctx.large then 44 else 43) := by
      cases h : ctx.large <;> simp [h] at member ⊢ <;> omega
    have preserved := hWindow e ((if ctx.large then 11 else 10)+5+offset) bound
    have point : optionalCpuEngine cpuAfter ⟨e,(ctx.callPC+5)+.ofNat offset⟩=
        optionalCpuEngine ctx.cpuStep ⟨e,(ctx.callPC+5)+.ofNat offset⟩ := by
      simpa only [ctx.callPC_eq,Int64.ofNat_add,Int64.add_assoc,
        show (Int64.ofNat 5 : Int64)=5 by rfl] using preserved
    exact point.trans (ctx.resultCode e offset member bytes)
  · intro e bytes
    have bound : (if ctx.large then 11 else 10)+11 < (if ctx.large then 44 else 43) := by
      cases ctx.large <;> decide
    have preserved := hWindow e ((if ctx.large then 11 else 10)+11) bound
    have point : optionalCpuEngine cpuAfter ⟨e,ctx.callPC+11⟩=
        optionalCpuEngine ctx.cpuStep ⟨e,ctx.callPC+11⟩ := by
      simpa only [ctx.callPC_eq,Int64.ofNat_add,Int64.add_assoc,
        show (Int64.ofNat 11 : Int64)=11 by rfl] using preserved
    exact point.trans (ctx.queryCode e bytes)
  · intro e
    exact (hQuery e).trans (ctx.queryRuntimeCode e)
  · intro e offset member bytes
    have bound : (if ctx.large then 11 else 10)+11+5+offset < (if ctx.large then 44 else 43) := by
      cases h : ctx.large <;> simp [h] at member ⊢ <;> omega
    have preserved := hWindow e ((if ctx.large then 11 else 10)+11+5+offset) bound
    have point : optionalCpuEngine cpuAfter ⟨e,((ctx.callPC+11)+5)+.ofNat offset⟩=
        optionalCpuEngine ctx.cpuStep ⟨e,((ctx.callPC+11)+5)+.ofNat offset⟩ := by
      simpa only [ctx.callPC_eq,Int64.ofNat_add,Int64.add_assoc,
        show (Int64.ofNat 11 : Int64)=11 by rfl,
        show (Int64.ofNat 5 : Int64)=5 by rfl] using preserved
    exact point.trans (ctx.decisionCode e offset member bytes)
  · intro e offset member bytes
    have bound : (if ctx.large then 11 else 10)+11+16+offset < (if ctx.large then 44 else 43) := by
      cases h : ctx.large <;> simp [h] at member ⊢ <;> omega
    have preserved := hWindow e ((if ctx.large then 11 else 10)+11+16+offset) bound
    have point : optionalCpuEngine cpuAfter ⟨e,((ctx.callPC+11)+16)+.ofNat offset⟩=
        optionalCpuEngine ctx.cpuStep ⟨e,((ctx.callPC+11)+16)+.ofNat offset⟩ := by
      simpa only [ctx.callPC_eq,Int64.ofNat_add,Int64.add_assoc,
        show (Int64.ofNat 11 : Int64)=11 by rfl,
        show (Int64.ofNat 16 : Int64)=16 by rfl] using preserved
    exact point.trans (ctx.tagCode e offset member bytes)
  · intro e
    exact (hOpen e).trans (ctx.entryAbsent e)

/-- First-attempt argument and tag preparation retain their original machine data. -/
theorem OpenInitialInputs.retarget
    (cpuBefore cpuAfter : MachineState → Option Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc : Int64) (inputs : OpenInitialInputs cpuBefore large fsBase d pc)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < (if large then 52 else 51) →
      optionalCpuEngine cpuAfter ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine cpuBefore ⟨e,pc+.ofNat offset⟩) :
    OpenInitialInputs cpuAfter large fsBase d pc := by
  refine { inputs with initialCode := ?_, tagCode := ?_ }
  · intro e offset member bytes
    have bound : offset < (if large then 52 else 51) := by
      cases large <;> simp_all <;> omega
    exact (hWindow e offset bound).trans (inputs.initialCode e offset member bytes)
  · intro e offset member bytes
    have bound : (if large then 46 else 45)+offset < (if large then 52 else 51) := by
      cases large <;> simp_all <;> omega
    have preserved := hWindow e ((if large then 46 else 45)+offset) bound
    have point : optionalCpuEngine cpuAfter ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat offset⟩=
        optionalCpuEngine cpuBefore ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat offset⟩ := by
      simpa only [Int64.ofNat_add,Int64.add_assoc] using preserved
    exact point.trans (inputs.tagCode e offset member bytes)

end Mochi.Machine.Mmap
