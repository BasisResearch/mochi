import MochiMread.SpanFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Fetch precisely the emitted five-byte register-only bit reset. -/
def spanResetFetch (mem : DataMem) (pc : Int64) : Bool :=
  mem.get? pc.toBitVec==some 0x48 &&
  mem.get? (pc.toBitVec+1#64)==some 0x0f &&
  mem.get? (pc.toBitVec+2#64)==some 0xba &&
  mem.get? (pc.toBitVec+3#64)==some 0xf2 &&
  mem.get? (pc.toBitVec+4#64)==some 0x3f

/-- An explicitly decoded bit reset extends the previously checked scalar forms. -/
def spanFallback (state : MachineState) : Effects :=
  if spanResetFetch state.data.dmem state.pc then spanBitResetInstruction state
  else stepWith (fetchWith decodeNumberScalar) state

def spanCpu : MachineState → Option Effects := scalarFallbackCpu spanFallback

def spanMachine : WorldState ProcessWorld → (WorldState ProcessWorld → Prop) → Prop :=
  scalarOutputMachine spanFallback

theorem span_scalar_executor : ReaderScalarExecutor (optionalCpuEngine spanCpu) :=
  scalar_fallback_executor _

theorem span_reset_fetch (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    spanResetFetch mem (base+Int64.ofNat 159)=true := by
  have read (index : Nat) (small : index<5) :
      mem.get? ((base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index)=
        some readerSpanBytes[159+index]! := by
    have selected := code (159+index) (by
        change 159+index<189
        omega)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      using selected
  have first : mem.get? (base+Int64.ofNat 159).toBitVec=some readerSpanBytes[159]! := by
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using read 0 (by decide)
  change mem.get? (base+Int64.ofNat 159).toBitVec=some 0x48 at first
  simp only [spanResetFetch,first,read 1 (by decide),read 2 (by decide),
    read 3 (by decide),read 4 (by decide)]
  rfl

theorem span_reset_scalar_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+Int64.ofNat 159)=none := by
  change fetchAuxWith decodeFillScalar
    (fun index => mem.get? ((base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index)) (base+Int64.ofNat 159) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _
    (fun index => (readerSpanBytes.drop 159)[index]?) (base+Int64.ofNat 159) 15 [] (by
      intro index small
      have bounded : 159+index<readerSpanBytes.length := by
        change index<15 at small
        change 159+index<189
        omega
      have selected := code (159+index) bounded
      have address : (base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (159+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
        getElem!_pos readerSpanBytes (159+index) bounded])]
  rfl

theorem span_reset_divide_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    divide64Fetch mem (base+Int64.ofNat 159)=none := by
  change divide64FetchAux
    (fun index => mem.get? ((base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (readerSpanBytes.drop 159)[index]?) 15 [] (by
    intro index small
    have bounded : 159+index<readerSpanBytes.length := by
        change index<15 at small
        change 159+index<189
        omega
    have selected := code (159+index) bounded
    have address : (base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (159+index) := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
      getElem!_pos readerSpanBytes (159+index) bounded])]
  rfl

/-- Loaded current bytes select the Intel bit-reset effect after old dispatch rejects them. -/
theorem span_reset_cpu (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes) :
    optionalCpuEngine spanCpu ⟨data,base+Int64.ofNat 159⟩=spanBitResetInstruction ⟨data,base+Int64.ofNat 159⟩ := by
  have scalar := span_reset_scalar_rejected data.dmem base code
  have division := span_reset_divide_rejected data.dmem base code
  have first : data.dmem.get? (base+Int64.ofNat 159).toBitVec=some readerSpanBytes[159]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using code 159 (by decide)
  change data.dmem.get? (base+Int64.ofNat 159).toBitVec=some 0x48 at first
  have noSyscall : Syscall.fetch data.dmem (base+Int64.ofNat 159)=false := by
    unfold Syscall.fetch
    rw [first]
    rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+Int64.ofNat 159⟩=
      stepWith fetchFillScalar ⟨data,base+Int64.ofNat 159⟩ := by
    apply step_fill_using_scalar
    all_goals rw [first]; decide
  have ordinary : stepReader ⟨data,base+Int64.ofNat 159⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  simp only [spanCpu,optionalCpuEngine,scalarFallbackCpu,kernelCpu,scalar,division,
    noSyscall,Bool.false_eq_true,↓reduceIte,ordinary,spanFallback,span_reset_fetch _ _ code]

/-- The actual bit reset composes with every continuation and retains its fuel. -/
theorem span_reset_exec (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop) (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+Int64.ofNat 159≠stop)
    (next : (spanBitResetInstruction ⟨data,base+Int64.ofNat 159⟩).All
      (runsWith (optionalCpuEngine spanCpu) stop post fuel)) :
    runsWith (optionalCpuEngine spanCpu) stop post (fuel+1) ⟨data,base+Int64.ofNat 159⟩ := by
  apply runsWith_summary outside
  simpa only [span_reset_cpu data base code] using next

/-- Every established live Linux output transition retains its full contract. -/
theorem span_output_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : outputMachine state post) : spanMachine state post :=
  scalar_output_step_refines _ state post completed

theorem span_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine spanCpu) stop post fuel cpu) :
    Eventually spanMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world)
      ⟨cpu,world⟩ := runsWith_scalar_output_world _ stop post fuel cpu world live completed

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_scalar_executor
#print axioms Mochi.Machine.Mread.span_reset_fetch
#print axioms Mochi.Machine.Mread.span_reset_scalar_rejected
#print axioms Mochi.Machine.Mread.span_reset_divide_rejected
#print axioms Mochi.Machine.Mread.span_reset_cpu
#print axioms Mochi.Machine.Mread.span_reset_exec
#print axioms Mochi.Machine.Mread.span_output_step
#print axioms Mochi.Machine.Mread.span_cpu_block_world
