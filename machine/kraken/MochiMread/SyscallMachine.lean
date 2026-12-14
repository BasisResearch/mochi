import MochiMread.FlushLoopCpu
import MochiMmap.World

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Existing reader instructions retain their effects. Current SYSCALL bytes
reach the external-world interface after the ordinary decoders reject them. -/
def kernelCpu (state : MachineState) : Option Effects :=
  match fetchFillScalar state.data.dmem state.pc with
  | some _ => some (stepReader state)
  | none => match divide64Fetch state.data.dmem state.pc with
    | some _ => some (stepReader state)
    | none => if fetch state.data.dmem state.pc then none else some (stepReader state)

/-- Scalar execution is exactly the existing instruction engine. -/
theorem kernel_cpu_scalar (data : MachineData) (pc : Int64) (decoded : Decoded)
    (fetched : fetchFillScalar data.dmem pc=some decoded) :
    optionalCpuEngine kernelCpu ⟨data,pc⟩=stepWith fetchFillScalar ⟨data,pc⟩ := by
  simp only [optionalCpuEngine,kernelCpu,fetched]
  exact ReaderScalarExecutor.reader.scalar data pc decoded fetched

/-- The existing unsigned division execution is retained. -/
theorem kernel_cpu_divide (data : MachineData) (pc : Int64) (decoded : Divide64Decoded)
    (scalar : fetchFillScalar data.dmem pc=none)
    (fetched : divide64Fetch data.dmem pc=some decoded) :
    optionalCpuEngine kernelCpu ⟨data,pc⟩=divide64Instruction decoded ⟨data,pc⟩ := by
  simp only [optionalCpuEngine,kernelCpu,scalar,fetched]
  exact ReaderScalarExecutor.reader.divide data pc decoded scalar fetched

/-- Every existing parameterized scalar block runs in the world-capable reader. -/
theorem kernel_scalar_executor : ReaderScalarExecutor (optionalCpuEngine kernelCpu) :=
  ⟨kernel_cpu_scalar,kernel_cpu_divide⟩

/-- Current bytes outside SYSCALL retain the complete prior reader engine. -/
theorem kernel_cpu_pure (state : MachineState) (ordinary : fetch state.data.dmem state.pc=false) :
    kernelCpu state=some (stepReader state) := by
  cases scalar : fetchFillScalar state.data.dmem state.pc with
  | some decoded => simp only [kernelCpu,scalar]
  | none =>
    cases division : divide64Fetch state.data.dmem state.pc with
    | some decoded => simp only [kernelCpu,scalar,division]
    | none => simp only [kernelCpu,scalar,division,ordinary,Bool.false_eq_true,↓reduceIte]

/-- A rejected ordinary decode and the real current opcode select the kernel boundary. -/
theorem kernel_cpu_syscall (state : MachineState)
    (scalar : fetchFillScalar state.data.dmem state.pc=none)
    (division : divide64Fetch state.data.dmem state.pc=none)
    (opcode : fetch state.data.dmem state.pc=true) : kernelCpu state=none := by
  simp only [kernelCpu,scalar,division,opcode,↓reduceIte]

theorem divide64_fetch_read_congr (first second : Nat → Option UInt8)
    (fuel : Nat) (bytes : List UInt8)
    (same : ∀ index, index < bytes.length+fuel → first index=second index) :
    divide64FetchAux first fuel bytes=divide64FetchAux second fuel bytes := by
  induction fuel generalizing bytes with
  | zero => simp only [divide64FetchAux]
  | succ fuel induction =>
    cases decoded : divide64Exact bytes with
    | some instruction => simp only [divide64FetchAux,decoded]
    | none =>
      simp only [divide64FetchAux,decoded]
      rw [same bytes.length (by omega)]
      cases read : second bytes.length with
      | none => rfl
      | some byte =>
        apply induction
        intro index small
        apply same
        simp only [List.length_append,List.length_singleton] at small
        omega

/-- The actual syscall byte pair is rejected by the existing scalar decoder. -/
theorem flush_scalar_rejected_43 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) : fetchFillScalar mem (base+43)=none := by
  change fetchAuxWith decodeFillScalar (fun index => mem.get? ((base+43).toBitVec+BitVec.ofNat 64 index)) (base+43) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _ (fun index => (flushBytes.drop 43)[index]?) (base+43) 15 [] (by
    intro index small
    have bounded : 43+index < flushBytes.length := by
      change index < 15 at small
      change 43+index < 84
      omega
    have selected := code (43+index) bounded
    have address : (base+43).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (43+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos flushBytes (43+index) bounded])]
  rfl

/-- The actual syscall byte pair is rejected by the existing divide decoder. -/
theorem flush_divide_rejected_43 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) : divide64Fetch mem (base+43)=none := by
  change divide64FetchAux (fun index => mem.get? ((base+43).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (flushBytes.drop 43)[index]?) 15 [] (by
    intro index small
    have bounded : 43+index < flushBytes.length := by
      change index < 15 at small
      change 43+index < 84
      omega
    have selected := code (43+index) bounded
    have address : (base+43).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (43+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos flushBytes (43+index) bounded])]
  rfl

/-- The real syscall at offset 43 reaches the world dispatcher from its current bytes. -/
theorem kernel_cpu_flush_43 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec flushBytes) : kernelCpu ⟨data,base+43⟩=none := by
  exact kernel_cpu_syscall _ (flush_scalar_rejected_43 data.dmem base code)
    (flush_divide_rejected_43 data.dmem base code) (flush_syscall_fetch_43 data.dmem base code)

/-- The actual syscall byte pair is rejected by the existing scalar decoder. -/
theorem flush_scalar_rejected_65 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) : fetchFillScalar mem (base+65)=none := by
  change fetchAuxWith decodeFillScalar (fun index => mem.get? ((base+65).toBitVec+BitVec.ofNat 64 index)) (base+65) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _ (fun index => (flushBytes.drop 65)[index]?) (base+65) 15 [] (by
    intro index small
    have bounded : 65+index < flushBytes.length := by
      change index < 15 at small
      change 65+index < 84
      omega
    have selected := code (65+index) bounded
    have address : (base+65).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (65+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos flushBytes (65+index) bounded])]
  rfl

/-- The actual syscall byte pair is rejected by the existing divide decoder. -/
theorem flush_divide_rejected_65 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) : divide64Fetch mem (base+65)=none := by
  change divide64FetchAux (fun index => mem.get? ((base+65).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (flushBytes.drop 65)[index]?) 15 [] (by
    intro index small
    have bounded : 65+index < flushBytes.length := by
      change index < 15 at small
      change 65+index < 84
      omega
    have selected := code (65+index) bounded
    have address : (base+65).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (65+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos flushBytes (65+index) bounded])]
  rfl

/-- The real syscall at offset 65 reaches the world dispatcher from its current bytes. -/
theorem kernel_cpu_flush_65 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec flushBytes) : kernelCpu ⟨data,base+65⟩=none := by
  exact kernel_cpu_syscall _ (flush_scalar_rejected_65 data.dmem base code)
    (flush_divide_rejected_65 data.dmem base code) (flush_syscall_fetch_65 data.dmem base code)

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- Process output and the terminal exit status. -/
structure ProcessWorld where
  output : OutputWorld
  status : Option Nat

/-- A returning syscall resumes its next PC. Exit retains its instruction PC
and marks the process terminal in the external state. -/
def completeKernel (before : MachineState) : LinuxOutcome → WorldState ProcessWorld
  | .returned cpu output => ⟨cpu,⟨output,none⟩⟩
  | .exited status output => ⟨before,⟨output,some status⟩⟩

/-- A current SYSCALL has an inhabited admitted entry and kernel outcome.
Every admitted full-flags/configuration realization must establish the postcondition. -/
def outputExternal (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  fetch state.cpu.data.dmem state.cpu.pc=true ∧
  (∃ input : Input OutputWorld,
    input.state=state.cpu ∧ input.pending=state.world.output ∧ Admitted input) ∧
  ∀ input : Input OutputWorld, input.state=state.cpu → input.pending=state.world.output → Admitted input →
    (∃ outcome, LinuxOutput input outcome) ∧
    ∀ outcome, LinuxOutput input outcome → post (completeKernel state.cpu outcome)

/-- CPU effects and the explicit kernel interface share the existing world dispatcher. -/
def outputMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu kernelCpu outputExternal state post

/-- A terminal process has no further modeled instruction or syscall step. -/
theorem output_machine_halted (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (status : Nat) (halted : state.world.status=some status) : ¬outputMachine state post := by
  intro step
  have live := step.1
  rw [halted] at live
  cases live

/-- Existing finite CPU blocks lift while retaining their fixed live output state. -/
theorem runsWith_output_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine kernelCpu) stop post fuel cpu) :
    Eventually outputMachine
      (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · simp only [runsWith,reached,↓reduceIte] at completed
  | succ fuel induction =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · have next : (optionalCpuEngine kernelCpu cpu).All
          (runsWith (optionalCpuEngine kernelCpu) stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      apply step_cps
      refine ⟨live,?_⟩
      apply worldWithCpu_step kernelCpu outputExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

/-- The completed empty-buffer machine proof runs in the live Linux output world. -/
theorem flush_empty_world (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (codeOwned : ∀ index, index < flushBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121888).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,72,83] → base+.ofNat offset ≠ stop)
    (empty : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some 0)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    Eventually outputMachine (fun final => final.cpu.pc=stop ∧
      U8Result {data with dmem := Mem.storeInt data.dmem (base+2121888).toBitVec 8 0}
        data.regs.rax final.cpu ∧ final.world=world) ⟨⟨data,base⟩,world⟩ := by
  exact runsWith_output_world stop _ 5 ⟨data,base⟩ world live
    (flush_empty_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor owned data base stop
      code codeOwned stackOwned disjoint outside empty returnWord)

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- The current CPU and output snapshot have an inhabited admitted entry. -/
theorem output_admission (state : MachineState) (output : OutputWorld) (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0 ≤ state.pc.toInt ∧ state.pc.toInt+2 < 2^47)
    (target : config.lstar.toNat < 2^47 ∨ 2^64-2^47 ≤ config.lstar.toNat) :
    ∃ input : Input OutputWorld, input.state=state ∧ input.pending=output ∧ Admitted input :=
  ⟨⟨state,flagsForStatus state.data.status,config,output⟩,rfl,rfl,
    syscall_input_admitted output state config mode user target⟩

/-- The actual write instruction executes all modeled kernel replies with current arguments. -/
theorem output_write_step (data : MachineData) (base : Int64) (world : ProcessWorld)
    (post : WorldState ProcessWorld → Prop)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (number : data.regs.rax=1)
    (admission : ∃ input : Input OutputWorld,
      input.state=⟨data,base+43⟩ ∧ input.pending=world.output ∧ Admitted input)
    (next : ∀ input : Input OutputWorld, input.state=⟨data,base+43⟩ →
      input.pending=world.output → Admitted input →
      ∀ outcome, LinuxOutput input outcome → post (completeKernel ⟨data,base+43⟩ outcome)) :
    outputMachine ⟨⟨data,base+43⟩,world⟩ post := by
  refine ⟨live,?_⟩
  simp only [worldWithCpu,kernel_cpu_flush_43 data base code]
  refine ⟨flush_syscall_fetch_43 data.dmem base code,admission,?_⟩
  intro input current pending mode
  refine ⟨linux_output_write_available input ?_,next input current pending mode⟩
  simpa only [current] using number

/-- The real exit_group(3) syscall makes the output process terminal. -/
theorem output_exit_three_step (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (number : data.regs.rax=231) (status : data.regs.rdi=3)
    (admission : ∃ input : Input OutputWorld,
      input.state=⟨data,base+65⟩ ∧ input.pending=world.output ∧ Admitted input) :
    outputMachine ⟨⟨data,base+65⟩,world⟩
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output) := by
  refine ⟨live,?_⟩
  simp only [worldWithCpu,kernel_cpu_flush_65 data base code]
  refine ⟨flush_syscall_fetch_65 data.dmem base code,admission,?_⟩
  intro input current pending mode
  refine ⟨linux_output_exit_available input ?_,?_⟩
  · simpa only [current] using number
  · intro outcome transition
    cases transition with
    | writeSuccess fd chunk rcx r11 flags callNumber =>
      have impossible : (231 : UInt64)=1 := by simpa only [current,number] using callNumber
      exact False.elim ((by decide : (231 : UInt64) ≠ 1) impossible)
    | writeError errno rcx r11 flags callNumber =>
      have impossible : (231 : UInt64)=1 := by simpa only [current,number] using callNumber
      exact False.elim ((by decide : (231 : UInt64) ≠ 1) impossible)
    | exitGroup callNumber =>
      change some (input.state.data.regs.rdi.toNat%256)=some 3 ∧ input.pending=world.output
      constructor
      · rw [current]
        change some (data.regs.rdi.toNat%256)=some 3
        rw [status]
        rfl
      · exact pending

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- Every accepted output-world transition has an inhabited successor postcondition. -/
theorem output_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : outputMachine state post) : ∃ final, post final := by
  obtain ⟨live,dispatch⟩ := step
  cases selected : kernelCpu state.cpu with
  | some effects =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨cpu,result⟩ := effects_all_witness effects _ dispatch
    exact ⟨⟨cpu,state.world⟩,result⟩
  | none =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨opcode,⟨input,current,pending,mode⟩,replies⟩ := dispatch
    obtain ⟨⟨outcome,transition⟩,results⟩ := replies input current pending mode
    exact ⟨completeKernel state.cpu outcome,results outcome transition⟩

/-- A completed output-world proof supplies a real final-state witness. -/
theorem output_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually outputMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := output_machine_witness initial middle transition
    exact induction next result

end Mochi.Machine.Mread.Syscall
