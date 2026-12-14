import MochiMread.NumberOutputLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual POP and RET restore the saved RBX word and consume both native stack words. -/
theorem put_number_return_tail_exec (data : MachineData) (base stop : Int64) (saved : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base+195 ≠ stop ∧ base+196 ≠ stop)
    (savedSlot : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some saved)
    (returnSlot : Mem.loadInt data.dmem (data.regs.rsp+8).toBitVec 8=some stop.toInt)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with rsp := data.regs.rsp+16,rbx := UInt64.ofBitVec (BitVec.ofInt 64 saved)} →
      post ⟨current,stop⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+2) ⟨data,base+195⟩ := by
  apply pop_continue (optionalCpuEngine numberCpu) (fetchWith decodeNumberScalar) data (base+195) stop
    1 (fuel+1) .rbx saved post
    (by
      change optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeNumberScalar)))
        ⟨data,base+195⟩=stepWith (fetchWith decodeNumberScalar) ⟨data,base+195⟩
      simpa only [show (Int64.ofNat 195 : Int64)=195 by rfl] using
        put_number_fallback (stepWith (fetchWith decodeNumberScalar)) data base 195 (by decide) code)
    outside.1 (put_number_fetch_195 data.dmem base code) savedSlot
  simp only [Int64.add_assoc,show (Int64.ofNat 1 : Int64)=1 by rfl,show (195+1 : Int64)=196 by rfl]
  let popped := poppedData data .rbx (BitVec.ofInt 64 saved)
  have loaded : Mem.loadInt popped.dmem popped.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [popped,poppedData,Reg64s.get64,Reg64s.set64,UInt64.toBitVec_add,
      show (8 : UInt64).toBitVec=8#64 by rfl] using returnSlot
  refine runsWith_reader_scalar_step number_scalar_executor outside.2
    (put_number_original_fetch_196 popped.dmem base code) ?_
  simp_mmap_at
  dsimp only [popped] at loaded
  simp only [loaded,Effects.All,Int64.ofBitVec_toBitVec,Int64.ofInt_toInt]
  apply runsWith_stop (optionalCpuEngine numberCpu) stop post fuel _ rfl
  refine resume _ rfl rfl ?_
  simp only [popped,poppedData,Reg64s.get64,Reg64s.set64]
  have stack : UInt64.ofBitVec (data.regs.rsp.toBitVec+8#64)+8=data.regs.rsp+16 := by
    apply UInt64.toBitVec_inj.mp
    change data.regs.rsp.toBitVec+8#64+8#64=data.regs.rsp.toBitVec+16#64
    rw [BitVec.add_assoc]
    rfl
  simp only [stack]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_return_tail_exec
