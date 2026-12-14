import MochiMread.NumberPrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The real entry constant and RBX push retain the exact original register word in its stack slot. -/
theorem put_number_save_exec (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base ≠ stop ∧ base+10 ≠ stop)
    (writable : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.rsp.toBitVec-8#64) 8 data.regs.rbx.toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs={data.regs with rsp := data.regs.rsp-8,r9 := 14757395258967641293} →
      runsWith (optionalCpuEngine numberCpu) stop post fuel ⟨current,base+11⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+2) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step number_scalar_executor outside.1
    (by simpa only [Int64.add_zero] using put_number_original_fetch_0 data.dmem base code) ?_
  simp_mmap_at
  let constantData : MachineData := {data with regs := {data.regs with r9 := 14757395258967641293}}
  change runsWith (optionalCpuEngine numberCpu) stop post (fuel+1) ⟨constantData,base+10⟩
  apply push_continue (optionalCpuEngine numberCpu) (fetchWith decodeNumberScalar)
    constantData (base+10) stop 1 fuel .rbx old post
    (by
      change optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeNumberScalar)))
        ⟨constantData,base+10⟩=stepWith (fetchWith decodeNumberScalar) ⟨constantData,base+10⟩
      simpa only [show (Int64.ofNat 10 : Int64)=10 by rfl] using
        put_number_fallback (stepWith (fetchWith decodeNumberScalar)) constantData base 10 (by decide) code)
    outside.2 (put_number_fetch_10 constantData.dmem base code) writable
  simp only [Int64.add_assoc,show (Int64.ofNat 1 : Int64)=1 by rfl,show (10+1 : Int64)=11 by rfl]
  refine resume (pushedData constantData .rbx) rfl rfl ?_
  simp only [constantData,pushedData,Reg64s.get64,Reg64s.set64]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_save_exec
