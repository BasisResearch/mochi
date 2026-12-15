import MochiMread.TextPackedStores

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The signed native cell test uses exactly the unchanged not-UTF-8 flag. -/
theorem text_cell_latin_flag (value : UInt64) :
    value.toBitVec.msb=(value.toNat/Mochi.Disk.R2.Read.flagB%2==1) := by
  rw [BitVec.msb_eq_decide]
  change decide (2^63≤value.toNat)=(value.toNat/2^63%2==1)
  have bounded := value.toBitVec.isLt
  simp only [UInt64.toNat_toBitVec] at bounded
  by_cases high : 2^63≤value.toNat
  · have quotient : value.toNat/2^63=1 := by omega
    simp only [high,decide_true,quotient]
    rfl
  · have quotient : value.toNat/2^63=0 := by omega
    simp only [high,decide_false,quotient]
    rfl

/-- The real TEST/JNS chooses the Latin-1 body or the raw-slice tail without changing data. -/
theorem text_latin_branch_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+53≠stop ∧ base+56≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.rdi.toBitVec.msb then 62 else 414)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+53⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1
    (text_fill_fetch_53 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliary
  refine runsWith_reader_scalar_step text_scalar_executor outside.2
    (text_fill_fetch_56 data.dmem base code) ?_
  simp_mmap_at
  cases bit : data.regs.rdi.toBitVec.msb <;>
    simp only [bit,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Effects.All,
      show Int64.ofNat 6=(6 : Int64) by rfl,Int64.add_assoc,
      show (56+6 : Int64)=62 by rfl,show Int64.ofInt 414=(414 : Int64) by rfl]
  all_goals
    have next := resume
    simp only [bit,Bool.false_eq_true,↓reduceIte] at next
    apply next
    all_goals rfl

end Mochi.Machine.Mread
