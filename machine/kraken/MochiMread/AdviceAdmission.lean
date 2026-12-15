import MochiMread.AdviceLargeComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- A canonical code span gives the exact nonwrapping address of every internal boundary. -/
theorem put_slice_canonical_pc (base : Int64) (offset : Nat)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47) (bounded : offset<837) :
    (base+Int64.ofNat offset).toInt=base.toInt+(offset : Int) := by
  have number : (Int64.ofNat offset).toInt=(offset : Int) := by
    rw [Int64.toInt_ofNat']
    simp only [Int64.size]
    rw [Int.bmod_eq_emod_of_lt (by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega),Int.emod_eq_of_lt (by omega) (by omega)]
  rw [Int64.toInt_add,number]
  rw [Int.bmod_eq_emod_of_lt (by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega),Int.emod_eq_of_lt (by omega) (by omega)]

/-- Every status and output snapshot has an admitted hardware entry inside the canonical code span. -/
theorem put_slice_canonical_admission (data : MachineData) (base : Int64) (offset : Nat)
    (output : OutputWorld) (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47) (bounded : offset<837)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∃ input : Input OutputWorld, input.state=⟨data,base+Int64.ofNat offset⟩ ∧
      input.pending=output ∧ Admitted input := by
  apply output_admission ⟨data,base+Int64.ofNat offset⟩ output config mode ?_ target
  change 0≤(base+Int64.ofNat offset).toInt ∧ (base+Int64.ofNat offset).toInt+2<2^47
  rw [put_slice_canonical_pc base offset user bounded]
  omega

end Mochi.Machine.Mread
