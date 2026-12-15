import MochiMread.WideOutputAgreement
import MochiMread.PutSliceInlineContract
import MochiMread.BufferedAdviceWideFailure
import MochiMread.PutSliceFlushCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- An inline I/O failure retains exactly the prefix already observed before the failing reply. -/
theorem put_slice_advised_wide_inline_failure_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceInlineResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (fits : sent≤payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually wideOutputMachine (PutSliceInlineResult caller initial payload base)
      ⟨⟨data,base+421⟩,⟨output,none⟩⟩ := by
  have rejected := put_slice_advised_wide_flush_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 751 (by decide))
  apply eventually_weaken wideOutputMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  refine Or.inr ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

end Mochi.Machine.Mread
