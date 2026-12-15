import MochiMread.PutSliceZeroMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- All four real prologue saves execute from exactly their four original readable words. -/
theorem put_slice_zero_prologue_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ i, i<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16,24,32] →
      ∀ i, i<8 → p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i)
    (slots : PutSliceStackWords data 4)
    (outside : ∀ offset : Nat, offset ∈ [0,2,4,5] → base+Int64.ofNat offset≠stop)
    (resume : runsWith (optionalCpuEngine errorCpu) stop post fuel ⟨putSlicePrologueData data,base+6⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+4) ⟨data,base⟩ := by
  let first := pushedData data .r13
  let second := pushedData first .r12
  let third := pushedData second .rbp
  have firstSlots := put_slice_push_stack_words data .r13 3 (by decide) slots
  have secondSlots := put_slice_push_stack_words first .r12 2 (by decide) firstSlots
  have thirdSlots := put_slice_push_stack_words second .rbp 1 (by decide) secondSlots
  obtain ⟨old0,slot0⟩ := slots 0 (by decide)
  obtain ⟨old1,slot1⟩ := firstSlots 0 (by decide)
  obtain ⟨old2,slot2⟩ := secondSlots 0 (by decide)
  obtain ⟨old3,slot3⟩ := thirdSlots 0 (by decide)
  have firstFrame := pushedData_protected owned data .r13 (by
    intro p member i bounded
    exact separate p member 8 (by decide) i bounded)
  have secondFrame := pushedData_protected owned first .r12 (by
    intro p member i bounded
    simpa only [first,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
      show 8#64+8#64=16#64 by rfl] using separate p member 16 (by decide) i bounded)
  have thirdFrame := pushedData_protected owned second .rbp (by
    intro p member i bounded
    simpa only [second,first,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
      show 8#64+8#64=16#64 by rfl,show 16#64+8#64=24#64 by rfl]
      using separate p member 24 (by decide) i bounded)
  have firstCode := bytesAt_frame firstFrame codeOwned code
  have secondCode := bytesAt_frame secondFrame codeOwned firstCode
  have thirdCode := bytesAt_frame thirdFrame codeOwned secondCode
  have fourthRun := put_slice_push_exec third base stop 5 1 .rbx old3 fuel post (by decide)
    thirdCode (outside 5 (by decide)) (put_slice_fetch_5 _ base thirdCode) slot3 (by
      simpa only [putSlicePrologueData,third,second,first,Int64.add_assoc,
        show Int64.ofNat 5+Int64.ofNat 1=6 by rfl] using resume)
  have thirdRun := put_slice_push_exec second base stop 4 1 .rbp old2 (fuel+1) post (by decide)
    secondCode (outside 4 (by decide)) (put_slice_fetch_4 _ base secondCode) slot2 (by
      simpa only [Int64.add_assoc,show Int64.ofNat 4+Int64.ofNat 1=Int64.ofNat 5 by rfl] using fourthRun)
  have secondRun := put_slice_push_exec first base stop 2 2 .r12 old1 (fuel+2) post (by decide)
    firstCode (outside 2 (by decide)) (put_slice_fetch_2 _ base firstCode) slot1 (by
      simpa only [Int64.add_assoc,show Int64.ofNat 2+Int64.ofNat 2=Int64.ofNat 4 by rfl] using thirdRun)
  have firstRun := put_slice_push_exec data base stop 0 2 .r13 old0 (fuel+3) post (by decide)
    code (outside 0 (by decide)) (put_slice_fetch_0 _ base code) slot0 (by
      simpa only [show Int64.ofNat 0=0 by rfl,Int64.add_zero] using secondRun)
  simpa only [show Int64.ofNat 0=0 by rfl,Int64.add_zero] using firstRun

end Mochi.Machine.Mread
