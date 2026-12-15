import MochiMread.PutSliceZeroSavedWords

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The caller register values restored by the four complete native stack words. -/
def putSliceRestoredCaller (data : MachineData) (savedBX savedBP saved12 saved13 : Int) : MachineData :=
  {data with regs := {data.regs with
    rsp := data.regs.rsp+8+8+8+8
    rbx := UInt64.ofBitVec (BitVec.ofInt 64 savedBX)
    rbp := UInt64.ofBitVec (BitVec.ofInt 64 savedBP)
    r12 := UInt64.ofBitVec (BitVec.ofInt 64 saved12)
    r13 := UInt64.ofBitVec (BitVec.ofInt 64 saved13)}}

/-- Four actual POPs and RET consume the declared saved words and return the complete caller frame. -/
theorem put_slice_zero_epilogue_exec (data : MachineData) (base stop : Int64)
    (savedBX savedBP saved12 saved13 : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [631,632,633,635,637] → base+Int64.ofNat offset≠stop)
    (bxWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some savedBX)
    (bpWord : Mem.loadInt data.dmem (data.regs.rsp.toBitVec+8#64) 8=some savedBP)
    (r12Word : Mem.loadInt data.dmem (data.regs.rsp.toBitVec+16#64) 8=some saved12)
    (r13Word : Mem.loadInt data.dmem (data.regs.rsp.toBitVec+24#64) 8=some saved13)
    (returnWord : Mem.loadInt data.dmem (data.regs.rsp.toBitVec+32#64) 8=some stop.toInt) :
    runsWith (optionalCpuEngine errorCpu) stop
      (U8Result (putSliceRestoredCaller data savedBX savedBP saved12 saved13) data.regs.rax)
      5 ⟨data,base+631⟩ := by
  let first := poppedData data .rbx (BitVec.ofInt 64 savedBX)
  let second := poppedData first .rbp (BitVec.ofInt 64 savedBP)
  let third := poppedData second .r12 (BitVec.ofInt 64 saved12)
  let fourth := poppedData third .r13 (BitVec.ofInt 64 saved13)
  let post := U8Result (putSliceRestoredCaller data savedBX savedBP saved12 saved13) data.regs.rax
  have firstSlot : Mem.loadInt first.dmem first.regs.rsp.toBitVec 8=some savedBP := by
    simpa only [first,poppedData,Reg64s.get64,Reg64s.set64] using bpWord
  have secondSlot : Mem.loadInt second.dmem second.regs.rsp.toBitVec 8=some saved12 := by
    simpa only [second,first,poppedData,Reg64s.get64,Reg64s.set64,BitVec.add_assoc,
      show 8#64+8#64=16#64 by rfl] using r12Word
  have thirdSlot : Mem.loadInt third.dmem third.regs.rsp.toBitVec 8=some saved13 := by
    simpa only [third,second,first,poppedData,Reg64s.get64,Reg64s.set64,BitVec.add_assoc,
      show 8#64+8#64=16#64 by rfl,show 8#64+16#64=24#64 by rfl,show 16#64+8#64=24#64 by rfl] using r13Word
  have fourthReturn : Mem.loadInt fourth.dmem fourth.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [fourth,third,second,first,poppedData,Reg64s.get64,Reg64s.set64,BitVec.add_assoc,
      show 8#64+8#64=16#64 by rfl,show 8#64+16#64=24#64 by rfl,
      show 8#64+24#64=32#64 by rfl,show 16#64+8#64=24#64 by rfl,
      show 24#64+8#64=32#64 by rfl,show 16#64+16#64=32#64 by rfl] using returnWord
  have returned : runsWith (optionalCpuEngine errorCpu) stop post 1 ⟨fourth,base+637⟩ := by
    refine runsWith_reader_scalar_step error_scalar_executor (outside 637 (by decide))
      (put_slice_zero_scalar_fetch_637 _ base code) ?_
    simp_mmap_at
    simp only [fourthReturn,Effects.All]
    simp [runsWith,post,U8Result,putSliceRestoredCaller,fourth,third,second,first,
      poppedData,Reg64s.get64,Reg64s.set64]
  have fourthRun := put_slice_zero_pop_exec third base stop 635 2 .r13 saved13 1 post (by decide)
    code (outside 635 (by decide)) (put_slice_zero_fetch_635 _ base code) thirdSlot (by
      simpa only [Int64.add_assoc,show Int64.ofNat 635+Int64.ofNat 2=637 by rfl] using returned)
  have thirdRun := put_slice_zero_pop_exec second base stop 633 2 .r12 saved12 2 post (by decide)
    code (outside 633 (by decide)) (put_slice_zero_fetch_633 _ base code) secondSlot (by
      simpa only [Int64.add_assoc,show Int64.ofNat 633+Int64.ofNat 2=Int64.ofNat 635 by rfl] using fourthRun)
  have secondRun := put_slice_zero_pop_exec first base stop 632 1 .rbp savedBP 3 post (by decide)
    code (outside 632 (by decide)) (put_slice_zero_fetch_632 _ base code) firstSlot (by
      simpa only [Int64.add_assoc,show Int64.ofNat 632+Int64.ofNat 1=Int64.ofNat 633 by rfl] using thirdRun)
  have firstRun := put_slice_zero_pop_exec data base stop 631 1 .rbx savedBX 4 post (by decide)
    code (outside 631 (by decide)) (put_slice_zero_fetch_631 _ base code) bxWord (by
      simpa only [Int64.add_assoc,show Int64.ofNat 631+Int64.ofNat 1=Int64.ofNat 632 by rfl] using secondRun)
  exact firstRun

end Mochi.Machine.Mread
