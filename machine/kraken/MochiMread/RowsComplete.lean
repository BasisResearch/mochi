import MochiMread.RowsExec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem rows_prepare_long (data : MachineData) (base stop : Int64) (size payload : UInt64)
    (capacity : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (long : 16 ≤ size.toNat)
    (computed : UInt64.ofBitVec (size.toBitVec >>> 3)-2=capacity)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rcx := data.regs.rsi,rdx := capacity,rdi := payload,rsi := 8} →
      runsWith stepRows stop post fuel ⟨current,base+29⟩) :
    runsWith stepRows stop post (fuel+8) ⟨data,base⟩ := by
  exact rows_prepare_long_exec stepRows ReaderScalarExecutor.rows data base stop size payload capacity fuel post code outside sizeWord pointerWord long computed resume

theorem rows_divide_continue (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+41 ≠ stop)
    (highZero : data.regs.rdx=0) (positive : 0 < data.regs.rcx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := (data.regs.rax.toNat/data.regs.rcx.toNat).toUInt64,rdx := (data.regs.rax.toNat%data.regs.rcx.toNat).toUInt64} →
      runsWith stepRows stop post fuel ⟨current,base+44⟩) :
    runsWith stepRows stop post (fuel+1) ⟨data,base+41⟩ := by
  exact rows_divide_continue_exec stepRows ReaderScalarExecutor.rows data base stop fuel post code outside highZero positive resume

theorem rows_count_success (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [34,37,39,41,44] → base+.ofNat offset ≠ stop)
    (countValid : data.regs.rax.toNat ≤ data.regs.rdx.toNat)
    (positive : 0 < data.regs.rcx.toNat)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith stepRows stop (U8Result data (data.regs.rax.toNat/data.regs.rcx.toNat).toUInt64) 5
      ⟨data,base+34⟩ := by
  exact rows_count_success_exec stepRows ReaderScalarExecutor.rows data base stop code outside countValid positive returnWord

theorem rows_word_continue_encoded (data : MachineData) (pc returnPC stop : Int64) (value returnValue : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem pc.toBitVec readWordBytes)
    (outside : pc ≠ stop ∧ pc+4 ≠ stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some returnValue)
    (encoded : BitVec.ofInt 64 returnValue=returnPC.toBitVec)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value),rsp := data.regs.rsp+8} →
      runsWith stepRows stop post fuel ⟨current,returnPC⟩) :
    runsWith stepRows stop post (fuel+2) ⟨data,pc⟩ := by
  exact rows_word_continue_encoded_exec stepRows ReaderScalarExecutor.rows data pc returnPC stop value returnValue fuel post code outside readable returnWord encoded resume

theorem rows_call_continue (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+29 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith stepRows stop post fuel
      ⟨nearCallData data (base+34),base-880⟩) :
    runsWith stepRows stop post (fuel+1) ⟨data,base+29⟩ := by
  exact rows_call_continue_exec stepRows ReaderScalarExecutor.rows data base stop old fuel post code outside slot resume

theorem reader_rows_long (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 56 → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (positive : 0 < data.regs.rsi.toNat)
    (countValid : count.toNat ≤ (size.toNat-16)/8)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith stepRows stop
      (U8Result {data with dmem := (nearCallData data (base+34)).dmem}
        (count.toNat/data.regs.rsi.toNat).toUInt64) 16 ⟨data,base⟩ := by
  exact reader_rows_long_exec stepRows ReaderScalarExecutor.rows owned data base stop size payload count old code helperCode codeOwned helperOwned headerOwned stackOwned disjoint outside helperOutside sizeWord pointerWord headerWord long positive countValid slot returnWord

theorem reader_rows_short_runs (data : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,48,50] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (short : size.toNat ≤ 15)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith stepRows stop (U8Result data 0) 6 ⟨data,base⟩ := by
  exact reader_rows_short_runs_exec stepRows ReaderScalarExecutor.rows data base stop size code outside sizeWord short returnWord

theorem reader_rows_refines (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes output : ByteArray) (payload : UInt64) (old : Int)
    (mapped : MappedBuffer data.dmem data.regs.rdi payload bytes)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 56 → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (positive : 0 < data.regs.rsi.toNat)
    (countValid : Mochi.Disk.rdU64 bytes 8 ≤ if bytes.size < 16 then 0 else (bytes.size-16)/8)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith stepRows stop (fun final => ∃ result : Nat,
      (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run output=(Except.ok result,output) ∧
      U8Result {data with dmem := if 16 ≤ bytes.size then (nearCallData data (base+34)).dmem else data.dmem}
        result.toUInt64 final) 16 ⟨data,base⟩ := by
  exact reader_rows_refines_exec stepRows ReaderScalarExecutor.rows owned data base stop bytes output payload old mapped code helperCode codeOwned helperOwned headerOwned stackOwned disjoint outside helperOutside positive countValid slot returnWord

theorem rows_count_damaged (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+34 ≠ stop ∧ base+37 ≠ stop)
    (badCount : data.regs.rdx.toNat < data.regs.rax.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith stepRows stop post fuel ⟨current,base+51⟩) :
    runsWith stepRows stop post (fuel+2) ⟨data,base+34⟩ := by
  exact rows_count_damaged_exec stepRows ReaderScalarExecutor.rows data base stop fuel post code outside badCount resume

theorem rows_damage_call_continue (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+51 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith stepRows stop post fuel
      ⟨nearCallData data (base+56),base-80⟩) :
    runsWith stepRows stop post (fuel+1) ⟨data,base+51⟩ := by
  exact rows_damage_call_continue_exec stepRows ReaderScalarExecutor.rows data base stop old fuel post code outside slot resume

theorem rows_header_continue (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25,29] → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+34)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rcx := data.regs.rsi,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith stepRows stop post fuel ⟨current,base+34⟩) :
    runsWith stepRows stop post (fuel+11) ⟨data,base⟩ := by
  exact rows_header_continue_exec stepRows ReaderScalarExecutor.rows owned data base stop size payload count old fuel post code helperCode helperOwned headerOwned disjoint outside helperOutside sizeWord pointerWord headerWord long slot resume

theorem rows_bad_header_continue (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25,29,34,37] → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (invalid : (size.toNat-16)/8 < count.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+34)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rcx := data.regs.rsi,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith stepRows stop post fuel ⟨current,base+51⟩) :
    runsWith stepRows stop post (fuel+13) ⟨data,base⟩ := by
  exact rows_bad_header_continue_exec stepRows ReaderScalarExecutor.rows owned data base stop size payload count old fuel post code helperCode codeOwned helperOwned headerOwned disjoint outside helperOutside sizeWord pointerWord headerWord long invalid slot resume

theorem rows_bad_header_called (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25,29,34,37,51] → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (invalid : (size.toNat-16)/8 < count.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+34)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rcx := data.regs.rsi,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith stepRows stop post fuel ⟨nearCallData current (base+56),base-80⟩) :
    runsWith stepRows stop post (fuel+14) ⟨data,base⟩ := by
  exact rows_bad_header_called_exec stepRows ReaderScalarExecutor.rows owned data base stop size payload count old fuel post code helperCode codeOwned helperOwned headerOwned disjoint outside helperOutside sizeWord pointerWord headerWord long invalid slot resume


end Mochi.Machine.Mread
