import MochiMmap.CanaryCheck
import MochiMmap.OpenReturn
import MochiMmap.Fragments

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

def openEpilogueBytes (large : Bool) : List UInt8 :=
  [0x48,0x8b,0x94,0x24,(if large then 0xa8 else 0x98),0,0,0] ++
    canaryCheckBytes ++ openReturnBytes large

namespace Encoding

/-- The conservative TLS decoder supplies the complete constructor suffix. -/
def scanG (fsBase : BitVec 64) : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n+1, pc, bytes => do
    let (decoded,tail) ← decodeG fsBase pc bytes
    let rest ← scanG fsBase n (pc+.ofNat decoded.size) tail
    return (pc,decoded) :: rest

end Encoding

theorem open_epilogue_small_decodes :
    (Encoding.scanG 0 37 0 (openEpilogueBytes false)).isSome = true := by decide

theorem open_epilogue_large_decodes :
    (Encoding.scanG 0 37 0 (openEpilogueBytes true)).isSome = true := by decide

theorem open_epilogue_check_bytes (large : Bool) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openEpilogueBytes large)) :
    BytesAt mem (pc+8).toBitVec canaryCheckBytes := by
  have h := bytesAt_fragment pc.toBitVec (openEpilogueBytes large) canaryCheckBytes 8 hc
    (by cases large <;> rfl) (by cases large <;> decide)
  simpa only [Int64.toBitVec_add,show (8 : Int64).toBitVec=8#64 by rfl] using h

theorem open_epilogue_return_bytes (large : Bool) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openEpilogueBytes large)) :
    BytesAt mem (pc+23).toBitVec (openReturnBytes large) := by
  have h := bytesAt_fragment pc.toBitVec (openEpilogueBytes large) (openReturnBytes large) 23 hc
    (by cases large <;> rfl) (by cases large <;> decide)
  simpa only [Int64.toBitVec_add,show (23 : Int64).toBitVec=23#64 by rfl] using h

theorem open_epilogue_fetch_0 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openEpilogueBytes large)) :
    fetchG fsBase mem pc = some ⟨8,Encoding.plain .W64
      (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem
        ⟨some (.reg .rsp),none,.int64 (.ofNat (openFrameSize large-16))⟩)))⟩ := by
  cases large <;> simpa only [fetchG,show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 0 (by decide) (d := ⟨8,Encoding.plain .W64
      (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem
        ⟨some (.reg .rsp),none,.int64 (.ofNat (openFrameSize _-16))⟩)))⟩) (by rfl)

/-- The nine real normal-return instructions check the saved TLS canary,
restore all four saved registers and return the full IO result pointer. -/
theorem open_epilogue_loaded (execute : MachineState → Effects) (large : Bool)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (word : Int)
    (hload : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem (pc+8).toBitVec canaryCheckBytes →
      execute ⟨e,(pc+8)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem (pc+23).toBitVec (openReturnBytes large) →
      execute ⟨e,(pc+23)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+23)+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openEpilogueBytes large))
    (hs : ∀ off : Nat, off < 37 → pc+.ofNat off ≠ stop)
    (hstack : OpenReturnStack large d caller stop)
    (htls : Mem.loadInt d.dmem (fsBase+40#64) 8 = some word)
    (hsaved : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 = some word) :
    runsWith execute stop
      (U8Result { caller with dmem := d.dmem,zmms := d.zmms } d.regs.rax)
      9 ⟨d,pc⟩ := by
  have hsPart (start off : Nat) (hfit : start+off < 37) :
      (pc+.ofNat start)+.ofNat off ≠ stop := by
    simpa only [Int64.ofNat_add,Int64.add_assoc] using hs (start+off) hfit
  have hsCheck (off : Nat) (ho : off ∈ [0,9]) : (pc+8)+.ofNat off ≠ stop := by
    have hfit : ∀ i ∈ ([0,9] : List Nat), 8+i < 37 := by decide
    exact hsPart 8 off (hfit off ho)
  have hsReturn (off : Nat) (ho : off ∈ [0,7,8,9,11,13]) :
      (pc+23)+.ofNat off ≠ stop := by
    have hfit : ∀ i ∈ ([0,7,8,9,11,13] : List Nat), 23+i < 37 := by decide
    exact hsPart 23 off (hfit off ho)
  have hcCheck := open_epilogue_check_bytes large pc hc
  have hcReturn := open_epilogue_return_bytes large pc hc
  have hdisp : (Int64.ofNat (openFrameSize large-16)).toBitVec =
      BitVec.ofNat 64 (openFrameSize large-16) := by cases large <;> rfl
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  let completed : MachineData := { d with
    regs := { d.regs with rdx := 0 }
    status := ⟨false,true,false,true,false,false⟩ }
  let loaded : MachineData := d.setReg (.low .rdx .W64) (BitVec.ofInt 64 word)
  have hstackComplete : OpenReturnStack large completed caller stop :=
    ⟨hstack.rbx,hstack.rbp,hstack.r12,hstack.r13,hstack.returnPC,hstack.stack,hstack.r14,hstack.r15⟩
  have hfinish := open_return_loaded execute large fsBase completed caller (pc+23) stop
    hreturn hcReturn hsReturn hstackComplete
  refine runsWith_step hload hs0 (open_epilogue_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain,instruction,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    MachineData.load,base_address,Reg64s.get64,hdisp,hsaved,Effects.All,Width.bytes,MachineData.set,
    MachineData.setReg,Reg64s.set64,BitVec.setWidth_eq]
  apply canary_check_loaded execute fsBase loaded (pc+8) stop word 6 _ hcheck hcCheck hsCheck htls
    (by rfl)
  simpa only [loaded,completed,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,
    Int64.add_assoc,show (8+15 : Int64)=23 by decide] using hfinish

end Mochi.Machine.Mmap
