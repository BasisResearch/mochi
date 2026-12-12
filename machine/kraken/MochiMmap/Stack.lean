module

public import MochiMmap.Machine
public import MochiMmap.Executor
import all Kraken.X64.Semantics
import all Kraken.Mem

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def pushedData (d : MachineData) (source : Reg64) : MachineData :=
  { d with
    regs := d.regs.set64 .rsp (d.regs.get64 .rsp-8#64)
    dmem := Mem.storeInt d.dmem (d.regs.get64 .rsp-8#64) 8 (d.regs.get64 source).toInt }

theorem push_effect (d : MachineData) (pc : Int64) (size : Nat) (source : Reg64)
    (saved : Int) (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved) :
    (instruction ⟨size,.instruction (.regular .W64 .W64 (.push (Operand.reg (.low source .W64))))⟩ ⟨d,pc⟩).All
      (fun t => t.data = pushedData d source ∧ t.pc = pc+.ofNat size) := by
  simp [instruction,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    Reg64s.get,Reg64s.get64,Reg.base,Reg.offset,MachineData.store,Effects.All,hslot,pushedData,
    Width.bytesv,BitVec.take,BitVec.drop]

/-- All eight bytes of a stored word reconstruct its complete register value. -/
theorem stored_word (mem : DataMem) (address value : BitVec 64) :
    ∃ word : Int, Mem.loadInt (Mem.storeInt mem address 8 value.toInt) address 8 = some word ∧
      BitVec.ofInt 64 word = value := by
  refine ⟨Int.ofBytes (Int.toBytes 8 value.toInt),?_,?_⟩
  · exact Mem.loadInt_storeInt mem address 8 value.toInt (by decide)
  · exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl value

/-- A push preserves every selected byte disjoint from its eight-byte slot. -/
theorem pushedData_protected (owned : BitVec 64 → Prop) (d : MachineData) (source : Reg64)
    (hslot : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp.toBitVec-8#64)+BitVec.ofNat 64 j) :
    ∀ p, owned p → (pushedData d source).dmem.get? p = d.dmem.get? p := by
  intro p hp
  exact Mem.get?_storeInt_of_ne d.dmem (d.regs.rsp.toBitVec-8#64) p 8
    (d.regs.get64 source).toInt (hslot p hp)

/-- The saved word at the new stack pointer is the original source register. -/
theorem pushedData_saved (d : MachineData) (source : Reg64) :
    ∃ word : Int, Mem.loadInt (pushedData d source).dmem
      (pushedData d source).regs.rsp.toBitVec 8 = some word ∧
      BitVec.ofInt 64 word = d.regs.get64 source := by
  simpa only [pushedData,Reg64s.set64,Reg64s.get64] using
    stored_word d.dmem (d.regs.rsp.toBitVec-8#64) (d.regs.get64 source)

theorem stack_words_disjoint (sp : BitVec 64) (a b i j : Nat)
    (ha : a ≤ 64) (hb : b ≤ 64) (hi : i < 8) (hj : j < 8)
    (hgap : a+8 ≤ b ∨ b+8 ≤ a) :
    sp-BitVec.ofNat 64 a+BitVec.ofNat 64 i ≠ sp-BitVec.ofNat 64 b+BitVec.ofNat 64 j := by
  intro h
  have hh := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at hh
  have hsp := sp.isLt
  omega

/-- Selected byte equality transports the code-loading predicate. -/
theorem bytesAt_frame {before after : DataMem} {owned : BitVec 64 → Prop}
    {address : BitVec 64} {bytes : List UInt8}
    (hframe : ∀ p, owned p → after.get? p = before.get? p)
    (howned : ∀ i, i < bytes.length → owned (address+BitVec.ofNat 64 i))
    (hbytes : BytesAt before address bytes) : BytesAt after address bytes := by
  intro i hi
  exact (hframe _ (howned i hi)).trans (hbytes i hi)

/-- A load depends only on the selected bytes that it reads. -/
theorem loadInt_frame {before after : DataMem} {owned : BitVec 64 → Prop}
    (address : BitVec 64) (size : Nat)
    (hframe : ∀ p, owned p → after.get? p = before.get? p)
    (howned : ∀ i, i < size → owned (address+BitVec.ofNat 64 i)) :
    Mem.loadInt after address size = Mem.loadInt before address size := by
  exact Mem.loadInt_congr (fun i hi => hframe _ (howned i hi))

/-- A push leaves the other lower stack words readable with their old values. -/
theorem pushedData_lower_slot (d : MachineData) (source : Reg64) (offset : Nat)
    (hlo : 16 ≤ offset) (hhi : offset ≤ 64) :
    Mem.loadInt (pushedData d source).dmem (d.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8 =
      Mem.loadInt d.dmem (d.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8 := by
  apply Mem.loadInt_congr
  intro i hi
  exact Mem.get?_storeInt_of_ne d.dmem (d.regs.rsp.toBitVec-8#64)
    (d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i) 8
    (d.regs.get64 source).toInt (fun j hj => stack_words_disjoint d.regs.rsp.toBitVec offset 8 i j
      hhi (by decide) hi hj (Or.inr (by omega)))

/-- A concrete fetched PUSH composes with a continuation at its next PC. -/
theorem push_continue (execute : MachineState → Effects)
    (lookup : DataMem → Int64 → Option Decoded) (d : MachineData)
    (pc stop : Int64) (size fuel : Nat) (source : Reg64) (saved : Int)
    (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith lookup ⟨d,pc⟩) (hne : pc ≠ stop)
    (hfetch : lookup d.dmem pc = some ⟨size,.instruction
      (.regular .W64 .W64 (.push (Operand.reg (.low source .W64))))⟩)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved)
    (cont : runsWith execute stop post fuel ⟨pushedData d source,pc+.ofNat size⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  apply runsWith_step hcode hne hfetch
  apply effects_all_mono _ _ _ ?_ (push_effect d pc size source saved hslot)
  intro t ht
  rcases t with ⟨data,nextPc⟩
  rcases ht with ⟨hdata,hpc⟩
  dsimp only at hdata hpc
  subst data
  subst nextPc
  exact cont

/-- POP advances the stack before writing its register destination. -/
def poppedData (d : MachineData) (destination : Reg64) (value : BitVec 64) : MachineData :=
  { d with regs := (d.regs.set64 .rsp (d.regs.get64 .rsp+8#64)).set64 destination value }

theorem pop_effect (d : MachineData) (pc : Int64) (size : Nat) (destination : Reg64)
    (saved : Int) (hslot : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some saved) :
    (instruction ⟨size,.instruction (.regular .W64 .W64 (.pop (.reg (.low destination .W64))))⟩ ⟨d,pc⟩).All
      (fun t => t.data = poppedData d destination (BitVec.ofInt 64 saved) ∧ t.pc = pc+.ofNat size) := by
  simp [instruction,Instr.interp,Operation.interp,MachineData.load,MachineData.set,
    MachineData.setReg,Reg64s.set,Reg64s.get64,Width.bytesv,Effects.All,hslot,poppedData]

theorem push_pop_registers (d : MachineData) (source : Reg64) :
    (poppedData (pushedData d source) source (d.regs.get64 source)).regs = d.regs := by
  cases source <;>
    simp [poppedData,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_add_cancel]

theorem pop_continue (execute : MachineState → Effects)
    (lookup : DataMem → Int64 → Option Decoded) (d : MachineData)
    (pc stop : Int64) (size fuel : Nat) (destination : Reg64) (saved : Int)
    (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith lookup ⟨d,pc⟩) (hne : pc ≠ stop)
    (hfetch : lookup d.dmem pc = some ⟨size,.instruction
      (.regular .W64 .W64 (.pop (.reg (.low destination .W64))))⟩)
    (hslot : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some saved)
    (cont : runsWith execute stop post fuel ⟨poppedData d destination (BitVec.ofInt 64 saved),pc+.ofNat size⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  apply runsWith_step hcode hne hfetch
  apply effects_all_mono _ _ _ ?_ (pop_effect d pc size destination saved hslot)
  intro t ht
  rcases t with ⟨data,nextPc⟩
  rcases ht with ⟨hdata,hpc⟩
  dsimp only at hdata hpc
  subst data
  subst nextPc
  exact cont


end Mochi.Machine.Mmap
