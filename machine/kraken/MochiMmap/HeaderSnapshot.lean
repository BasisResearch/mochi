import MochiMmap.MapHeaderQwords
import MochiMmap.MapHeaderDwords
import MochiMmap.MapHeaderTinyMemory

namespace Mochi.Machine.Mmap

def headerWindow (byte : Nat → UInt8) (start width : Nat) : List UInt8 :=
  (List.range width).map (fun i => byte (start+i))

theorem header_window_length (byte : Nat → UInt8) (start width : Nat) :
    (headerWindow byte start width).length=width := by
  simp only [headerWindow,List.length_map,List.length_range]

theorem header_window_get (byte : Nat → UInt8) (start width i : Nat) (hi : i < width) :
    (headerWindow byte start width)[i]?.getD 0 = byte (start+i) := by
  simp [headerWindow,List.getElem?_map,List.getElem?_range,hi]

/-- Individual represented file bytes supply every bounded little-endian
source word needed by the emitted header-copy paths. -/
theorem header_window_load (mem : DataMem) (payload : BitVec 64) (count start width : Nat)
    (byte : Nat → UInt8)
    (hread : ∀ i, i < count → Mem.loadInt mem (payload+BitVec.ofNat 64 i) 1 = some ((byte i).toNat : Int))
    (hwindow : start+width ≤ count) :
    Mem.loadInt mem (payload+BitVec.ofNat 64 start) width = some (Int.ofBytes (headerWindow byte start width)) := by
  have h := load_int_of_byte_reads mem (payload+BitVec.ofNat 64 start) (headerWindow byte start width) (by
    intro i hi
    rw [header_window_length] at hi
    rw [header_window_get byte start width i hi]
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hread (start+i) (by omega))
  simpa only [header_window_length] using h

/-- The emitted last-word destination is the corresponding suffix of the
sixteen-byte header, with all address arithmetic modulo the machine width. -/
theorem header_suffix_address (map : BitVec 64) (count : UInt64) (width : Nat)
    (hlo : width ≤ count.toNat) (hhi : width ≤ 16) :
    map+count.toBitVec+BitVec.ofNat 64 (16-width) =
      (map+16#64)+BitVec.ofNat 64 (count.toNat-width) := by
  have hWord : count.toBitVec=BitVec.ofNat 64 count.toNat :=
    (BitVec.ofNat_toNat 64 count.toBitVec).symm
  have hn : count.toNat+(16-width)=16+(count.toNat-width) := by omega
  rw [hWord]
  calc
    _ = map+BitVec.ofNat 64 (count.toNat+(16-width)) := by simp [BitVec.ofNat_add,BitVec.add_assoc]
    _ = _ := by rw [hn]; simp [BitVec.ofNat_add,BitVec.add_assoc]

theorem header_source_suffix_address (payload : BitVec 64) (count : UInt64) (width : Nat)
    (hlo : width ≤ count.toNat) :
    payload+count.toBitVec-BitVec.ofNat 64 width = payload+BitVec.ofNat 64 (count.toNat-width) := by
  have hWord : count.toBitVec=BitVec.ofNat 64 count.toNat :=
    (BitVec.ofNat_toNat 64 count.toBitVec).symm
  have hn : count.toNat-width+width=count.toNat := by omega
  rw [hWord,←hn,BitVec.ofNat_add,←BitVec.add_assoc]
  simp only [BitVec.add_sub_cancel,Nat.add_sub_cancel]

theorem header_count_four_iff (count : UInt64) (hhi : count.toNat ≤ 7) :
    (count.toBitVec.take 8 &&& 4#8)=0#8 ↔ count.toNat < 4 := by
  have hWord : count.toBitVec=BitVec.ofNat 64 count.toNat :=
    (BitVec.ofNat_toNat 64 count.toBitVec).symm
  have hc : count.toNat=0 ∨ count.toNat=1 ∨ count.toNat=2 ∨ count.toNat=3 ∨
      count.toNat=4 ∨ count.toNat=5 ∨ count.toNat=6 ∨ count.toNat=7 := by omega
  rw [hWord]
  rcases hc with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Resources and file bytes retained at the common close continuation. -/
structure HeaderCopyResult (owned : BitVec 64 → Prop) (before : MachineData)
    (byte : Nat → UInt8) (after : MachineData) : Prop where
  stack : after.regs.rsp=before.regs.rsp
  descriptor : after.regs.rbx=before.regs.rbx
  path : after.regs.rbp=before.regs.rbp
  map : after.regs.r13=before.regs.r13
  r14 : after.regs.r14=before.regs.r14
  r15 : after.regs.r15=before.regs.r15
  vectors : after.zmms=before.zmms
  memory : ∀ p, owned p → after.dmem.get? p=before.dmem.get? p
  bytes : ∀ i, i < before.regs.r12.toNat → Mem.loadInt after.dmem
    ((before.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i) 1 = some ((byte i).toNat : Int)

end Mochi.Machine.Mmap
