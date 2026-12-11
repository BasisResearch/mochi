module

public import MochiMmap.Bytes
import all Kraken.Mem

@[expose] public section
namespace Mochi.Machine.Mmap

theorem foreach_fetch_0 {m : DataMem} (hc : BytesAt m 0 foreachBytes) :
    fetch m 0 = some ⟨4, .endbr64⟩ :=
  fetch_of_loaded hc 0 (by decide) (by decide)

theorem foreach_fetch_4 {m : DataMem} (hc : BytesAt m 0 foreachBytes) :
    fetch m 4 = some ⟨1, .instruction (.regular .W64 .W64 .ret)⟩ :=
  fetch_of_loaded hc 4 (by decide) (by decide)

/-- A concrete loaded code and stack image witnesses that the callback's
initial-state predicate is inhabited for every pair of argument registers. -/
def foreachMemory : DataMem :=
  Mem.storeInt (Mem.storeBytes ∅ 0 foreachBytes) 4096 8 8192

theorem foreachMemory_loaded : BytesAt foreachMemory 0 foreachBytes := by
  intro i hi
  have hi5 : i < 5 := hi
  have hn : ∀ j < 8, 0 + BitVec.ofNat 64 i ≠ (4096 : BitVec 64) + BitVec.ofNat 64 j := by
    intro j hj he
    have he' := congrArg BitVec.toNat he
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] at he'
    omega
  rw [foreachMemory, Mem.get?_storeInt_of_ne _ _ _ _ _ hn]
  rw [Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
    get?_At_idx foreachBytes 0 i (by omega) (by decide),
    List.getElem?_eq_getElem hi, getElem!_pos foreachBytes i hi]
  rfl

theorem foreachMemory_stack : Mem.loadInt foreachMemory 4096 8 = some 8192 := by
  rw [foreachMemory, Mem.loadInt_storeInt _ _ _ _ (by decide)]
  rfl

/-- Every pair of callback arguments admits a loaded initial machine state. -/
theorem foreach_loads (object visitor : UInt64) :
    ∃ s : MachineState, ForeachInitial s 8192 ∧
      s.data.regs.rdi = object ∧ s.data.regs.rsi = visitor := by
  let d : MachineData := { regs := { rdi := object, rsi := visitor, rsp := 4096 }, dmem := foreachMemory }
  refine ⟨⟨d, 0⟩, ?_, rfl, rfl⟩
  exact ⟨rfl, by decide, by decide, foreach_fetch_0 foreachMemory_loaded,
    foreach_fetch_4 foreachMemory_loaded, foreachMemory_stack⟩

/-- Total correctness of the callback from its quoted ELF bytes, for arbitrary
input registers, memory and return address. -/
theorem foreach_correct (d : MachineData) (stop : Int64)
    (hc : BytesAt d.dmem 0 foreachBytes) (h0 : stop ≠ 0) (h4 : stop ≠ 4)
    (hr : Mem.loadInt d.dmem (d.regs.get64 .rsp) 8 = some stop.toInt) :
    returns stop (fun t => t.data =
      { d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp + 8) }) 2 ⟨d, 0⟩ :=
  foreach_returns _ stop ⟨rfl, h0, h4, foreach_fetch_0 hc, foreach_fetch_4 hc, hr⟩

theorem foreach_fetch_0_at {m : DataMem} (base : Int64)
    (hc : BytesAt m base.toBitVec foreachBytes) :
    fetch m base = some ⟨4, .endbr64⟩ := by
  simpa using (fetch_of_loaded_at hc 0 (by decide) (by rfl))

theorem foreach_fetch_4_at {m : DataMem} (base : Int64)
    (hc : BytesAt m base.toBitVec foreachBytes) :
    fetch m (base + 4) = some ⟨1, .instruction (.regular .W64 .W64 .ret)⟩ :=
  fetch_of_loaded_at hc 4 (by decide) (by rfl)

/-- Callback total correctness at any linked code address. -/
theorem foreach_correct_at (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem base.toBitVec foreachBytes)
    (h0 : base ≠ stop) (h4 : base + 4 ≠ stop)
    (hr : Mem.loadInt d.dmem (d.regs.get64 .rsp) 8 = some stop.toInt) :
    returns stop (fun t => t.data =
      { d with regs := d.regs.set64 .rsp (d.regs.get64 .rsp + 8) }) 2 ⟨d, base⟩ := by
  refine returns_step h0 (foreach_fetch_0_at base hc) ?_
  simp only [instruction, Effects.All]
  refine returns_step h4 (foreach_fetch_4_at base hc) ?_
  simp only [instruction, Instr.interp, Operation.interp, MachineData.load, hr, Effects.All]
  simp [returns, Int64.ofBitVec_toBitVec]

end Mochi.Machine.Mmap
