module

public import MochiMmap.U8
public import Kraken.X64.Registers
import all Kraken.X64.Semantics
import all Kraken.Mem

@[expose] public section
namespace Mochi.Machine.Mmap

/-- A return address outside the function's normalised code range. -/
def Outside (stop : Int64) : Prop := ∀ pc : Nat, pc < 80 → Int64.ofNat pc ≠ stop

/-- The effective address rules for the two memory forms used by u8. -/
@[simp] theorem base_address (rs : Reg64s) (p : Std.Rco Int64) (r : Reg64) (c : Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ (memory r c) rs p) =
      rs.get64 r + c.toBitVec := by
  simp [memory, AddrExpr.interp, ConstExpr.interp, BitVec.toAddressSize, BitVec.signed,
    BitVec.take, BitVec.ofInt_add]

@[simp] theorem indexed_address (rs : Reg64s) (p : Std.Rco Int64) (r i : Reg64) (c : Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ (indexed r i c) rs p) =
      rs.get64 r + rs.get64 i + c.toBitVec := by
  simp [indexed, AddrExpr.interp, ConstExpr.interp, BitVec.toAddressSize, BitVec.signed,
    BitVec.take, BitVec.ofInt_add]

/-- The machine's full return value and the registers the System V ABI preserves. -/
def U8Result (d : MachineData) (value : UInt64) (t : MachineState) : Prop :=
  t.data.regs.rax = value ∧ t.data.dmem = d.dmem ∧ t.data.zmms = d.zmms ∧
  t.data.regs.rsp.toBitVec = d.regs.rsp.toBitVec + 8 ∧
  t.data.regs.rbx = d.regs.rbx ∧ t.data.regs.rbp = d.regs.rbp ∧
  t.data.regs.r12 = d.regs.r12 ∧ t.data.regs.r13 = d.regs.r13 ∧
  t.data.regs.r14 = d.regs.r14 ∧ t.data.regs.r15 = d.regs.r15

@[simp] theorem stack_restore (sp : BitVec 64) : 24#64 + (sp - 24#64) = sp := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

@[simp] theorem uint_stack_restore (sp : UInt64) : 24 + (sp - 24) = sp := by
  apply UInt64.toBitVec_inj.mp
  change 24#64 + (sp.toBitVec - 24#64) = sp.toBitVec
  exact stack_restore sp.toBitVec


def OutsideAt (base stop : Int64) : Prop :=
  ∀ pc : Nat, pc < 80 → base + Int64.ofNat pc ≠ stop

/-- A live map's Lean object layout and its saved header and payload bytes. -/
structure MapMemory (m : DataMem) (object map payload : UInt64) (size : UInt64)
    (byte : BitVec 64 → UInt8) : Prop where
  tag : Mem.loadInt m (object.toBitVec + 7#64) 1 = some 254
  mapPointer : Mem.loadInt m (object.toBitVec + 16#64) 8 = some map.toNat
  sizeWord : Mem.loadInt m (map.toBitVec + 8#64) 8 = some size.toNat
  payloadPointer : Mem.loadInt m map.toBitVec 8 = some payload.toNat
  header : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
    Mem.loadInt m (map.toBitVec + i + 16#64) 1 = some (byte i).toNat
  payloadByte : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
    Mem.loadInt m (payload.toBitVec + i) 1 = some (byte i).toNat

macro "simp_mmap" : tactic => `(tactic|
  simp [-Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All, MachineData.load,
    Reg64s.set64, Reg64s.get_low_W32, Reg64s.set_low_W32,
    StatusFlags.from_result, CondCode.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp])

@[simp ↓] theorem cf_sub {w : Nat} (x y : BitVec w) :
    ((x - y).unsigned != x.unsigned - y.unsigned) = decide (x.toNat < y.toNat) := by
  simp only [BitVec.unsigned]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    rw [show 2 ^ w - y.toNat + x.toNat = 2 ^ w + (x.toNat - y.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h hc
    rw [Nat.mod_eq_of_lt (by omega)] at hc
    omega

theorem byte_widen (b : UInt8) :
    (BitVec.extractLsb' 0 32 b.toBitVec).setWidth 64 = b.toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h32 : b.toNat < 2^32 := Nat.lt_trans b.toNat_lt (by decide)
  have h64 : b.toNat < 2^64 := Nat.lt_trans b.toNat_lt (by decide)
  simp [BitVec.extractLsb', BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]


end Mochi.Machine.Mmap
