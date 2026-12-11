module

public import MochiMmap.Rules
import all Kraken.X64.Semantics

@[expose] public section
namespace Mochi.Machine.Mmap

theorem u8_even_returns_at (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem base.toBitVec u8Bytes) (hs : OutsideAt base stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7) 1 = some 254)
    (heven : (d.regs.rsi.toBitVec.take 32 &&& 1) = 0)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d 0) 28 ⟨d, base⟩ := by
  change Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7#64) 1 = some (254 : Int) at htag
  change (d.regs.rsi.toBitVec.take 32 &&& 1#32) = 0#32 at heven
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have h4 := hs 4 (by decide)
  have h8 := hs 8 (by decide)
  have h11 := hs 11 (by decide)
  have h14 := hs 14 (by decide)
  have h18 := hs 18 (by decide)
  have h20 := hs 20 (by decide)
  have h22 := hs 22 (by decide)
  have h25 := hs 25 (by decide)
  have h53 := hs 53 (by decide)
  have h55 := hs 55 (by decide)
  have h59 := hs 59 (by decide)
  refine returns_step h0 (u8_fetch_0_at base hc) ?_
  simp only [Int64.add_assoc, instruction, Effects.All]
  refine returns_step h4 (u8_fetch_4_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, ConstExpr.interp, Effects.All]
  refine returns_step h8 (u8_fetch_8_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All,
    MachineData.load, base_address, htag, Reg64s.set64]
  refine returns_step h11 (u8_fetch_11_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All,
    MachineData.load, base_address, htag, Reg64s.set64]
  refine returns_step h14 (u8_fetch_14_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All,
    MachineData.load, base_address, htag, Reg64s.set64]

  refine returns_step h18 (u8_fetch_18_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All,
    MachineData.load, htag, heven, Reg64s.set64, Reg64s.get_low_W32,
    Reg64s.set_low_W32, StatusFlags.from_result, CondCode.interp]
  refine returns_step h20 (u8_fetch_20_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All,
    MachineData.load, htag, heven, Reg64s.set64, Reg64s.get_low_W32,
    Reg64s.set_low_W32, StatusFlags.from_result, CondCode.interp]
  refine returns_step h22 (u8_fetch_22_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All,
    MachineData.load, htag, heven, Reg64s.set64, Reg64s.get_low_W32,
    Reg64s.set_low_W32, StatusFlags.from_result, CondCode.interp]
  intro af
  refine returns_step h25 (u8_fetch_25_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All, MachineData.load,
    Reg64s.set64, Reg64s.get_low_W32, Reg64s.set_low_W32,
    StatusFlags.from_result, CondCode.interp, hret]
  refine returns_step h53 (u8_fetch_53_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All, MachineData.load,
    Reg64s.set64, Reg64s.get_low_W32, Reg64s.set_low_W32,
    StatusFlags.from_result, CondCode.interp, hret]
  refine returns_step h55 (u8_fetch_55_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All, MachineData.load,
    Reg64s.set64, Reg64s.get_low_W32, Reg64s.set_low_W32,
    StatusFlags.from_result, CondCode.interp, hret]
  refine returns_step h59 (u8_fetch_59_at base hc) ?_
  simp [Int64.add_assoc, -Bool.forall_bool, BitVec.take_zeroExtend_32, instruction, Instr.interp,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    MachineData.setReg, ConstExpr.interp, Reg.interp, Effects.All, MachineData.load,
    Reg64s.set64, Reg64s.get_low_W32, Reg64s.set_low_W32,
    StatusFlags.from_result, CondCode.interp, hret]
  simp [hret, Effects.All, returns, U8Result, BitVec.take]


macro "simp_mmap_at" : tactic => `(tactic| (simp_mmap; try simp only [Int64.add_assoc]))

theorem u8_odd_returns_at (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8)
    (hc : BytesAt d.dmem base.toBitVec u8Bytes) (hs : OutsideAt base stop)
    (hm : MapMemory d.dmem d.regs.rdi map payload size byte)
    (hodd : (d.regs.rsi.toBitVec.take 32 &&& 1#32) = 1#32)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (if (d.regs.rsi.toBitVec >>> 1).toNat < size.toNat then
      (byte (d.regs.rsi.toBitVec >>> 1)).toUInt64 else 0)) 28 ⟨d, base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have h4 := hs 4 (by decide)
  have h8 := hs 8 (by decide)
  have h11 := hs 11 (by decide)
  have h14 := hs 14 (by decide)
  have h18 := hs 18 (by decide)
  have h20 := hs 20 (by decide)
  have h22 := hs 22 (by decide)
  have h25 := hs 25 (by decide)
  have h27 := hs 27 (by decide)
  have h31 := hs 31 (by decide)
  have h34 := hs 34 (by decide)
  have h36 := hs 36 (by decide)
  have h40 := hs 40 (by decide)
  have h42 := hs 42 (by decide)
  have h46 := hs 46 (by decide)
  have h48 := hs 48 (by decide)
  have h53 := hs 53 (by decide)
  have h55 := hs 55 (by decide)
  have h59 := hs 59 (by decide)
  have h64 := hs 64 (by decide)
  have h67 := hs 67 (by decide)
  have h71 := hs 71 (by decide)
  have h75 := hs 75 (by decide)
  have h77 := hs 77 (by decide)
  refine returns_step h0 (u8_fetch_0_at base hc) ?_
  simp_mmap_at
  refine returns_step h4 (u8_fetch_4_at base hc) ?_
  simp_mmap_at
  refine returns_step h8 (u8_fetch_8_at base hc) ?_
  simp_mmap_at
  refine returns_step h11 (u8_fetch_11_at base hc) ?_
  simp_mmap_at
  refine returns_step h14 (u8_fetch_14_at base hc) ?_
  simp_mmap_at
  simp [hm.tag, Effects.All]
  refine returns_step h18 (u8_fetch_18_at base hc) ?_
  simp_mmap_at
  refine returns_step h20 (u8_fetch_20_at base hc) ?_
  simp_mmap_at
  refine returns_step h22 (u8_fetch_22_at base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, hodd, Effects.All]
  intro af
  refine returns_step h25 (u8_fetch_25_at base hc) ?_
  simp_mmap_at
  refine returns_step h27 (u8_fetch_27_at base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, hm.mapPointer, Effects.All]
  refine returns_step h31 (u8_fetch_31_at base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro shift_af
  refine returns_step h34 (u8_fetch_34_at base hc) ?_
  simp_mmap_at
  intro xor_af
  refine returns_step h36 (u8_fetch_36_at base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, hm.sizeWord, Effects.All]
  have hsize := size.toNat_lt
  have hmod : (size.toNat : Int) % 18446744073709551616 = size.toNat := by
    apply Int.emod_eq_of_lt <;> omega
  by_cases hin : d.regs.rsi.toNat >>> 1 < size.toNat
  · simp only [ite_eq_left hin]
    refine returns_step h40 (u8_fetch_40_at base hc) ?_
    simp_mmap_at
    have hin' : d.regs.rsi.toNat >>> 1 < size.toNat := by simpa using hin
    have hcond : ¬ (size.toNat : Int) % 18446744073709551616 ≤ (d.regs.rsi.toNat : Int) >>> 1 := by
      change ¬ ((size.toNat : Int) % (18446744073709551616 : Int) ≤ ((d.regs.rsi.toNat >>> 1 : Nat) : Int))
      omega
    split
    · rename_i hb
      exact False.elim (hcond hb)
    · simp only [Effects.All]
      refine returns_step h42 (u8_fetch_42_at base hc) ?_
      simp_mmap_at
      refine returns_step h46 (u8_fetch_46_at base hc) ?_
      simp_mmap_at
      have hz : d.regs.rsi.toBitVec >>> 1 - 15#64 = 0#64 ↔ d.regs.rsi.toNat >>> 1 = 15 := by
        constructor
        · intro h
          have hh := congrArg (fun v : BitVec 64 => (v + 15#64).toNat) h
          simpa [BitVec.sub_add_cancel] using hh
        · intro h
          have hh : d.regs.rsi.toBitVec >>> 1 = 15#64 := by
            apply BitVec.eq_of_toNat_eq
            simpa using h
          simp [hh]
      split
      · rename_i hpayload
        rw [hz] at hpayload
        have hp : 16 ≤ (d.regs.rsi.toBitVec >>> 1).toNat := by
          simp only [BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec]
          omega
        have hb := hm.payloadByte (d.regs.rsi.toBitVec >>> 1) (by simpa using hin) hp
        simp only [Effects.All]
        refine returns_step h64 (u8_fetch_64_at base hc) ?_
        simp_mmap_at
        simp [-Bool.forall_bool, hm.payloadPointer, Effects.All]
        refine returns_step h67 (u8_fetch_67_at base hc) ?_
        simp_mmap_at
        simp [-Bool.forall_bool, hb, Effects.All]
        refine returns_step h71 (u8_fetch_71_at base hc) ?_
        simp_mmap_at
        refine returns_step h75 (u8_fetch_75_at base hc) ?_
        simp_mmap_at
        refine returns_step h77 (u8_fetch_77_at base hc) ?_
        simp_mmap_at
        simp [hret, Effects.All, returns, U8Result, BitVec.take]
        apply UInt64.toBitVec_inj.mp
        rw [BitVec.extractLsb'_setWidth_of_le (by decide : 0 + 32 ≤ 64)]
        exact byte_widen (byte (d.regs.rsi.toBitVec >>> 1))
      · rename_i hheader
        rw [hz] at hheader
        have hh : (d.regs.rsi.toBitVec >>> 1).toNat < 16 := by
          simp only [BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec]
          omega
        have hb := hm.header (d.regs.rsi.toBitVec >>> 1) (by simpa using hin) hh
        simp only [Effects.All]
        refine returns_step h48 (u8_fetch_48_at base hc) ?_
        simp_mmap_at
        simp [-Bool.forall_bool, hb, Effects.All]
        refine returns_step h53 (u8_fetch_53_at base hc) ?_
        simp_mmap_at
        refine returns_step h55 (u8_fetch_55_at base hc) ?_
        simp_mmap_at
        refine returns_step h59 (u8_fetch_59_at base hc) ?_
        simp_mmap_at
        simp [hret, Effects.All, returns, U8Result, BitVec.take]
        apply UInt64.toBitVec_inj.mp
        rw [BitVec.extractLsb'_setWidth_of_le (by decide : 0 + 32 ≤ 64)]
        exact byte_widen (byte (d.regs.rsi.toBitVec >>> 1))

  · simp only [ite_eq_right hin]
    have hin' := hin
    refine returns_step h40 (u8_fetch_40_at base hc) ?_
    simp_mmap_at
    have hcond : (size.toNat : Int) % 18446744073709551616 ≤ (d.regs.rsi.toNat : Int) >>> 1 := by
      change (size.toNat : Int) % (18446744073709551616 : Int) ≤ ((d.regs.rsi.toNat >>> 1 : Nat) : Int)
      omega
    split
    · simp only [Effects.All]
      refine returns_step h53 (u8_fetch_53_at base hc) ?_
      simp_mmap_at
      refine returns_step h55 (u8_fetch_55_at base hc) ?_
      simp_mmap_at
      refine returns_step h59 (u8_fetch_59_at base hc) ?_
      simp_mmap_at
      simp [hret, Effects.All, returns, U8Result, BitVec.take, hin']
    · rename_i hb
      exact False.elim (hb hcond)

end Mochi.Machine.Mmap
