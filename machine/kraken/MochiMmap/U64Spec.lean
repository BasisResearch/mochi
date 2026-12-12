import MochiMmap.U64Bad
import MochiMmap.U64Small
import MochiMmap.WordBits
import MochiMmap.U8Spec

namespace Mochi.Machine.Mmap

theorem u64_body (m : Mochi.Disk.Mmap) (i : Nat) :
    m.u64 i = Mochi.Disk.rdU64 m.model i := rfl

theorem NatArgument.even8 {n : Nat} {a : UInt64} (h : NatArgument n a) (hn : 2^63 ≤ n) :
    (a.toBitVec.take 8 &&& 1#8) = 0#8 := by
  have ha : a.toNat % 2 = 0 := by simpa [NatArgument, show ¬n < 2^63 by omega] using h
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.take, Nat.mod_mod_of_dvd, ha] using ha

theorem NatArgument.odd8 {n : Nat} {a : UInt64} (h : NatArgument n a) (hn : n < 2^63) :
    (a.toBitVec.take 8 &&& 1#8) = 1#8 := by
  have ha : a.toNat = 2*n + 1 := by simpa [NatArgument, hn] using h
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, Nat.mod_mod_of_dvd, ha]

/-- For every non-scalar Nat offset the compiled u64 entry point returns the
existing Lean body's zero, encoded as a scalar Nat. -/
theorem u64_large_refines (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7#64) 1 = some 254)
    (hi : 2^63 ≤ i) (hsize : m.model.size < 2^63)
    (ha : NatArgument i d.regs.rsi)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchC stop
      (U8Result d ((m.u64 i).toUInt64 + (m.u64 i).toUInt64 + 1)) 16 ⟨d, base⟩ := by
  have hbody : m.u64 i = 0 := by
    rw [u64_body]
    unfold Mochi.Disk.rdU64
    rw [ite_eq_right (by omega)]
  rw [hbody]
  exact u64_even_returns d base stop hc hs htag (ha.even8 hi) hret

/-- The compiled bounds checks return the existing Lean body's zero for every
short file or offset past its last complete word. -/
theorem u64_bad_refines_exec (execute : MachineState → Effects) (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hbad : m.model.size < 8 ∨ m.model.size - 8 < i)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (U8Result d ((m.u64 i).toUInt64 + (m.u64 i).toUInt64 + 1)) 40 ⟨d, base⟩ := by
  have hbody : m.u64 i = 0 := by
    rw [u64_body]
    unfold Mochi.Disk.rdU64
    rw [ite_eq_right (by omega)]
  rw [hbody]
  by_cases hi : i < 2^63
  · have hmodelSize := hm.1
    have hn : m.model.size.toUInt64.toNat = m.model.size := by
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hindex := (ha.scalar hi).2
    apply u64_bad_returns_exec execute d base stop map payload m.model.size.toUInt64
      (fun j => m.model[j.toNat]?.getD 0) hexec hc hs hm.2 (ha.odd8 hi)
    · simpa only [hn] using hm.1
    · simpa only [hn, hindex] using hbad
    · exact hret
  · have hr := u64_even_returns_exec execute d base stop hexec hc hs hm.2.tag (ha.even8 (by omega)) hret
    exact runsWith_fuel_mono (by decide : 16 ≤ 40) hr


theorem u64_bad_refines (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hbad : m.model.size < 8 ∨ m.model.size - 8 < i)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchC stop
      (U8Result d ((m.u64 i).toUInt64 + (m.u64 i).toUInt64 + 1)) 40 ⟨d, base⟩ := by
  simpa only [runsWith_base] using
    u64_bad_refines_exec (stepWith fetchC) m i d base stop map payload
      (U64Executor.base base) hc hs hm ha hbad hret

/-- Every scalar-valued word read returns the existing Lean body with its exact
scalar Nat tag. This includes valid reads and all rejected offsets. -/
theorem u64_scalar_refines_exec (execute : MachineState → Effects) (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hv : m.u64 i < 2^63)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (U8Result d ((m.u64 i).toUInt64 + (m.u64 i).toUInt64 + 1)) 128 ⟨d, base⟩ := by
  by_cases hin : i + 8 ≤ m.model.size
  · have hn : m.model.size.toUInt64.toNat = m.model.size := by
      have hsize := hm.1
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hi : i < 2^63 := by have hsize := hm.1; omega
    apply u64_word_returns_exec (execute := execute) (hexec := hexec) (map := map) (payload := payload) (size := m.model.size.toUInt64)
      (byte := fun k => m.model[k.toNat]?.getD 0) (i := i) (fuel := 8)
    · exact hc
    · intro pc hp
      exact hs pc (by omega)
    · exact hm.2
    · exact ha.odd8 hi
    · exact (ha.scalar hi).2
    · simpa only [hn] using hm.1
    · simpa only [hn] using hin
    · intro e hf hword
      have he : e.regs.rdi = (m.u64 i).toUInt64 := by
        apply UInt64.toBitVec_inj.mp
        rw [hword, wordBits_rdU64 m.model i hm.1 hin, u64_body]
        rfl
      have heval : e.regs.rdi.toNat < 2^63 := by
        rw [he]
        simpa [Nat.toUInt64, Nat.mod_eq_of_lt (show m.u64 i < 2^64 by omega)] using hv
      have hcode : BytesAt e.dmem base.toBitVec u64Bytes := by simpa only [hf.memory] using hc
      have hstack : Mem.loadInt e.dmem e.regs.rsp.toBitVec 8 = some stop.toInt := by
        simpa only [hf.memory, hf.stack] using hret
      apply runsWith_post_mono (h := u64_small_returns_exec execute e base stop hexec hcode hs heval hstack)
      intro t ht
      rw [he] at ht
      exact hf.result ht
  · exact runsWith_fuel_mono (by decide : 40 ≤ 128)
      (u64_bad_refines_exec execute m i d base stop map payload hexec hc hs hm ha (by omega) hret)


theorem u64_scalar_refines (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hv : m.u64 i < 2^63)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchC stop
      (U8Result d ((m.u64 i).toUInt64 + (m.u64 i).toUInt64 + 1)) 128 ⟨d, base⟩ := by
  simpa only [runsWith_base] using
    u64_scalar_refines_exec (stepWith fetchC) m i d base stop map payload
      (U64Executor.base base) hc hs hm ha hv hret

end Mochi.Machine.Mmap
