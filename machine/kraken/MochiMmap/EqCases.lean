import MochiMmap.EqExecutor
import MochiMmap.EqClamp
import MochiMmap.ByteArrayABI

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_mismatch_tail_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64) (size : UInt64)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.r9.toBitVec+7#64) 1 = some 248)
    (hsize : Mem.loadInt d.dmem (d.regs.r9.toBitVec+8#64) 8 = some size.toNat)
    (hne : size.toNat ≠ d.regs.rcx.toNat)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+40 } } 0) 16
      ⟨d,base+90⟩ := by
  refine runsWith_step (hexec.code _ 90 (by decide)) (hs 90 (by decide)) (eq_fetch_90 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hexec.code _ 95 (by decide)) (hs 95 (by decide)) (eq_fetch_95 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 101 (by decide)) (hs 101 (by decide)) (eq_fetch_101 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hexec.code _ 103 (by decide)) (hs 103 (by decide)) (eq_fetch_103 base hc) ?_
  simp_mmap_at
  simp [hsize, Effects.All]
  refine runsWith_step (hexec.code _ 107 (by decide)) (hs 107 (by decide)) (eq_fetch_107 base hc) ?_
  simp_mmap_at
  simp only [bv_sub_zero_nat, UInt64.toNat_toBitVec, hne, ↓reduceIte, Effects.All]
  refine runsWith_step (hexec.code _ 184 (by decide)) (hs 184 (by decide)) (eq_fetch_184 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 188 (by decide)) (hs 188 (by decide)) (eq_fetch_188 base hc) ?_
  simp_mmap_at
  have hstack : Mem.loadInt d.dmem (40#64+d.regs.rsp.toBitVec) 8 = some stop.toInt := by
    simpa only [UInt64.toBitVec_add, show (40 : UInt64).toBitVec = 40#64 by rfl,
      BitVec.add_comm] using hret
  rw [hstack]
  simp [Effects.All, runsWith, U8Result, BitVec.add_comm]

theorem eq_mismatch_tail (d : MachineData) (base stop : Int64) (size : UInt64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.r9.toBitVec+7#64) 1 = some 248)
    (hsize : Mem.loadInt d.dmem (d.regs.r9.toBitVec+8#64) 8 = some size.toNat)
    (hne : size.toNat ≠ d.regs.rcx.toNat)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+40 } } 0) 16
      ⟨d,base+90⟩ := by
  simpa only [runsWith_base] using
    eq_mismatch_tail_exec (stepWith fetchD) d base stop size (EqExecutor.base base) hc hs htag hsize hne hret


theorem eq_empty_tail_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.r9.toBitVec+7#64) 1 = some 248)
    (hsize : Mem.loadInt d.dmem (d.regs.r9.toBitVec+8#64) 8 = some 0)
    (hlen : d.regs.rcx = 0)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+40 } } 1) 20
      ⟨d,base+90⟩ := by
  refine runsWith_step (hexec.code _ 90 (by decide)) (hs 90 (by decide)) (eq_fetch_90 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hexec.code _ 95 (by decide)) (hs 95 (by decide)) (eq_fetch_95 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 101 (by decide)) (hs 101 (by decide)) (eq_fetch_101 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hexec.code _ 103 (by decide)) (hs 103 (by decide)) (eq_fetch_103 base hc) ?_
  simp_mmap_at
  simp [hsize, hlen, Effects.All]
  refine runsWith_step (hexec.code _ 107 (by decide)) (hs 107 (by decide)) (eq_fetch_107 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 109 (by decide)) (hs 109 (by decide)) (eq_fetch_109 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, hlen, Effects.All]
  intro test_af
  refine runsWith_step (hexec.code _ 112 (by decide)) (hs 112 (by decide)) (eq_fetch_112 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 179 (by decide)) (hs 179 (by decide)) (eq_fetch_179 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 184 (by decide)) (hs 184 (by decide)) (eq_fetch_184 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 188 (by decide)) (hs 188 (by decide)) (eq_fetch_188 base hc) ?_
  simp_mmap_at
  have hstack : Mem.loadInt d.dmem (40#64+d.regs.rsp.toBitVec) 8 = some stop.toInt := by
    simpa only [UInt64.toBitVec_add, show (40 : UInt64).toBitVec = 40#64 by rfl,
      BitVec.add_comm] using hret
  rw [hstack]
  simp [Effects.All, runsWith, U8Result, BitVec.add_comm]

theorem eq_empty_tail (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.r9.toBitVec+7#64) 1 = some 248)
    (hsize : Mem.loadInt d.dmem (d.regs.r9.toBitVec+8#64) 8 = some 0)
    (hlen : d.regs.rcx = 0)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+40 } } 1) 20
      ⟨d,base+90⟩ := by
  simpa only [runsWith_base] using
    eq_empty_tail_exec (stepWith fetchD) d base stop (EqExecutor.base base) hc hs htag hsize hlen hret


theorem slice_length (B : ByteArray) (i n : Nat) :
    (B.extract i (i+n)).size = min n (B.size - min i B.size) := by
  rw [ByteArray.size_extract]
  omega

theorem eqAt_size_false (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (hne : B.size ≠ min n (m.model.size-min i m.model.size)) : m.eqAt i n B = false := by
  cases he : m.eqAt i n B with
  | false => rfl
  | true =>
    have harray := (Mochi.Disk.Mmap.eqAt_iff m i n B).mp he
    have hsize := congrArg ByteArray.size harray
    have hs : min n (m.model.size-min i m.model.size) = B.size := by
      simpa only [Mochi.Disk.Mmap.slice, slice_length] using hsize
    exact False.elim (hne hs.symm)

theorem eqAt_empty_true (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (hlen : min n (m.model.size-min i m.model.size) = 0) (hb : B.size = 0) :
    m.eqAt i n B = true := by
  apply (Mochi.Disk.Mmap.eqAt_iff m i n B).mpr
  have hs : (m.slice i n).size = 0 := by
    simpa only [Mochi.Disk.Mmap.slice, slice_length] using hlen
  exact (ByteArray.size_eq_zero_iff.mp hs).trans (ByteArray.size_eq_zero_iff.mp hb).symm

/-- Restore the stack reservation before using the common return-frame rule. -/
theorem EqClampResult.returnFrame {d : MachineData} {map size : UInt64} {t : MachineState}
    (h : EqClampResult d map size t) :
    WordFrame d { t.data with regs := { t.data.regs with rsp := t.data.regs.rsp+40 } } := by
  refine ⟨h.frame.memory, h.frame.vectors, ?_, h.frame.rbx, h.frame.rbp,
    h.frame.r12, h.frame.r13, h.frame.r14, h.frame.r15⟩
  change t.data.regs.rsp+40 = d.regs.rsp
  rw [h.frame.stack]
  exact UInt64.sub_add_cancel d.regs.rsp 40

theorem EqClampResult.lengthNat (m : Mochi.Disk.Mmap) (d : MachineData)
    (map : UInt64) (i n : Nat) (t : MachineState)
    (h : EqClampResult d map m.model.size.toUInt64 t)
    (hs : m.model.size < 2^63) (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx) :
    t.data.regs.rcx.toNat = min n (m.model.size-min i m.model.size) := by
  have hsize : m.model.size.toUInt64.toNat = m.model.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
  have hmath := clampWords_toNat m.model.size.toUInt64 d.regs.rsi d.regs.rdx i n
    (by simpa only [hsize] using hs) hi hn
  rw [h.length]
  simpa only [hsize] using hmath.2

/-- The length-mismatch path returns exactly the existing Lean Boolean body. -/
theorem eq_mismatch_refines_exec (execute : MachineState → Effects) (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMeta d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hne : B.size ≠ min n (m.model.size-min i m.model.size))
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith execute stop (U8Result d (m.eqAt i n B).toNat.toUInt64) 40 ⟨d,base⟩ := by
  rw [eqAt_size_false m i n B hne]
  apply eq_clamp_continue_exec (execute := execute) (d := d) (base := base) (stop := stop) (map := map)
    (size := m.model.size.toUInt64) (fuel := 16) (post := U8Result d 0) hexec hc
  · intro pc hp
    exact hs pc (by omega)
  · exact hm.2.tag
  · exact hm.2.mapPointer
  · exact hm.2.sizeWord
  · intro e he
    have hmem : e.dmem = d.dmem := he.frame.memory
    have harray : e.regs.r9 = d.regs.rcx := he.array
    have hstack : e.regs.rsp+40 = d.regs.rsp := he.returnFrame.stack
    have hcode : BytesAt e.dmem base.toBitVec eqPrefixBytes := by
      simpa only [hmem] using hc
    have htag : Mem.loadInt e.dmem (e.regs.r9.toBitVec+7#64) 1 = some 248 := by
      simpa only [hmem, harray] using hb.tag
    have hsize : Mem.loadInt e.dmem (e.regs.r9.toBitVec+8#64) 8 = some B.size.toUInt64.toNat := by
      simpa only [hmem, harray, hb.natSize] using hb.size
    have hlen := he.lengthNat m d map i n ⟨e,base+90⟩ hm.1 hi hn
    have hne' : B.size.toUInt64.toNat ≠ e.regs.rcx.toNat := by
      simpa only [hb.natSize, hlen] using hne
    have hr : Mem.loadInt e.dmem (e.regs.rsp+40).toBitVec 8 = some stop.toInt := by
      simpa only [hmem, hstack] using hret
    apply runsWith_post_mono (h := eq_mismatch_tail_exec execute e base stop B.size.toUInt64
      hexec hcode hs htag hsize hne' hr)
    intro t ht
    exact he.returnFrame.result ht

theorem eq_mismatch_refines (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMeta d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hne : B.size ≠ min n (m.model.size-min i m.model.size))
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop (U8Result d (m.eqAt i n B).toNat.toUInt64) 40 ⟨d,base⟩ := by
  simpa only [runsWith_base] using
    eq_mismatch_refines_exec (stepWith fetchD) m i n B d base stop map payload
      (EqExecutor.base base) hc hs hm hb hi hn hne hret


/-- The empty-slice/empty-array path returns the existing Lean true value. -/
theorem eq_empty_refines_exec (execute : MachineState → Effects) (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMeta d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hlen : min n (m.model.size-min i m.model.size) = 0) (hb0 : B.size = 0)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith execute stop (U8Result d (m.eqAt i n B).toNat.toUInt64) 44 ⟨d,base⟩ := by
  rw [eqAt_empty_true m i n B hlen hb0]
  apply eq_clamp_continue_exec (execute := execute) (d := d) (base := base) (stop := stop) (map := map)
    (size := m.model.size.toUInt64) (fuel := 20) (post := U8Result d 1) hexec hc
  · intro pc hp
    exact hs pc (by omega)
  · exact hm.2.tag
  · exact hm.2.mapPointer
  · exact hm.2.sizeWord
  · intro e he
    have hmem : e.dmem = d.dmem := he.frame.memory
    have harray : e.regs.r9 = d.regs.rcx := he.array
    have hstack : e.regs.rsp+40 = d.regs.rsp := he.returnFrame.stack
    have hcode : BytesAt e.dmem base.toBitVec eqPrefixBytes := by
      simpa only [hmem] using hc
    have htag : Mem.loadInt e.dmem (e.regs.r9.toBitVec+7#64) 1 = some 248 := by
      simpa only [hmem, harray] using hb.tag
    have hsize : Mem.loadInt e.dmem (e.regs.r9.toBitVec+8#64) 8 = some 0 := by
      simpa [hmem, harray, hb0] using hb.size
    have hlen' := he.lengthNat m d map i n ⟨e,base+90⟩ hm.1 hi hn
    have hzero : e.regs.rcx = 0 := by
      apply UInt64.toNat_inj.mp
      simpa only [hlen, show (0 : UInt64).toNat = 0 by rfl] using hlen'
    have hr : Mem.loadInt e.dmem (e.regs.rsp+40).toBitVec 8 = some stop.toInt := by
      simpa only [hmem, hstack] using hret
    apply runsWith_post_mono (h := eq_empty_tail_exec execute e base stop hexec hcode hs htag hsize hzero hr)
    intro t ht
    exact he.returnFrame.result ht

theorem eq_empty_refines (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base + .ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMeta d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hlen : min n (m.model.size-min i m.model.size) = 0) (hb0 : B.size = 0)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop (U8Result d (m.eqAt i n B).toNat.toUInt64) 44 ⟨d,base⟩ := by
  simpa only [runsWith_base] using
    eq_empty_refines_exec (stepWith fetchD) m i n B d base stop map payload
      (EqExecutor.base base) hc hs hm hb hi hn hlen hb0 hret


end Mochi.Machine.Mmap
