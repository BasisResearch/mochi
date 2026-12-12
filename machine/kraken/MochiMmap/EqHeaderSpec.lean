import MochiMmap.EqPayload

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_payload_complete (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base+.ofNat pc ≠ stop)
    (heq : d.regs.rax = d.regs.rcx)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+40 } } 1) 8
      ⟨d,base+192⟩ := by
  refine runsWith_step (hexec.code _ 192 (by decide)) (hs 192 (by decide)) (eq_fetch_192 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 195 (by decide)) (hs 195 (by decide)) (eq_fetch_195 base hc) ?_
  simp_mmap_at
  simp only [heq, BitVec.sub_self, ↓reduceIte, Effects.All]
  apply runsWith_fuel_mono (n := 4) (by decide)
  exact eq_true_returns_exec execute _ base stop hexec hc hs hret

theorem WordFrame.addStack {d e : MachineData} (h : WordFrame d e) (n : UInt64) :
    WordFrame { d with regs := { d.regs with rsp := d.regs.rsp+n } }
      { e with regs := { e.regs with rsp := e.regs.rsp+n } } := by
  refine ⟨h.memory,h.vectors,?_,h.rbx,h.rbp,h.r12,h.r13,h.r14,h.r15⟩
  simp only [h.stack]

/-- Every nonempty comparison contained in the saved header returns exactly
the existing Lean eqAt result, with a finite instruction bound and full frame. -/
theorem eq_header_refines (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hf : BytesAt d.dmem (base+376).toBitVec eqFalseBytes)
    (hs : ∀ pc : Nat, pc < 383 → base+.ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMemory d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hsize : B.size = min n (m.model.size-min i m.model.size))
    (hnonempty : 0 < B.size)
    (hheader : min i m.model.size+B.size ≤ 16)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop (U8Result d (m.eqAt i n B).toNat.toUInt64) 192 ⟨d,base⟩ := by
  have hexec := EqExecutor.base base
  rw [←runsWith_base fetchD]
  apply eq_clamp_continue_exec (execute := stepWith fetchD) (d := d) (base := base)
    (stop := stop) (map := map) (size := m.model.size.toUInt64) (fuel := 168)
    (post := U8Result d (m.eqAt i n B).toNat.toUInt64) hexec hc
  · intro pc hp
    exact hs pc (by omega)
  · exact hm.2.tag
  · exact hm.2.mapPointer
  · exact hm.2.sizeWord
  · intro e he
    have hemem : e.dmem = d.dmem := he.frame.memory
    have hearray : e.regs.r9 = d.regs.rcx := he.array
    have hesp : e.regs.rsp+40 = d.regs.rsp := he.returnFrame.stack
    have hcode : BytesAt e.dmem base.toBitVec eqPrefixBytes := by
      simpa only [hemem] using hc
    have htag : Mem.loadInt e.dmem (e.regs.r9.toBitVec+7#64) 1 = some 248 := by
      simpa only [hemem, hearray] using hb.tag
    have helen : e.regs.rcx.toNat = B.size := by
      exact (he.lengthNat m d map i n ⟨e,base+90⟩ hm.1 hi hn).trans hsize.symm
    have hwordsize : Mem.loadInt e.dmem (e.regs.r9.toBitVec+8#64) 8 = some e.regs.rcx.toNat := by
      simpa only [hemem, hearray, helen] using hb.size
    have henonzero : e.regs.rcx ≠ 0 := by
      intro hz
      have hzero := congrArg UInt64.toNat hz
      simp only [helen, show (0 : UInt64).toNat = 0 by rfl] at hzero
      omega
    have hmword : m.model.size.toUInt64.toNat = m.model.size := by
      have hbound := hm.1
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hestart : e.regs.r8.toNat = min i m.model.size := by
      rw [he.start]
      have hmth := (clampWords_toNat m.model.size.toUInt64 d.regs.rsi d.regs.rdx i n
        (by simpa only [hmword] using hm.1) hi hn).1
      simpa only [hmword] using hmth
    have hemap : e.regs.r10 = map := he.mapPointer
    have hestartWord : e.regs.r8.toBitVec = BitVec.ofNat 64 (min i m.model.size) := by
      rw [←hestart]
      simp
    apply eq_begin_loop (stepWith fetchD) e base stop 155 _ hexec hcode
      (fun pc hp => hs pc (by omega)) htag hwordsize henonzero
    intro f hef hstart harray hmap hlen hzero hpointer
    have hfmem : f.dmem = d.dmem := hef.memory.trans hemem
    have hfarray : f.regs.r9 = d.regs.rcx := harray.trans hearray
    have hflen : f.regs.rcx.toNat = B.size := by simpa only [hlen] using helen
    have hfstart : f.regs.r8.toNat = min i m.model.size := by simpa only [hstart] using hestart
    have hfsp : f.regs.rsp+40 = d.regs.rsp := by simpa only [hef.stack] using hesp
    have hframe : WordFrame d { f with regs := { f.regs with rsp := f.regs.rsp+40 } } :=
      he.returnFrame.trans (hef.addStack 40)
    have hcodef : BytesAt f.dmem base.toBitVec eqPrefixBytes := by
      simpa only [hfmem] using hc
    have hlimit : min B.size (16-min i m.model.size) = B.size := by omega
    apply runsWith_fuel_mono (n := 8+9*B.size+3) (by omega)
    apply eq_header_loop (stepWith fetchD) B.size f base stop
      (min i m.model.size) B.size 0
      (fun j => m.model[min i m.model.size+j]?.getD 0) (fun j => B[j]?.getD 0)
      8 _ hexec hcodef (fun pc hp => hs pc (by omega))
    · omega
    · exact hfstart
    · exact hflen
    · simp only [hzero]
      rfl
    · exact hnonempty
    · simp only [Nat.zero_add, hlimit]
    · intro j hj
      omega
    · intro j hj
      have hjb : j < B.size := by simpa only [hlimit] using hj
      have hji : min i m.model.size+j < m.model.size := by omega
      have hji16 : min i m.model.size+j < 16 := by omega
      have hindex : (BitVec.ofNat 64 (min i m.model.size+j)).toNat = min i m.model.size+j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hjword : (BitVec.ofNat 64 j).toNat = j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      constructor
      · have hmread := hm.2.header (BitVec.ofNat 64 (min i m.model.size+j))
          (by simpa only [hindex, hmword] using hji) (by simpa only [hindex] using hji16)
        simp only [hindex] at hmread
        simpa only [hfmem, hpointer, hemap, hestartWord,
          BitVec.ofNat_add, BitVec.add_assoc] using hmread
      · have hbread := hb.byte (BitVec.ofNat 64 j) (by simpa only [hjword] using hjb)
        simpa only [hfmem, hfarray, hjword] using hbread
    · intro g hfg hdifferent
      have hfalse : m.eqAt i n B = false := by
        cases hv : m.eqAt i n B with
        | false => rfl
        | true =>
          obtain ⟨j,hj,hne⟩ := hdifferent
          exact False.elim (hne ((eqAt_bytes_iff m i n B hsize).mp hv j hj))
      rw [hfalse]
      have hgm : g.dmem = d.dmem := hfg.frame.memory.trans hfmem
      have hgs : g.regs.rsp+40 = d.regs.rsp := by simpa only [hfg.frame.stack] using hfsp
      apply runsWith_post_mono (h := eq_false_returns_exec (stepWith fetchD) g base stop hexec
        (by simpa only [hgm] using hc) (by simpa only [hgm] using hf) hs
        (by simpa only [hgm, hgs] using hret))
      intro t ht
      exact (hframe.trans (hfg.frame.addStack 40)).result ht
    · intro g hfg hlast hall
      have htrue : m.eqAt i n B = true := (eqAt_bytes_iff m i n B hsize).mpr hall
      rw [htrue]
      have hgm : g.dmem = d.dmem := hfg.frame.memory.trans hfmem
      have hgs : g.regs.rsp+40 = d.regs.rsp := by simpa only [hfg.frame.stack] using hfsp
      apply runsWith_fuel_mono (n := 4) (by decide)
      apply runsWith_post_mono (h := eq_true_returns_exec (stepWith fetchD) g base stop hexec
        (by simpa only [hgm] using hc) (fun pc hp => hs pc (by omega))
        (by simpa only [hgm, hgs] using hret))
      intro t ht
      exact (hframe.trans (hfg.frame.addStack 40)).result ht
    · intro g hfg hlast hoff hall
      have hall' : ∀ j, j < B.size →
          m.model[min i m.model.size+j]?.getD 0 = B[j]?.getD 0 := by
        simpa only [hlimit] using hall
      have htrue : m.eqAt i n B = true := (eqAt_bytes_iff m i n B hsize).mpr hall'
      rw [htrue]
      have hgm : g.dmem = d.dmem := hfg.frame.memory.trans hfmem
      have hgs : g.regs.rsp+40 = d.regs.rsp := by simpa only [hfg.frame.stack] using hfsp
      have heq : g.regs.rax = g.regs.rcx := by
        apply UInt64.toNat_inj.mp
        simpa only [hfg.length, hflen, hlimit] using hlast
      apply runsWith_post_mono (h := eq_payload_complete (stepWith fetchD) g base stop hexec
        (by simpa only [hgm] using hc) (fun pc hp => hs pc (by omega)) heq
        (by simpa only [hgm, hgs] using hret))
      intro t ht
      exact (hframe.trans (hfg.frame.addStack 40)).result ht

/-- The whole header-contained entry point, including length mismatches and
empty comparisons, equals the original Lean body for every Nat argument. -/
theorem eq_header_all_refines (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hf : BytesAt d.dmem (base+376).toBitVec eqFalseBytes)
    (hs : ∀ pc : Nat, pc < 383 → base+.ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMemory d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hheader : min i m.model.size+min n (m.model.size-min i m.model.size) ≤ 16)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop (U8Result d (m.eqAt i n B).toNat.toUInt64) 192 ⟨d,base⟩ := by
  by_cases hsize : B.size = min n (m.model.size-min i m.model.size)
  · by_cases hb0 : B.size = 0
    · apply returnsWith_fuel_mono (n := 44) (by decide)
      exact eq_empty_refines m i n B d base stop map payload hc
        (fun pc hp => hs pc (by omega)) hm hb.toByteArrayMeta hi hn
        (hsize.symm.trans hb0) hb0 hret
    · exact eq_header_refines m i n B d base stop map payload hc hf hs hm hb hi hn hsize
        (by omega) (by simpa only [hsize] using hheader) hret
  · apply returnsWith_fuel_mono (n := 40) (by decide)
    exact eq_mismatch_refines m i n B d base stop map payload hc
      (fun pc hp => hs pc (by omega)) hm hb.toByteArrayMeta hi hn hsize hret

end Mochi.Machine.Mmap
