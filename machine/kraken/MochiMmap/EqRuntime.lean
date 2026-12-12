import MochiMmap.EqCallMemory

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_nonempty_refines_runtime (owned : BitVec 64 → Prop) (available : DataMem → Prop)
    (runtime : MachineState → Effects) (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base entry stop : Int64) (map payload : UInt64) (a b c relLast : UInt8)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hcall : BytesAt d.dmem (base+211).toBitVec [0xe8,a,b,c,relLast])
    (hsuffix : BytesAt d.dmem (base+216).toBitVec eqSuffixBytes)
    (target : entry = base+216+rel32Offset a b c relLast)
    (hr : ∀ pc : Nat, pc < 226 → base+.ofNat pc ≠ entry)
    (hrm : ∀ pc : Nat, 376 ≤ pc → pc < 383 → base+.ofNat pc ≠ entry)
    (hentry : entry ≠ stop)
    (hresources : EqCallMemory owned available
      { d with regs := { d.regs with rsp := d.regs.rsp-40 } } base)
    (hownedPayload : ∀ j, j < m.model.size → 16 ≤ j →
      owned (payload.toBitVec+BitVec.ofNat 64 j))
    (hownedArray : ∀ j, j < B.size → owned (d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64))
    (hcontract : MemcmpContract owned available entry runtime)
    (hf : BytesAt d.dmem (base+376).toBitVec eqFalseBytes)
    (hs : ∀ pc : Nat, pc < 383 → base+.ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMemory d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hsize : B.size = min n (m.model.size-min i m.model.size))
    (hnonempty : 0 < B.size)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith (withRuntimeUsing fetchD entry runtime) stop
      (ByteReturn owned d (m.eqAt i n B).toNat.toUInt8) 200 ⟨d,base⟩ := by
  let execute := withRuntimeUsing fetchD entry runtime
  have hexec := EqExecutor.runtime base entry runtime hr hrm
  apply eq_clamp_continue_exec (execute := execute) (d := d) (base := base)
    (stop := stop) (map := map) (size := m.model.size.toUInt64) (fuel := 176)
    (post := ByteReturn owned d (m.eqAt i n B).toNat.toUInt8) hexec hc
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
    apply eq_begin_loop execute e base stop 163 _ hexec hcode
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
    have hlimit : min B.size (16-min i m.model.size) ≤ 16 := by omega
    apply runsWith_fuel_mono (n := 16+9*min B.size (16-min i m.model.size)+3) (by omega)
    apply eq_header_loop execute (min B.size (16-min i m.model.size)) f base stop
      (min i m.model.size) B.size 0
      (fun j => m.model[min i m.model.size+j]?.getD 0) (fun j => B[j]?.getD 0)
      16 _ hexec hcodef (fun pc hp => hs pc (by omega))
    · have hbound := hm.1
      omega
    · exact hfstart
    · exact hflen
    · simp only [hzero]
      rfl
    · exact hnonempty
    · simp only [Nat.zero_add, hlimit]
    · intro j hj
      omega
    · intro j hj
      have hjb : j < B.size := by omega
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
      apply runsWith_fuel_mono (n := 8) (by decide)
      apply runsWith_post_mono (h := eq_false_returns_exec execute g base stop hexec
        (by simpa only [hgm] using hc) (by simpa only [hgm] using hf) hs
        (by simpa only [hgm, hgs] using hret))
      intro t ht
      exact ByteReturn.ofWord owned ((hframe.trans (hfg.frame.addStack 40)).result ht)
    · intro g hfg hlast hall
      have htrue : m.eqAt i n B = true := (eqAt_bytes_iff m i n B hsize).mpr hall
      rw [htrue]
      have hgm : g.dmem = d.dmem := hfg.frame.memory.trans hfmem
      have hgs : g.regs.rsp+40 = d.regs.rsp := by simpa only [hfg.frame.stack] using hfsp
      apply runsWith_fuel_mono (n := 4) (by decide)
      apply runsWith_post_mono (h := eq_true_returns_exec execute g base stop hexec
        (by simpa only [hgm] using hc) (fun pc hp => hs pc (by omega))
        (by simpa only [hgm, hgs] using hret))
      intro t ht
      exact ByteReturn.ofWord owned ((hframe.trans (hfg.frame.addStack 40)).result ht)
    · intro g hfg hlast hoff hall
      have hgm : g.dmem = d.dmem := hfg.frame.memory.trans hfmem
      have hgs : g.regs.rsp+40 = d.regs.rsp := by simpa only [hfg.frame.stack] using hfsp
      by_cases hcomplete : min B.size (16-min i m.model.size) = B.size
      · have hall' : ∀ j, j < B.size →
            m.model[min i m.model.size+j]?.getD 0 = B[j]?.getD 0 := by
          simpa only [hcomplete] using hall
        have htrue : m.eqAt i n B = true := (eqAt_bytes_iff m i n B hsize).mpr hall'
        rw [htrue]
        have heq : g.regs.rax = g.regs.rcx := by
          apply UInt64.toNat_inj.mp
          simpa only [hfg.length, hflen, hcomplete] using hlast
        apply runsWith_fuel_mono (n := 8) (by decide)
        apply runsWith_post_mono (h := eq_payload_complete execute g base stop hexec
          (by simpa only [hgm] using hc) (fun pc hp => hs pc (by omega)) heq
          (by simpa only [hgm, hgs] using hret))
        intro t ht
        exact ByteReturn.ofWord owned ((hframe.trans (hfg.frame.addStack 40)).result ht)
      · have hklt : min B.size (16-min i m.model.size) < B.size := by omega
        have hheader : 16 ≤ min i m.model.size+min B.size (16-min i m.model.size) := by omega
        have hgmap : g.regs.r10 = map := hfg.mapPointer.trans (hmap.trans hemap)
        have hgarray : g.regs.r9 = d.regs.rcx := hfg.array.trans hfarray
        have hglen : g.regs.rcx.toNat = B.size := by simpa only [hfg.length] using hflen
        have hresourcesg := hresources.frame ((he.frame.trans hef).trans hfg.frame)
        obtain ⟨saved,hslot⟩ := hresourcesg.slot
        have hmapg : Mem.loadInt g.dmem g.regs.r10.toBitVec 8 = some payload.toNat := by
          simpa only [hgm,hgmap] using hm.2.payloadPointer
        have hbg : ByteArrayMemory g.dmem g.regs.r9 B := by
          simpa only [hgm,hgarray] using hb
        have hreadg : ∀ j, j < B.size → 16 ≤ min i m.model.size+j →
            Mem.loadInt g.dmem (payload.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)) 1 =
              some (m.model[min i m.model.size+j]?.getD 0).toNat := by
          intro j hj hj16
          have hji : min i m.model.size+j < m.model.size := by omega
          have hindex : (BitVec.ofNat 64 (min i m.model.size+j)).toNat = min i m.model.size+j := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have hbound := hm.1; omega)]
          simpa only [hgm,hindex] using hm.2.payloadByte
            (BitVec.ofNat 64 (min i m.model.size+j))
            (by simpa only [hindex,hmword] using hji) (by simpa only [hindex] using hj16)
        apply runsWith_post_mono (h := eq_payload_refines owned available runtime m.model B
          (min i m.model.size) (min B.size (16-min i m.model.size)) g base entry stop payload
          a b c relLast saved hexec (by simpa only [hgm] using hc)
          (by simpa only [hgm] using hcall) (by simpa only [hgm] using hsuffix) target
          (fun pc hp => hs pc (by omega)) hentry hglen hlast hklt hoff hheader hmapg hbg hreadg hall
          hslot hresourcesg.disjoint hresourcesg.resource hresourcesg.alignment hresourcesg.code
          (by simpa only [hgm,hgs] using hret) hresourcesg.returnAddress
          (fun j hj hj16 => hownedPayload (min i m.model.size+j) (by omega) hj16)
          (fun j hj => by simpa only [hgarray] using hownedArray j hj) hcontract)
        intro t ht
        have hbool : decide (∀ j, j < B.size →
            m.model[min i m.model.size+j]?.getD 0 = B[j]?.getD 0) = m.eqAt i n B := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact (eqAt_bytes_iff m i n B hsize).symm
        rw [hbool] at ht
        exact ByteReturn.frame (hframe.trans (hfg.frame.addStack 40)) ht

/-- The complete compiled eqAt entry returns the existing Lean Boolean for every
Nat offset and length, under explicit mapping, runtime and ownership premises. -/
theorem eq_refines_runtime (owned : BitVec 64 → Prop) (available : DataMem → Prop)
    (runtime : MachineState → Effects) (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (d : MachineData) (base entry stop : Int64) (map payload : UInt64) (a b c relLast : UInt8)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hcall : BytesAt d.dmem (base+211).toBitVec [0xe8,a,b,c,relLast])
    (hsuffix : BytesAt d.dmem (base+216).toBitVec eqSuffixBytes)
    (target : entry = base+216+rel32Offset a b c relLast)
    (hr : ∀ pc : Nat, pc < 226 → base+.ofNat pc ≠ entry)
    (hrm : ∀ pc : Nat, 376 ≤ pc → pc < 383 → base+.ofNat pc ≠ entry)
    (hentry : entry ≠ stop)
    (hresources : EqCallMemory owned available
      { d with regs := { d.regs with rsp := d.regs.rsp-40 } } base)
    (hownedPayload : ∀ j, j < m.model.size → 16 ≤ j →
      owned (payload.toBitVec+BitVec.ofNat 64 j))
    (hownedArray : ∀ j, j < B.size → owned (d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64))
    (hcontract : MemcmpContract owned available entry runtime)
    (hf : BytesAt d.dmem (base+376).toBitVec eqFalseBytes)
    (hs : ∀ pc : Nat, pc < 383 → base+.ofNat pc ≠ stop)
    (hm : Represents m d map payload) (hb : ByteArrayMemory d.dmem d.regs.rcx B)
    (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith (withRuntimeUsing fetchD entry runtime) stop
      (ByteReturn owned d (m.eqAt i n B).toNat.toUInt8) 200 ⟨d,base⟩  := by
  let execute := withRuntimeUsing fetchD entry runtime
  have hexec := EqExecutor.runtime base entry runtime hr hrm
  by_cases hsize : B.size = min n (m.model.size-min i m.model.size)
  · by_cases hb0 : B.size = 0
    · apply runsWith_fuel_mono (n := 44) (by decide)
      apply runsWith_post_mono (h := eq_empty_refines_exec execute m i n B d base stop map payload
        hexec hc (fun pc hp => hs pc (by omega)) hm hb.toByteArrayMeta hi hn
        (hsize.symm.trans hb0) hb0 hret)
      intro t ht
      simpa only [boolWord_byte] using ByteReturn.ofWord owned ht
    · exact eq_nonempty_refines_runtime owned available runtime m i n B d base entry stop map payload
        a b c relLast hc hcall hsuffix target hr hrm hentry hresources hownedPayload hownedArray hcontract
        hf hs hm hb hi hn hsize (by omega) hret
  · apply runsWith_fuel_mono (n := 40) (by decide)
    apply runsWith_post_mono (h := eq_mismatch_refines_exec execute m i n B d base stop map payload
      hexec hc (fun pc hp => hs pc (by omega)) hm hb.toByteArrayMeta hi hn hsize hret)
    intro t ht
    simpa only [boolWord_byte] using ByteReturn.ofWord owned ht

end Mochi.Machine.Mmap
