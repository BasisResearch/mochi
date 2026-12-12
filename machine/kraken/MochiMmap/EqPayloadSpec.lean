import MochiMmap.EqRange

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The prepared payload suffix refines pointwise comparison of the whole
clamped range, using its proved equal header prefix and a standard libc contract. -/
theorem eq_payload_refines (owned : BitVec 64 → Prop) (available : DataMem → Prop)
    (runtime : MachineState → Effects) (A B : ByteArray) (start k : Nat)
    (d : MachineData) (base entry stop : Int64) (payload : UInt64)
    (a b c e : UInt8) (saved : Int)
    (hexec : EqExecutor (withRuntimeUsing fetchD entry runtime) base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hcall : BytesAt d.dmem (base+211).toBitVec [0xe8,a,b,c,e])
    (hcode : BytesAt d.dmem (base+216).toBitVec eqSuffixBytes)
    (ht : entry = base+216+rel32Offset a b c e)
    (hs : ∀ pc : Nat, pc < 226 → base+.ofNat pc ≠ stop) (hentry : entry ≠ stop)
    (hlen : d.regs.rcx.toNat = B.size) (hk : d.regs.rax.toNat = k) (hkl : k < B.size)
    (hoff : d.regs.rdi.toBitVec = BitVec.ofNat 64 (start+k))
    (hhead : 16 ≤ start+k)
    (hmap : Mem.loadInt d.dmem d.regs.r10.toBitVec 8 = some payload.toNat)
    (hb : ByteArrayMemory d.dmem d.regs.r9 B)
    (hread : ∀ j, j < B.size → 16 ≤ start+j →
      Mem.loadInt d.dmem (payload.toBitVec+BitVec.ofNat 64 (start+j)) 1 =
        some (A[start+j]?.getD 0).toNat)
    (hprefix : ∀ j, j < k → A[start+j]?.getD 0 = B[j]?.getD 0)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved)
    (hdisjoint : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp.toBitVec-8#64)+BitVec.ofNat 64 j)
    (havailable : available (eqCallData d base).dmem)
    (halign : (eqCallData d base).regs.rsp.toNat % 16 = 8)
    (hownedCode : ∀ j, j < eqSuffixBytes.length → owned ((base+216).toBitVec+BitVec.ofNat 64 j))
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt)
    (hownedRet : ∀ j, j < 8 → owned ((d.regs.rsp+40).toBitVec+BitVec.ofNat 64 j))
    (hownedLeft : ∀ j, j < B.size → 16 ≤ start+j →
      owned (payload.toBitVec+BitVec.ofNat 64 (start+j)))
    (hownedRight : ∀ j, j < B.size → owned (d.regs.r9.toBitVec+BitVec.ofNat 64 j+24#64))
    (hcontract : MemcmpContract owned available entry runtime) :
    runsWith (withRuntimeUsing fetchD entry runtime) stop
      (ByteReturn owned { d with regs := { d.regs with rsp := d.regs.rsp+40 } }
        (decide (∀ j, j < B.size → A[start+j]?.getD 0 = B[j]?.getD 0)).toNat.toUInt8) 16
      ⟨d,base+192⟩ := by
  have hne : d.regs.rax ≠ d.regs.rcx := by
    intro h
    have hh := congrArg UInt64.toNat h
    rw [hk,hlen] at hh
    omega
  apply eq_payload_prepare (withRuntimeUsing fetchD entry runtime) d base stop payload 10 _ hexec hc
    (fun pc hp => hs pc (by omega)) hne hmap
  intro f hf hpointer harray hcount
  have hmem : f.dmem = d.dmem := hf.memory
  have hsp : f.regs.rsp = d.regs.rsp := hf.stack
  have hcountNat : f.regs.rdx.toNat = B.size-k := by
    have h := congrArg BitVec.toNat hcount
    simp only [UInt64.toNat_toBitVec, BitVec.toNat_sub, hlen, hk] at h
    have hbound := hb.sizeBound
    omega
  have hcallf : BytesAt f.dmem (base+211).toBitVec [0xe8,a,b,c,e] := by
    simpa only [hmem] using hcall
  have hslotf : Mem.loadInt f.dmem (f.regs.rsp.toBitVec-8#64) 8 = some saved := by
    simpa only [hmem,hsp] using hslot
  have hdisjointf : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (f.regs.rsp.toBitVec-8#64)+BitVec.ofNat 64 j := by
    simpa only [hsp] using hdisjoint
  have hcallmem : ∀ p, owned p → (eqCallData f base).dmem.get? p = d.dmem.get? p := by
    intro p hp
    simpa only [hmem] using eqCallData.memory owned f base hdisjointf p hp
  have hresource : available (eqCallData f base).dmem := by
    simpa only [eqCallData,hmem,hsp] using havailable
  have hstack : (eqCallData f base).regs.rsp.toNat % 16 = 8 := by
    simpa only [eqCallData,hsp] using halign
  have hcodef : BytesAt (eqCallData f base).dmem (base+216).toBitVec eqSuffixBytes := by
    intro j hj
    exact (hcallmem _ (hownedCode j hj)).trans (hcode j hj)
  have hretf : Mem.loadInt (eqCallData f base).dmem
      ((eqCallData f base).regs.rsp+48).toBitVec 8 = some stop.toInt := by
    rw [eqCallData.returnStack]
    simp only [hsp]
    exact (Mem.loadInt_congr (fun j hj => hcallmem _ (hownedRet j hj))).trans hret
  have hownedRetf : ∀ j, j < 8 → owned
      (((eqCallData f base).regs.rsp+48).toBitVec+BitVec.ofNat 64 j) := by
    simpa only [eqCallData.returnStack,hsp] using hownedRet
  have hreadf : ∀ j, j < f.regs.rdx.toNat →
      Mem.loadInt (eqCallData f base).dmem (f.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 =
        some (A[start+(k+j)]?.getD 0).toNat ∧
      Mem.loadInt (eqCallData f base).dmem (f.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 =
        some (B[k+j]?.getD 0).toNat := by
    intro j hj
    have hbj : k+j < B.size := by omega
    have hheader : 16 ≤ start+(k+j) := by omega
    have hword : d.regs.rax.toBitVec = BitVec.ofNat 64 k := by rw [←hk]; simp
    have hleftAddr : f.regs.rdi.toBitVec+BitVec.ofNat 64 j =
        payload.toBitVec+BitVec.ofNat 64 (start+(k+j)) := by
      rw [hpointer,hoff]
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    have hrightAddr : f.regs.rsi.toBitVec+BitVec.ofNat 64 j =
        d.regs.r9.toBitVec+BitVec.ofNat 64 (k+j)+24#64 := by
      rw [harray,hword]
      simp only [BitVec.ofNat_add]
      ac_rfl
    constructor
    · rw [hleftAddr]
      rw [load_byte_frame _ (hcallmem _ (hownedLeft (k+j) hbj hheader))]
      exact hread (k+j) hbj hheader
    · rw [hrightAddr]
      rw [load_byte_frame _ (hcallmem _ (hownedRight (k+j) hbj))]
      have hindex : (BitVec.ofNat 64 (k+j)).toNat = k+j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have hbound := hb.sizeBound; omega)]
      simpa only [hindex] using hb.byte (BitVec.ofNat 64 (k+j)) (by simpa only [hindex] using hbj)
  apply runsWith_post_mono (h := eq_memcmp_call owned available runtime f base entry stop a b c e saved
    (fun j => A[start+(k+j)]?.getD 0) (fun j => B[k+j]?.getD 0)
    hexec hcallf ht (fun pc hlo hhi => hs pc hhi) hentry hslotf hdisjointf hresource hstack
    hcodef hownedCode hretf hownedRetf hreadf hcontract)
  intro t ht
  have hbool : (decide (∀ j, j < f.regs.rdx.toNat → A[start+(k+j)]?.getD 0 = B[k+j]?.getD 0)) =
      decide (∀ j, j < B.size → A[start+j]?.getD 0 = B[j]?.getD 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,hcountNat]
    exact (forall_range_suffix (fun j => A[start+j]?.getD 0 = B[j]?.getD 0)
      B.size k (by omega) hprefix).symm
  rw [hbool] at ht
  exact ByteReturn.frame (hf.addStack 40) ht

end Mochi.Machine.Mmap
