import MochiMmap.WordZeroExtend
import MochiMmap.MapHeaderBranch
import MochiMmap.MapHeaderCount
import MochiMmap.MapHeaderWords
import MochiMmap.MemoryReadable
import MochiMmap.Fragments

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def mapHeaderTinyBytes (large : Bool) : List UInt8 :=
  [0x0f,0xb6,0x10,0x41,0x88,0x55,0x10,0x41,0xf6,0xc4,2,
   0x0f,0x84,if large then 0xbe else 0xc6,0xfe,0xff,0xff,
   0x45,0x89,0xe4,0x42,0x0f,0xb7,0x44,0x20,0xfe,
   0x66,0x43,0x89,0x44,0x25,0x0e,
   0xe9,if large then 0xaa else 0xb2,0xfe,0xff,0xff]

def mapHeaderTinyTarget (large : Bool) (pc : Int64) : Int64 :=
  pc-.ofNat (if large then 305 else 297)

theorem map_header_tiny_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem pc = some ⟨3,plain .W32
      (.movzx (w' := .W8) (reg .rdx .W32) (.mem (Mochi.Machine.Mmap.memory .rax 0)))⟩ := by
  cases large <;> simpa only [fetchH,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeH fsBase) hc 0 (by decide) (by rfl)

theorem map_header_tiny_fetch_3 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem (pc+3) = some ⟨4,plain .W8
      (.mov (.mem (Mochi.Machine.Mmap.memory .r13 16)) (operand .rdx .W8))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeH fsBase) hc 3 (by decide) (by rfl)

theorem map_header_tiny_fetch_7 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem (pc+7) = some ⟨4,plain .W8 (.test (reg .r12 .W8) (.imm (.int64 2)))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeH fsBase) hc 7 (by decide) (by rfl)

theorem map_header_tiny_fetch_11 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem (pc+11) = some ⟨6,.branch (some .z) (mapHeaderTinyTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeH fsBase) hc 11 (by simp [mapHeaderTinyBytes])
    (d := ⟨6,.branch (some .z) ((pc+.ofNat 11)+6+.ofInt (if large then -322 else -314))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchH,mapHeaderTinyTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,show (.ofNat 11 : Int64)=11 by rfl,
    show (11+(6+Int64.ofInt (-314)) : Int64)= -Int64.ofNat 297 by decide,
    show (11+(6+Int64.ofInt (-322)) : Int64)= -Int64.ofNat 305 by decide] using h

theorem map_header_tiny_fetch_17 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem (pc+17) = some ⟨3,plain .W32 (.mov (reg .r12 .W32) (operand .r12 .W32))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeH fsBase) hc 17 (by decide) (by rfl)

theorem map_header_tiny_fetch_20 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem (pc+20) = some ⟨6,plain .W32
      (.movzx (w' := .W16) (reg .rax .W32) (.mem (indexed .rax .r12 (-2))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeH fsBase) hc 20 (by decide) (by rfl)

theorem map_header_tiny_fetch_26 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem (pc+26) = some ⟨6,plain .W16
      (.mov (.mem (indexed .r13 .r12 14)) (operand .rax .W16))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeH fsBase) hc 26 (by decide) (by rfl)

theorem map_header_tiny_fetch_32 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderTinyBytes large)) :
    fetchH fsBase mem (pc+32) = some ⟨5,.branch none (mapHeaderTinyTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeH fsBase) hc 32 (by simp [mapHeaderTinyBytes])
    (d := ⟨5,.branch none ((pc+.ofNat 32)+5+.ofInt (if large then -342 else -334))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchH,mapHeaderTinyTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,show (.ofNat 32 : Int64)=32 by rfl,
    show (32+(5+Int64.ofInt (-334)) : Int64)= -Int64.ofNat 297 by decide,
    show (32+(5+Int64.ofInt (-342)) : Int64)= -Int64.ofNat 305 by decide] using h


/-- The one-through-three-byte path copies its first byte and optional last
halfword, then reaches the common close block in at most eight instructions. -/
theorem map_header_tiny_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (first last : Int) (oldFirst oldLast : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 37 →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchH fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderTinyBytes large))
    (hCodeOwned : ∀ i, i < 37 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hLastOwned : d.regs.r12.toNat ≠ 1 → ∀ i, i < 2 →
      owned (d.regs.rax.toBitVec+d.regs.r12.toBitVec-2#64+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off < 37 → pc+.ofNat off ≠ stop)
    (hlo : 1 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 3)
    (hReadFirst : Mem.loadInt d.dmem d.regs.rax.toBitVec 1 = some first)
    (hReadLast : d.regs.r12.toNat ≠ 1 →
      Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.r12.toBitVec-2#64) 2 = some last)
    (hWriteFirst : Mem.loadInt d.dmem (d.regs.r13.toBitVec+16#64) 1 = some oldFirst)
    (hWriteLast : d.regs.r12.toNat ≠ 1 →
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64) 2 = some oldLast)
    (cont : ∀ e : MachineData,
      e.regs = { d.regs with
        rax := if d.regs.r12.toNat=1 then d.regs.rax else .ofBitVec ((BitVec.ofInt 16 last).zeroExtend 64)
        rdx := .ofBitVec ((BitVec.ofInt 8 first).zeroExtend 64) } →
      e.dmem = (let copiedFirst := Mem.storeInt d.dmem (d.regs.r13.toBitVec+16#64) 1
                    (BitVec.ofInt 8 first).toInt
                if d.regs.r12.toNat=1 then copiedFirst else Mem.storeInt copiedFirst
                  (d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64) 2 (BitVec.ofInt 16 last).toInt) →
      e.zmms = d.zmms →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,mapHeaderTinyTarget large pc⟩) :
    runsWith execute stop post (fuel+8) ⟨d,pc⟩ := by
  have hLow : BitVec.setWidth 64 (d.regs.r12.toBitVec.take 32) = d.regs.r12.toBitVec :=
    header_count_low32 d.regs.r12 (by omega)
  have hcases : d.regs.r12=1 ∨ d.regs.r12=2 ∨ d.regs.r12=3 := by
    have h : d.regs.r12.toNat=1 ∨ d.regs.r12.toNat=2 ∨ d.regs.r12.toNat=3 := by omega
    rcases h with h | h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
    · exact Or.inr (Or.inr (UInt64.toNat_inj.mp h))
  have hDecision : (d.regs.r12.toBitVec.take 8 &&& 2#8)=0#8 ↔ d.regs.r12.toNat=1 := by
    rcases hcases with h | h | h <;> rw [h] <;> decide
  have hFirstSeparate (p : BitVec 64) (hp : owned p) :
      ∀ i, i < 1 → p ≠ d.regs.r13.toBitVec+16#64+BitVec.ofNat 64 i :=
    fun i hi => hseparate p hp i (by omega)
  let mid := { d with
    regs := { d.regs with rdx := .ofBitVec ((BitVec.ofInt 8 first).zeroExtend 64) }
    dmem := Mem.storeInt d.dmem (d.regs.r13.toBitVec+16#64) 1 (BitVec.ofInt 8 first).toInt }
  have hFrame (p : BitVec 64) (hp : owned p) : mid.dmem.get? p = d.dmem.get? p :=
    Mem.get?_storeInt_of_ne d.dmem _ p 1 _ (hFirstSeparate p hp)
  have hcMid : BytesAt mid.dmem pc.toBitVec (mapHeaderTinyBytes large) :=
    bytesAt_frame hFrame (fun i hi => hCodeOwned i (by cases large <;> simpa [mapHeaderTinyBytes] using hi)) hc
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchH fsBase) ⟨d,pc⟩ := by simpa using hcode d 0 (by decide)
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_tiny_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [hReadFirst,Effects.All]
  refine runsWith_step (hcode _ 3 (by decide)) (hs 3 (by decide)) (map_header_tiny_fetch_3 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,hWriteFirst,Effects.All]
  have hFirstLow : ((BitVec.ofInt 8 first).setWidth 64).take 8 = BitVec.ofInt 8 first := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.take,hi]
    omega
  simp only [Reg64s.get_low_W8,Reg64s.get64,hFirstLow]
  change runsWith execute stop post (fuel+6) ⟨mid,pc+7⟩
  refine runsWith_step (hcode mid 7 (by decide)) (hs 7 (by decide)) (map_header_tiny_fetch_7 large fsBase pc hcMid) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 11 (by decide)) (hs 11 (by decide)) (map_header_tiny_fetch_11 large fsBase pc hcMid) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,show mid.regs.r12=d.regs.r12 by rfl]
  by_cases hn1 : d.regs.r12.toNat=1
  · have hzero := hDecision.mpr hn1
    simp only [hzero,↓reduceIte,Effects.All]
    apply runsWith_fuel_mono (n := fuel) (by omega)
    apply cont
    · simp only [hn1,↓reduceIte]
      rfl
    · simp only [hn1,↓reduceIte]
      rfl
    · rfl
    · exact hFrame
  · have hnzero := mt hDecision.mp hn1
    simp only [hnzero,↓reduceIte,Effects.All,Int64.add_assoc,show (11+6 : Int64)=17 by decide]
    have hLastSeparate (p : BitVec 64) (hp : owned p) :
        ∀ i, i < 2 → p ≠ d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64+BitVec.ofNat 64 i := by
      intro i hi
      have h := hseparate p hp (d.regs.r12.toNat-2+i) (by omega)
      have hWord : d.regs.r12.toBitVec=BitVec.ofNat 64 d.regs.r12.toNat :=
        (BitVec.ofNat_toNat 64 d.regs.r12.toBitVec).symm
      have hn : d.regs.r12.toNat+14=16+(d.regs.r12.toNat-2) := by omega
      have haddr : d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64 =
          (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 (d.regs.r12.toNat-2) := by
        rw [hWord]
        calc
          _ = d.regs.r13.toBitVec+BitVec.ofNat 64 (d.regs.r12.toNat+14) := by simp [BitVec.ofNat_add,BitVec.add_assoc]
          _ = _ := by rw [hn]; simp [BitVec.ofNat_add,BitVec.add_assoc]
      simpa only [haddr,BitVec.ofNat_add,BitVec.add_assoc] using h
    have hLastRead : Mem.loadInt mid.dmem (d.regs.rax.toBitVec+d.regs.r12.toBitVec-2#64) 2 = some last :=
      (loadInt_frame _ 2 hFrame (hLastOwned hn1)).trans (hReadLast hn1)
    obtain ⟨newLast,hLastWrite⟩ : ∃ newLast : Int,
        Mem.loadInt mid.dmem (d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64) 2 = some newLast :=
      store_int_readable_word d.dmem _ _ 1 2 _ oldLast (hWriteLast hn1)
    refine runsWith_step (hcode _ 17 (by decide)) (hs 17 (by decide)) (map_header_tiny_fetch_17 large fsBase pc hcMid) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    rw [show mid.regs.r12=d.regs.r12 by rfl,hLow]
    refine runsWith_step (hcode _ 20 (by decide)) (hs 20 (by decide)) (map_header_tiny_fetch_20 large fsBase pc hcMid) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    have hLastEncoded : Mem.loadInt mid.dmem
        (d.regs.rax.toBitVec+d.regs.r12.toBitVec+0xfffffffffffffffe#64) 2 = some last := by
      simpa only [BitVec.sub_eq_add_neg,show (-2#64)=0xfffffffffffffffe#64 by decide] using hLastRead
    rw [show mid.regs.rax=d.regs.rax by rfl,hLastEncoded]
    simp only [Effects.All]
    refine runsWith_step (hcode _ 26 (by decide)) (hs 26 (by decide)) (map_header_tiny_fetch_26 large fsBase pc hcMid) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    have hLastLow : ((BitVec.ofInt 16 last).setWidth 64).take 16 = BitVec.ofInt 16 last := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.take,hi]
      omega
    simp only [Reg64s.get_low_W16,Reg64s.get64,hLastLow,
      MachineData.store,Width.bytes,show mid.regs.r13=d.regs.r13 by rfl,hLastWrite,Effects.All]
    refine runsWith_step (hcode _ 32 (by decide)) (hs 32 (by decide)) (map_header_tiny_fetch_32 large fsBase pc ?_) ?_
    · apply bytesAt_frame (fun p hp => (Mem.get?_storeInt_of_ne mid.dmem _ p 2 _ (hLastSeparate p hp)))
        (fun i hi => hCodeOwned i (by cases large <;> simpa [mapHeaderTinyBytes] using hi)) hcMid
    · simp only [instruction,Effects.All]
      apply cont
      · simp only [hn1,↓reduceIte]
        rfl
      · simp only [hn1,↓reduceIte]
        rfl
      · rfl
      · intro p hp
        exact (Mem.get?_storeInt_of_ne mid.dmem _ p 2 _ (hLastSeparate p hp)).trans (hFrame p hp)

end Mochi.Machine.Mmap
