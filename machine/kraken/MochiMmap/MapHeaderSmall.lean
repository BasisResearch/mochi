import MochiMmap.MapHeaderBranch
import MochiMmap.MapHeaderCount
import MochiMmap.Fragments
import MochiMmap.MapHeaderWords
import MochiMmap.MemoryReadable

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def mapHeaderSmallBytes (large : Bool) : List UInt8 :=
  [0x8b,0x10,0x45,0x89,0xe4,0x41,0x89,0x55,0x10,
   0x42,0x8b,0x44,0x20,0xfc,0x43,0x89,0x44,0x25,0x0c,
   0xe9,if large then 0x70 else 0x78,0xfe,0xff,0xff]

def mapHeaderSmallTarget (large : Bool) (pc : Int64) : Int64 :=
  pc-.ofNat (if large then 376 else 368)

theorem map_header_small_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderSmallBytes large)) :
    fetchG fsBase mem pc = some ⟨2,plain .W32
      (.mov (reg .rdx .W32) (.regOrMem (.mem (Mochi.Machine.Mmap.memory .rax 0))))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_small_fetch_2 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderSmallBytes large)) :
    fetchG fsBase mem (pc+2) = some ⟨3,plain .W32 (.mov (reg .r12 .W32) (operand .r12 .W32))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 2 (by decide) (by rfl)

theorem map_header_small_fetch_5 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderSmallBytes large)) :
    fetchG fsBase mem (pc+5) = some ⟨4,plain .W32
      (.mov (.mem (Mochi.Machine.Mmap.memory .r13 16)) (operand .rdx .W32))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 5 (by decide) (by rfl)

theorem map_header_small_fetch_9 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderSmallBytes large)) :
    fetchG fsBase mem (pc+9) = some ⟨5,plain .W32
      (.mov (reg .rax .W32) (.regOrMem (.mem (indexed .rax .r12 (-4)))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 9 (by decide) (by rfl)

theorem map_header_small_fetch_14 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderSmallBytes large)) :
    fetchG fsBase mem (pc+14) = some ⟨5,plain .W32
      (.mov (.mem (indexed .r13 .r12 12)) (operand .rax .W32))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 14 (by decide) (by rfl)

theorem map_header_small_fetch_19 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderSmallBytes large)) :
    fetchG fsBase mem (pc+19) = some ⟨5,.branch none (mapHeaderSmallTarget large pc)⟩ := by
  have hbytes : BytesAt mem (pc+.ofNat 19).toBitVec
      [0xe9,if large then 0x70 else 0x78,0xfe,0xff,0xff] := by
    exact bytesAt_fragment_at pc 0 19 (mapHeaderSmallBytes large) _ (by simpa using hc)
      (by cases large <;> rfl) (by cases large <;> decide)
  have h := rel32_jump_fetchG fsBase (pc+19) (if large then 0x70 else 0x78) 0xfe 0xff 0xff hbytes
  cases large <;> simpa only [mapHeaderSmallTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,
    show (19+(5+rel32Offset 120 254 255 255) : Int64)= -Int64.ofNat 368 by decide,
    show (19+(5+rel32Offset 112 254 255 255) : Int64)= -Int64.ofNat 376 by decide] using h

/-- The four-through-seven-byte path copies the first and last four-byte
words and reaches the close block in six fetched instructions. -/
theorem map_header_small_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (first last : Int) (oldFirst oldLast : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 24 →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderSmallBytes large))
    (hCodeOwned : ∀ i, i < 24 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hLastOwned : ∀ i, i < 4 → owned (d.regs.rax.toBitVec+d.regs.r12.toBitVec-4#64+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off < 24 → pc+.ofNat off ≠ stop)
    (hlo : 4 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 7)
    (hReadFirst : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some first)
    (hReadLast : Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.r12.toBitVec-4#64) 4 = some last)
    (hWriteFirst : Mem.loadInt d.dmem (d.regs.r13.toBitVec+16#64) 4 = some oldFirst)
    (hWriteLast : Mem.loadInt d.dmem (d.regs.r13.toBitVec+d.regs.r12.toBitVec+12#64) 4 = some oldLast)
    (cont : ∀ e : MachineData,
      e.regs = { d.regs with
        rax := .ofBitVec ((BitVec.ofInt 32 last).zeroExtend 64)
        rdx := .ofBitVec ((BitVec.ofInt 32 first).zeroExtend 64) } →
      e.dmem = Mem.storeInt (Mem.storeInt d.dmem (d.regs.r13.toBitVec+16#64) 4
        (BitVec.ofInt 32 first).toInt) (d.regs.r13.toBitVec+d.regs.r12.toBitVec+12#64) 4
        (BitVec.ofInt 32 last).toInt →
      e.zmms = d.zmms → e.status = d.status →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,mapHeaderSmallTarget large pc⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  have hLow : BitVec.setWidth 64 (d.regs.r12.toBitVec.take 32) = d.regs.r12.toBitVec :=
    header_count_low32 d.regs.r12 (by omega)
  have hFirstSeparate (p : BitVec 64) (hp : owned p) :
      ∀ i, i < 4 → p ≠ d.regs.r13.toBitVec+16#64+BitVec.ofNat 64 i :=
    fun i hi => hseparate p hp i (by omega)
  have hLastSeparate (p : BitVec 64) (hp : owned p) :
      ∀ i, i < 4 → p ≠ d.regs.r13.toBitVec+d.regs.r12.toBitVec+12#64+BitVec.ofNat 64 i := by
    intro i hi
    have h := hseparate p hp (d.regs.r12.toNat-4+i) (by omega)
    have hWord : d.regs.r12.toBitVec=BitVec.ofNat 64 d.regs.r12.toNat := by
      exact (BitVec.ofNat_toNat 64 d.regs.r12.toBitVec).symm
    have hn : d.regs.r12.toNat+12=16+(d.regs.r12.toNat-4) := by omega
    have haddr : d.regs.r13.toBitVec+d.regs.r12.toBitVec+12#64 =
        (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 (d.regs.r12.toNat-4) := by
      rw [hWord]
      calc
        _ = d.regs.r13.toBitVec+BitVec.ofNat 64 (d.regs.r12.toNat+12) := by simp [BitVec.ofNat_add,BitVec.add_assoc]
        _ = _ := by rw [hn]; simp [BitVec.ofNat_add,BitVec.add_assoc]
    simpa only [haddr,BitVec.ofNat_add,BitVec.add_assoc] using h
  let mid := { d with
    regs := { d.regs with rdx := .ofBitVec ((BitVec.ofInt 32 first).zeroExtend 64) }
    dmem := Mem.storeInt d.dmem (d.regs.r13.toBitVec+16#64) 4 (BitVec.ofInt 32 first).toInt }
  have hFrame (p : BitVec 64) (hp : owned p) : mid.dmem.get? p = d.dmem.get? p :=
    Mem.get?_storeInt_of_ne d.dmem _ p 4 _ (hFirstSeparate p hp)
  have hcMid : BytesAt mid.dmem pc.toBitVec (mapHeaderSmallBytes large) :=
    bytesAt_frame hFrame (fun i hi => hCodeOwned i (by cases large <;> simpa [mapHeaderSmallBytes] using hi)) hc
  have hLastRead : Mem.loadInt mid.dmem (d.regs.rax.toBitVec+d.regs.r12.toBitVec-4#64) 4 = some last :=
    (loadInt_frame _ 4 hFrame hLastOwned).trans hReadLast
  obtain ⟨newLast,hLastWrite⟩ : ∃ newLast : Int,
      Mem.loadInt mid.dmem (d.regs.r13.toBitVec+d.regs.r12.toBitVec+12#64) 4 = some newLast :=
    store_int_readable_word d.dmem _ _ 4 4 _ oldLast hWriteLast
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by simpa using hcode d 0 (by decide)
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_small_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [hReadFirst,Effects.All]
  refine runsWith_step (hcode _ 2 (by decide)) (hs 2 (by decide)) (map_header_small_fetch_2 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  rw [hLow]
  refine runsWith_step (hcode _ 5 (by decide)) (hs 5 (by decide)) (map_header_small_fetch_5 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,hWriteFirst,Effects.All]
  change runsWith execute stop post (fuel+3) ⟨mid,pc+9⟩
  refine runsWith_step (hcode mid 9 (by decide)) (hs 9 (by decide)) (map_header_small_fetch_9 large fsBase pc hcMid) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  have hLastEncoded : Mem.loadInt mid.dmem
      (d.regs.rax.toBitVec+d.regs.r12.toBitVec+0xfffffffffffffffc#64) 4 = some last := by
    simpa only [BitVec.sub_eq_add_neg,show (-4#64)=0xfffffffffffffffc#64 by decide] using hLastRead
  rw [show mid.regs.rax=d.regs.rax by rfl,show mid.regs.r12=d.regs.r12 by rfl,hLastEncoded]
  simp only [Effects.All]
  refine runsWith_step (hcode _ 14 (by decide)) (hs 14 (by decide)) (map_header_small_fetch_14 large fsBase pc hcMid) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,show mid.regs.r13=d.regs.r13 by rfl,hLastWrite,Effects.All]
  refine runsWith_step (hcode _ 19 (by decide)) (hs 19 (by decide)) (map_header_small_fetch_19 large fsBase pc ?_) ?_
  · apply bytesAt_frame (fun p hp => (Mem.get?_storeInt_of_ne mid.dmem _ p 4 _ (hLastSeparate p hp)))
      (fun i hi => hCodeOwned i (by cases large <;> simpa [mapHeaderSmallBytes] using hi)) hcMid
  · simp only [instruction,Effects.All]
    apply cont
    · rfl
    · rfl
    · rfl
    · rfl
    · intro p hp
      exact (Mem.get?_storeInt_of_ne mid.dmem _ p 4 _ (hLastSeparate p hp)).trans (hFrame p hp)

end Mochi.Machine.Mmap
