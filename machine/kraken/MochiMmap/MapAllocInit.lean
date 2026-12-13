import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.Stack
import MochiMmap.StoreWord

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def mapAllocInitBytes (large : Bool) : List UInt8 :=
  [0x4c,0x8b,0x64,0x24,if large then 0x40 else 0x30,
   0x48,0xc7,0,0,0,0,0,0x4c,0x89,0x60,8,0x4d,0x85,0xe4,0x74,if large then 0x59 else 0x5b]

def mapAllocInitTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 110 else 112)

def mapAllocatedData (d : MachineData) (size : UInt64) (af : Bool) : MachineData :=
  { d with
    regs := { d.regs with r12 := size }
    dmem := Mem.storeInt (Mem.storeInt d.dmem d.regs.rax.toBitVec 8 0)
      (d.regs.rax.toBitVec+8#64) 8 size.toBitVec.toInt
    status := StatusFlags.from_result size.toBitVec ⟨false,af,false⟩ }

theorem map_alloc_init_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapAllocInitBytes large)) :
    fetchG fsBase mem pc = some ⟨5,plain .W64
      (.mov (reg .r12 .W64) (.regOrMem (.mem (Mochi.Machine.Mmap.memory .rsp (if large then 64 else 48)))))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_alloc_init_fetch_5 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapAllocInitBytes large)) :
    fetchG fsBase mem (pc+5) = some ⟨7,plain .W64
      (.mov (.mem (Mochi.Machine.Mmap.memory .rax 0)) (.imm (.int64 0)))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 5 (by decide) (by rfl)

theorem map_alloc_init_fetch_12 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapAllocInitBytes large)) :
    fetchG fsBase mem (pc+12) = some ⟨4,plain .W64
      (.mov (.mem (Mochi.Machine.Mmap.memory .rax 8)) (operand .r12 .W64))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 12 (by decide) (by rfl)

theorem map_alloc_init_fetch_16 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapAllocInitBytes large)) :
    fetchG fsBase mem (pc+16) = some ⟨3,plain .W64 (.test (reg .r12 .W64) (operand .r12 .W64))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 16 (by decide) (by rfl)

theorem map_alloc_init_fetch_19 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapAllocInitBytes large)) :
    fetchG fsBase mem (pc+19) = some ⟨2,.branch (some .z) (mapAllocInitTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 19 (by simp [mapAllocInitBytes])
    (d := ⟨2,.branch (some .z) ((pc+.ofNat 19)+2+.ofNat (if large then 89 else 91))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,mapAllocInitTarget,Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show (.ofNat 19 : Int64)=19 by rfl,
    show (19+(2+Int64.ofNat 89) : Int64)=Int64.ofNat 110 by decide,
    show (19+(2+Int64.ofNat 91) : Int64)=Int64.ofNat 112 by decide] using h

/-- The two consecutive heap words occupy disjoint byte sets. -/
theorem map_heap_words_disjoint (base : BitVec 64) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    base+8#64+BitVec.ofNat 64 i ≠ base+BitVec.ofNat 64 j := by
  intro h
  have eq : 8#64+BitVec.ofNat 64 i = BitVec.ofNat 64 j :=
    (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_assoc] using h)
  have hn := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at hn
  omega

/-- Both initialized fields load back as the exact unsigned C words. -/
theorem map_allocated_words (d : MachineData) (size : UInt64) (af : Bool) :
    Mem.loadInt (mapAllocatedData d size af).dmem d.regs.rax.toBitVec 8 = some 0 ∧
    Mem.loadInt (mapAllocatedData d size af).dmem (d.regs.rax.toBitVec+8#64) 8 = some (size.toNat : Int) := by
  let first := Mem.storeInt d.dmem d.regs.rax.toBitVec 8 0
  have hframe : Mem.loadInt (mapAllocatedData d size af).dmem d.regs.rax.toBitVec 8 =
      Mem.loadInt first d.regs.rax.toBitVec 8 :=
    Mem.loadInt_congr (fun i hi => Mem.get?_storeInt_of_ne first (d.regs.rax.toBitVec+8#64)
      (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 8 size.toBitVec.toInt
      (fun j hj => Ne.symm (map_heap_words_disjoint d.regs.rax.toBitVec j i hj hi)))
  constructor
  · rw [hframe]
    exact load_stored_u64 d.dmem d.regs.rax.toBitVec 0#64
  · exact load_stored_u64 first (d.regs.rax.toBitVec+8#64) size.toBitVec

/-- The real struct initialization reads st_size, writes p = NULL and n,
then selects the empty-file or mmap continuation while retaining caller RAM. -/
theorem map_alloc_init_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (size : UInt64) (old0 old8 : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,12,16,19] →
      BytesAt e.dmem pc.toBitVec (mapAllocInitBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapAllocInitBytes large))
    (hCodeOwned : ∀ i, i < 21 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off ∈ [0,5,12,16,19] → pc+.ofNat off ≠ stop)
    (hsize : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (if large then 64 else 48)) 8 = some (size.toNat : Int))
    (h0 : Mem.loadInt d.dmem d.regs.rax.toBitVec 8 = some old0)
    (h8 : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 8 = some old8)
    (cont : ∀ af : Bool,
      (∀ p, owned p → (mapAllocatedData d size af).dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨mapAllocatedData d size af,
        if size.toBitVec == 0#64 then mapAllocInitTarget large pc else pc+21⟩) :
    runsWith execute stop post (fuel+5) ⟨d,pc⟩ := by
  let d1 := { d with regs := { d.regs with r12 := size } }
  let d2 := { d1 with dmem := Mem.storeInt d.dmem d.regs.rax.toBitVec 8 0 }
  let d3 := { d2 with dmem := Mem.storeInt d2.dmem (d.regs.rax.toBitVec+8#64) 8 size.toBitVec.toInt }
  have h0d1 : Mem.loadInt d1.dmem d1.regs.rax.toBitVec 8 = some old0 := h0
  have hf2 (p : BitVec 64) (hp : owned p) : d2.dmem.get? p = d.dmem.get? p :=
    Mem.get?_storeInt_of_ne d.dmem d.regs.rax.toBitVec p 8 0
      (fun i hi => hseparate p hp i (by omega))
  have hf3 (p : BitVec 64) (hp : owned p) : d3.dmem.get? p = d.dmem.get? p := by
    have h := Mem.get?_storeInt_of_ne d2.dmem (d.regs.rax.toBitVec+8#64) p 8 size.toBitVec.toInt
      (fun i hi => by
        have hh := hseparate p hp (8+i) (by omega)
        simpa [BitVec.ofNat_add,BitVec.add_assoc] using hh)
    exact h.trans (hf2 p hp)
  have hc2 : BytesAt d2.dmem pc.toBitVec (mapAllocInitBytes large) :=
    bytesAt_frame hf2 (fun i hi => hCodeOwned i (by simpa [mapAllocInitBytes] using hi)) hc
  have hc3 : BytesAt d3.dmem pc.toBitVec (mapAllocInitBytes large) :=
    bytesAt_frame hf3 (fun i hi => hCodeOwned i (by simpa [mapAllocInitBytes] using hi)) hc
  have h8new : Mem.loadInt d2.dmem (d.regs.rax.toBitVec+8#64) 8 = some old8 := by
    apply Eq.trans (Mem.loadInt_congr (fun i hi =>
      Mem.get?_storeInt_of_ne d.dmem d.regs.rax.toBitVec _ 8 0
        (fun j hj => map_heap_words_disjoint d.regs.rax.toBitVec i j hi hj))) h8
  have h8d2 : Mem.loadInt d2.dmem (d2.regs.rax.toBitVec+8#64) 8 = some old8 := h8new
  have hcode0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  have hsizeEncoded : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+(if large then (64 : Int64) else 48).toBitVec) 8 = some (size.toNat : Int) := by
    cases large <;> exact hsize
  refine runsWith_step hcode0 hs0 (map_alloc_init_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  rw [hsizeEncoded]
  simp only [Effects.All,BitVec.ofInt_natCast,←UInt64.toNat_toBitVec,BitVec.ofNat_toNat]
  change runsWith execute stop post (fuel+4) ⟨d1,pc+5⟩
  refine runsWith_step (hcode d1 5 (by decide) hc) (hs 5 (by decide))
    (map_alloc_init_fetch_5 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,h0d1,Effects.All]
  change runsWith execute stop post (fuel+3) ⟨d2,pc+12⟩
  refine runsWith_step (hcode d2 12 (by decide) hc2) (hs 12 (by decide))
    (map_alloc_init_fetch_12 large fsBase pc hc2) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,h8d2,Effects.All]
  change runsWith execute stop post (fuel+2) ⟨d3,pc+16⟩
  refine runsWith_step (hcode d3 16 (by decide) hc3) (hs 16 (by decide))
    (map_alloc_init_fetch_16 large fsBase pc hc3) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 19 (by decide) hc3) (hs 19 (by decide))
    (map_alloc_init_fetch_19 large fsBase pc hc3) ?_
  cases hz : (size.toBitVec == 0#64) <;>
    simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,hz,
      d1,d2,d3,mapAllocatedData,Int64.add_assoc] using cont af hf3

end Mochi.Machine.Mmap
