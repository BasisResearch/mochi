import MochiMmap.ConstructorVector
import MochiMmap.ExternalObject
import MochiMmap.Fragments
import MochiMmap.VectorFetchProof

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Encoding

def externalHeaderValueBytes : List UInt8 := [0x48,0xb8,1,0,0,0,24,0,0,254]
def externalHeaderStoreBytes : List UInt8 := [0x48,0x89,3]
def externalVexStoreBytes : List UInt8 := [0xc5,0xfa,0x7f,0x43,8]

def externalVexWrapBytes : List UInt8 :=
  externalHeaderValueBytes ++ vectorMovqBytes ++ externalHeaderStoreBytes ++
    constructorInsertBytes ++ externalVexStoreBytes

theorem external_value_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalVexWrapBytes) :
    fetchG fsBase mem pc=some ⟨10,plain .W64
      (.mov (reg .rax .W64) (.imm (.int64 (.ofBitVec externalObjectHeader.toBitVec))))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem external_store_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalVexWrapBytes) :
    fetchG fsBase mem (pc+15)=some ⟨3,plain .W64
      (.mov (.mem (Mochi.Machine.Mmap.memory .rbx 0)) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 15 (by decide) (by rfl)

theorem external_vex_store_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalVexStoreBytes) :
    vectorFetch mem pc=some ⟨5,.store128 (Mochi.Machine.Mmap.memory .rbx 8) .mm0⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  simp [externalVexStoreBytes] at h0 h1 h2 h3 h4
  simp [vectorFetch,vectorFetchAux,vectorExact,decodeVector,vectorRaw,
    vectorRegister,extendedReg,Encoding.memory,Encoding.unsigned,Encoding.signed,
    Mochi.Machine.Mmap.memory,h0,h1,h2,h3,h4]

theorem external_vex_store_effect (d : MachineData) (pc : Int64) (oldWord : Int)
    (hslot : Mem.loadInt d.dmem (d.regs.rbx.toBitVec+8#64) 16=some oldWord) :
    (vectorInstruction ⟨5,.store128 (Mochi.Machine.Mmap.memory .rbx 8) .mm0⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with
          dmem := Mem.storeInt d.dmem (d.regs.rbx.toBitVec+8#64) 16
            (d.zmms.get (.xmm .mm0)).toInt } ∧ t.pc=pc+5) := by
  simp [vectorInstruction,MachineData.setAvx,MachineData.storeAvx,base_address,
    Reg64s.get64,Effects.All,hslot,AvxWidth.bytes]

theorem constructor_scalar_48 (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (hb : s.data.dmem.get? s.pc.toBitVec=some 0x48) :
    stepConstructorVectorUsing lookup s=stepWith lookup s := by
  rw [stepConstructorVectorUsing_nonprefix lookup s 0x48 hb (by decide) (by decide)]
  exact stepLegacy_nonprefix lookup s 0x48 hb (by decide) (by decide) (by decide) (by decide)

theorem constructor_existing_vex (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (decoded : VectorDecoded)
    (hnew : constructorVectorFetch s.data.dmem s.pc=none)
    (hprefix : s.data.dmem.get? s.pc.toBitVec=some 0xc4 ∨
      s.data.dmem.get? s.pc.toBitVec=some 0xc5)
    (hfetch : vectorFetch s.data.dmem s.pc=some decoded) :
    stepConstructorVectorUsing lookup s=vectorInstruction decoded s := by
  have hlegacy : legacyVectorFetch s.data.dmem s.pc=none := by
    rcases hprefix with h4 | h5
    · exact legacy_fetch_nonprefix s.data.dmem s.pc 0xc4 h4 (by decide) (by decide)
    · exact legacy_fetch_nonprefix s.data.dmem s.pc 0xc5 h5 (by decide) (by decide)
  rw [stepConstructorVectorUsing_base lookup s hnew,stepLegacyVectorUsing_base lookup s hlegacy]
  simp only [stepVectorUsing,hprefix,↓reduceIte]
  exact stepVector_vex s decoded hprefix hfetch

def externalVexWrapData (d : MachineData) : MachineData :=
  let header := {d with regs := {d.regs with rax := externalObjectHeader}}
  let moved := header.setAvxReg (.xmm .mm1) (d.regs.rbp.toBitVec.setWidth 128)
  let inserted := moved.setAvxReg (.xmm .mm0) (d.regs.r13.toBitVec ++ d.regs.rbp.toBitVec)
  {inserted with dmem := externalObjectMemory d.dmem d.regs.rbx d.regs.rbp d.regs.r13}

/-- All five fetched instructions install the external object and retain
selected caller/native/file RAM outside its 24-byte allocation. -/
theorem external_vex_wrap_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d : MachineData)
    (pc stop : Int64) (oldHead oldPair : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,15,18,24] →
      BytesAt e.dmem pc.toBitVec externalVexWrapBytes →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec externalVexWrapBytes)
    (hCodeOwned : ∀ i, i < 29 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 24 → p ≠ d.regs.rbx.toBitVec+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off ∈ [0,10,15,18,24] → pc+.ofNat off ≠ stop)
    (hHead : Mem.loadInt d.dmem d.regs.rbx.toBitVec 8=some oldHead)
    (hPair : Mem.loadInt d.dmem (d.regs.rbx.toBitVec+8#64) 16=some oldPair)
    (cont : (∀ p, owned p → (externalVexWrapData d).dmem.get? p=d.dmem.get? p) →
      runsWith execute stop post fuel ⟨externalVexWrapData d,pc+29⟩) :
    runsWith execute stop post (fuel+5) ⟨d,pc⟩ := by
  let d1 := {d with regs := {d.regs with rax := externalObjectHeader}}
  let d2 := d1.setAvxReg (.xmm .mm1) (d.regs.rbp.toBitVec.setWidth 128)
  let d3 := {d2 with dmem := Mem.storeInt d.dmem d.regs.rbx.toBitVec 8 externalObjectHeader.toBitVec.toInt}
  let d4 := d3.setAvxReg (.xmm .mm0) (d.regs.r13.toBitVec ++ d.regs.rbp.toBitVec)
  have hFrameHead (p : BitVec 64) (hp : owned p) : d3.dmem.get? p=d.dmem.get? p :=
    Mem.get?_storeInt_of_ne d.dmem d.regs.rbx.toBitVec p 8 _
      (fun i hi => hSeparate p hp i (by omega))
  have hc3 : BytesAt d3.dmem pc.toBitVec externalVexWrapBytes :=
    bytesAt_frame hFrameHead (fun i hi => hCodeOwned i (by simpa [externalVexWrapBytes,
      externalHeaderValueBytes,vectorMovqBytes,externalHeaderStoreBytes,
      constructorInsertBytes,externalVexStoreBytes] using hi)) hc
  have hPair3 : Mem.loadInt d3.dmem (d.regs.rbx.toBitVec+8#64) 16=some oldPair := by
    have hkeep := load_store_offsets_disjoint d.dmem d.regs.rbx.toBitVec 0 8 8 16
      externalObjectHeader.toBitVec.toInt (by decide) (by decide) (by decide)
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hkeep
    exact hkeep.trans hPair
  have h0byte : d.dmem.get? pc.toBitVec=some 0x48 := by
    simpa [externalVexWrapBytes,externalHeaderValueBytes] using hc 0 (by decide)
  have h0 : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    rw [show execute ⟨d,pc⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d,pc⟩ by
      simpa using hcode d 0 (by decide) hc]
    exact constructor_scalar_48 (fetchG fsBase) ⟨d,pc⟩ h0byte
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (external_value_fetch fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  change runsWith execute stop post (fuel+4) ⟨d1,pc+10⟩
  have hMove : BytesAt d1.dmem (pc+10).toBitVec vectorMovqBytes := by
    rw [Int64.toBitVec_add]
    change BytesAt d.dmem (pc.toBitVec+10#64) vectorMovqBytes
    exact bytesAt_fragment pc.toBitVec externalVexWrapBytes vectorMovqBytes 10
      hc (by decide) (by decide)
  have hm0 : d1.dmem.get? (pc+10).toBitVec=some 0xc4 := by
    simpa [vectorMovqBytes] using hMove 0 (by decide)
  have hNewMove : constructorVectorFetch d1.dmem (pc+10)=none := by
    apply constructor_vector_fetch_noninsert d1.dmem (pc+10) 0xe1 0xf9 0x6e hm0
    · simpa [vectorMovqBytes] using hMove 1 (by decide)
    · simpa [vectorMovqBytes] using hMove 2 (by decide)
    · simpa [vectorMovqBytes] using hMove 3 (by decide)
    · decide
  refine runsWith_next execute d1 d2 (pc+10) (pc+15) stop (fuel+3) post (hs 10 (by decide)) ?_ ?_
  · rw [show execute ⟨d1,pc+10⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d1,pc+10⟩ by
        simpa only [show Int64.ofNat 10=(10 : Int64) by decide] using hcode d1 10 (by decide) hc,constructor_existing_vex (fetchG fsBase) ⟨d1,pc+10⟩ _
      hNewMove (Or.inl hm0) (vector_movq_fetch (pc+10) hMove)]
    simpa only [Int64.add_assoc,show (10+5 : Int64)=15 by decide] using vex_movq_effect d1 (pc+10)
  · have h15byte : d2.dmem.get? (pc+15).toBitVec=some 0x48 := by
      change d.dmem.get? (pc+15).toBitVec=some 0x48
      have h := hc 15 (by decide)
      simpa [externalVexWrapBytes,externalHeaderValueBytes,vectorMovqBytes,
        externalHeaderStoreBytes,constructorInsertBytes,externalVexStoreBytes,Int64.toBitVec_add] using h
    have h15 : execute ⟨d2,pc+15⟩=stepWith (fetchG fsBase) ⟨d2,pc+15⟩ := by
      rw [show execute ⟨d2,pc+15⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d2,pc+15⟩ by
        simpa only [show Int64.ofNat 15=(15 : Int64) by decide] using hcode d2 15 (by decide) hc]
      exact constructor_scalar_48 (fetchG fsBase) ⟨d2,pc+15⟩ h15byte
    refine runsWith_step h15 (hs 15 (by decide)) (external_store_fetch fsBase pc hc) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    simp only [MachineData.store,Width.bytes,show d2.regs.rbx=d.regs.rbx by rfl,
      show d2.dmem=d.dmem by rfl,hHead,Effects.All]
    change runsWith execute stop post (fuel+2) ⟨d3,pc+18⟩
    have hInsert : BytesAt d3.dmem (pc+18).toBitVec constructorInsertBytes := by
      rw [Int64.toBitVec_add]
      change BytesAt d3.dmem (pc.toBitVec+18#64) constructorInsertBytes
      exact bytesAt_fragment pc.toBitVec externalVexWrapBytes constructorInsertBytes 18
        hc3 (by decide) (by decide)
    refine runsWith_next execute d3 d4 (pc+18) (pc+24) stop (fuel+1) post (hs 18 (by decide)) ?_ ?_
    · rw [show execute ⟨d3,pc+18⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d3,pc+18⟩ by
        simpa only [show Int64.ofNat 18=(18 : Int64) by decide] using hcode d3 18 (by decide) hc3,stepConstructorVectorUsing_constructor (fetchG fsBase)
        ⟨d3,pc+18⟩ _ (constructor_insert_fetch (pc+18) hInsert)]
      have hLane : (d3.zmms.get (.xmm .mm1)).take 64=d.regs.rbp.toBitVec := vex_moved_low d1
      simpa only [hLane,show d3.regs.r13=d.regs.r13 by rfl,Int64.add_assoc,
        show (18+6 : Int64)=24 by decide] using constructor_insert_effect d3 (pc+18)
    · have hStore : BytesAt d4.dmem (pc+24).toBitVec externalVexStoreBytes := by
        rw [Int64.toBitVec_add]
        change BytesAt d3.dmem (pc.toBitVec+24#64) externalVexStoreBytes
        exact bytesAt_fragment pc.toBitVec externalVexWrapBytes externalVexStoreBytes 24
          hc3 (by decide) (by decide)
      have h24byte : d4.dmem.get? (pc+24).toBitVec=some 0xc5 := by
        simpa [externalVexStoreBytes] using hStore 0 (by decide)
      have hNewStore := constructor_vector_fetch_nonprefix d4.dmem (pc+24) 0xc5 h24byte (by decide) (by decide)
      refine runsWith_next execute d4 (externalVexWrapData d) (pc+24) (pc+29) stop fuel post
        (hs 24 (by decide)) ?_ ?_
      · rw [show execute ⟨d4,pc+24⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d4,pc+24⟩ by
        simpa only [show Int64.ofNat 24=(24 : Int64) by decide] using hcode d4 24 (by decide) hc3,constructor_existing_vex (fetchG fsBase) ⟨d4,pc+24⟩ _
          hNewStore (Or.inr h24byte) (external_vex_store_fetch (pc+24) hStore)]
        have hValue : d4.zmms.get (.xmm .mm0)=d.regs.r13.toBitVec ++ d.regs.rbp.toBitVec :=
          vex_xmm0_set d3 _
        have hFinal : {d4 with
            dmem := Mem.storeInt d4.dmem (d4.regs.rbx.toBitVec+8#64) 16
              (d4.zmms.get (.xmm .mm0)).toInt}=externalVexWrapData d := by
          rw [hValue]
          rfl
        simpa only [hFinal,Int64.add_assoc,show (24+5 : Int64)=29 by decide] using
          external_vex_store_effect d4 (pc+24) oldPair hPair3
      · apply cont
        exact external_object_memory_frame owned d.dmem d.regs.rbx d.regs.rbp d.regs.r13 hSeparate

end Mochi.Machine.Mmap
