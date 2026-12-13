import MochiMmap.ConstructorStore
import MochiMmap.ExternalLegacyWrap

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem constructor_store_fetch_nonsecond (mem : DataMem) (pc : Int64) (second : UInt8)
    (h0 : mem.get? pc.toBitVec=some 0x66)
    (h1 : mem.get? (pc.toBitVec+1#64)=some second) (hop : second ≠ 0x0f) :
    constructorStoreFetch mem pc=none := by
  unfold constructorStoreFetch
  rw [constructorStoreFetchAux]
  simp only [show constructorStoreExact []=none by rfl]
  simp only [List.length_nil,BitVec.add_zero,h0]
  change constructorStoreFetchAux _ 14 [0x66]=none
  rw [constructorStoreFetchAux]
  simp only [show constructorStoreExact [0x66]=none by rfl]
  simp only [List.length_cons,List.length_nil,h1]
  change constructorStoreFetchAux _ 13 [0x66,second]=none
  apply constructor_store_aux_reject
  intro tail
  simp [constructorStoreRaw,hop]

/-- Every instruction boundary in the proved VEX wrapper retains its
earlier semantics in the engine that also handles the class stack save. -/
theorem external_vex_store_reject (mem : DataMem) (pc : Int64) (off : Nat)
    (ho : off ∈ [0,10,15,18,24])
    (hc : BytesAt mem pc.toBitVec externalVexWrapBytes) :
    constructorStoreFetch mem (pc+.ofNat off)=none := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 0) 0x48 ?_ (by decide)
    have h := hc 0 (by decide)
    simpa [externalVexWrapBytes,externalHeaderValueBytes,vectorMovqBytes,externalHeaderStoreBytes,
      constructorInsertBytes,externalVexStoreBytes,Int64.toBitVec_add] using h
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 10) 0xc4 ?_ (by decide)
    have h := hc 10 (by decide)
    simpa [externalVexWrapBytes,externalHeaderValueBytes,vectorMovqBytes,externalHeaderStoreBytes,
      constructorInsertBytes,externalVexStoreBytes,Int64.toBitVec_add] using h
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 15) 0x48 ?_ (by decide)
    have h := hc 15 (by decide)
    simpa [externalVexWrapBytes,externalHeaderValueBytes,vectorMovqBytes,externalHeaderStoreBytes,
      constructorInsertBytes,externalVexStoreBytes,Int64.toBitVec_add] using h
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 18) 0xc4 ?_ (by decide)
    have h := hc 18 (by decide)
    simpa [externalVexWrapBytes,externalHeaderValueBytes,vectorMovqBytes,externalHeaderStoreBytes,
      constructorInsertBytes,externalVexStoreBytes,Int64.toBitVec_add] using h
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 24) 0xc5 ?_ (by decide)
    have h := hc 24 (by decide)
    simpa [externalVexWrapBytes,externalHeaderValueBytes,vectorMovqBytes,externalHeaderStoreBytes,
      constructorInsertBytes,externalVexStoreBytes,Int64.toBitVec_add] using h

/-- Every instruction boundary in the proved legacy wrapper also retains
its earlier semantics after adding the class stack-save instruction. -/
theorem external_legacy_store_reject (mem : DataMem) (pc : Int64) (off : Nat)
    (ho : off ∈ [0,6,11,21,24,28])
    (hc : BytesAt mem pc.toBitVec externalLegacyWrapBytes) :
    constructorStoreFetch mem (pc+.ofNat off)=none := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 0) 0xf3 ?_ (by decide)
    have h := hc 0 (by decide)
    simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
  · apply constructor_store_fetch_nonsecond mem (pc+.ofNat 6) 0x49 ?_ ?_ (by decide)
    · have h := hc 6 (by decide)
      simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
    · have h := hc 7 (by decide)
      simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 11) 0x48 ?_ (by decide)
    have h := hc 11 (by decide)
    simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 21) 0x48 ?_ (by decide)
    have h := hc 21 (by decide)
    simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
  · apply constructor_store_fetch_nonopcode mem (pc+.ofNat 24) 0x6c ?_ ?_ ?_ (by decide)
    · have h := hc 24 (by decide)
      simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
    · have h := hc 25 (by decide)
      simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
    · have h := hc 26 (by decide)
      simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h
  · apply constructor_store_fetch_nonprefix mem (pc+.ofNat 28) 0x0f ?_ (by decide)
    have h := hc 28 (by decide)
    simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
      externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,
      Int64.toBitVec_add,BitVec.add_assoc] using h

/-- The complete earlier wrapping proof runs in the engine that also
models the constructor class stack save. -/
theorem external_vex_wrap_store_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d : MachineData)
    (pc stop : Int64) (oldHead oldPair : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,15,18,24] →
      BytesAt e.dmem pc.toBitVec externalVexWrapBytes →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec externalVexWrapBytes)
    (hCodeOwned : ∀ i, i < 29 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 24 → p ≠ d.regs.rbx.toBitVec+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off ∈ [0,10,15,18,24] → pc+.ofNat off ≠ stop)
    (hHead : Mem.loadInt d.dmem d.regs.rbx.toBitVec 8=some oldHead)
    (hPair : Mem.loadInt d.dmem (d.regs.rbx.toBitVec+8#64) 16=some oldPair)
    (cont : (∀ p, owned p → (externalVexWrapData d).dmem.get? p=d.dmem.get? p) →
      runsWith execute stop post fuel ⟨externalVexWrapData d,pc+29⟩) :
    runsWith execute stop post (fuel+5) ⟨d,pc⟩ := by
  have hbase : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,15,18,24] →
      BytesAt e.dmem pc.toBitVec externalVexWrapBytes →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩ := by
    intro e off ho hbytes
    have hstep := hcode e off ho hbytes
    have hreject := external_vex_store_reject e.dmem pc off ho hbytes
    have heq : stepConstructorStoreUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩ := by
      simp only [stepConstructorStoreUsing,hreject]
    exact Eq.trans hstep heq
  exact external_vex_wrap_loaded execute owned fsBase d pc stop oldHead oldPair fuel post hbase hc hCodeOwned hSeparate hs hHead hPair cont

/-- The complete earlier wrapping proof runs in the engine that also
models the constructor class stack save. -/
theorem external_legacy_wrap_store_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d : MachineData)
    (classPointer : UInt64) (pc stop : Int64) (oldHead oldPair : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,6,11,21,24,28] →
      BytesAt e.dmem pc.toBitVec externalLegacyWrapBytes →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec externalLegacyWrapBytes)
    (hCodeOwned : ∀ i, i < 32 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 24 → p ≠ d.regs.rbx.toBitVec+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off ∈ [0,6,11,21,24,28] → pc+.ofNat off ≠ stop)
    (hStack : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some (classPointer.toNat : Int))
    (hHead : Mem.loadInt d.dmem d.regs.rbx.toBitVec 8=some oldHead)
    (hPair : Mem.loadInt d.dmem (d.regs.rbx.toBitVec+8#64) 16=some oldPair)
    (cont : (∀ p, owned p → (externalLegacyWrapData classPointer d).dmem.get? p=d.dmem.get? p) →
      runsWith execute stop post fuel ⟨externalLegacyWrapData classPointer d,pc+32⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  have hbase : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,6,11,21,24,28] →
      BytesAt e.dmem pc.toBitVec externalLegacyWrapBytes →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩ := by
    intro e off ho hbytes
    have hstep := hcode e off ho hbytes
    have hreject := external_legacy_store_reject e.dmem pc off ho hbytes
    have heq : stepConstructorStoreUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩ := by
      simp only [stepConstructorStoreUsing,hreject]
    exact Eq.trans hstep heq
  exact external_legacy_wrap_loaded execute owned fsBase d classPointer pc stop oldHead oldPair fuel post hbase hc hCodeOwned hSeparate hs hStack hHead hPair cont

end Mochi.Machine.Mmap
