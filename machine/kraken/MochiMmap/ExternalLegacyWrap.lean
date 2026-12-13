import MochiMmap.ExternalVexWrap

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Encoding

def externalMapMoveBytes : List UInt8 := [0x66,0x49,0x0f,0x6e,0xcd]
def externalUnpackBytes : List UInt8 := [0x66,0x0f,0x6c,0xc1]
def externalLegacyStoreBytes : List UInt8 := [0x0f,0x11,0x43,8]

def externalLegacyWrapBytes : List UInt8 :=
  constructorLoadBytes ++ externalMapMoveBytes ++ externalHeaderValueBytes ++
    externalHeaderStoreBytes ++ externalUnpackBytes ++ externalLegacyStoreBytes

theorem external_legacy_value_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalLegacyWrapBytes) :
    fetchG fsBase mem (pc+11)=some ⟨10,plain .W64
      (.mov (reg .rax .W64) (.imm (.int64 (.ofBitVec externalObjectHeader.toBitVec))))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 11 (by decide) (by rfl)

theorem external_legacy_store_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalLegacyWrapBytes) :
    fetchG fsBase mem (pc+21)=some ⟨3,plain .W64
      (.mov (.mem (Mochi.Machine.Mmap.memory .rbx 0)) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 21 (by decide) (by rfl)

theorem external_map_move_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalMapMoveBytes) :
    legacyVectorFetch mem pc=some ⟨5,.movq .mm1 .r13⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  simp [externalMapMoveBytes] at h0 h1 h2 h3 h4
  simp [legacyVectorFetch,legacyVectorFetchAux,legacyVectorExact,decodeLegacyVector,legacyVectorRaw,
    vectorRegister,extendedReg,h0,h1,h2,h3,h4]

theorem external_unpack_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalUnpackBytes) :
    legacyVectorFetch mem pc=some ⟨4,.unpackLowQ .mm0 .mm0 .mm1⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  simp [externalUnpackBytes] at h0 h1 h2 h3
  simp [legacyVectorFetch,legacyVectorFetchAux,legacyVectorExact,decodeLegacyVector,legacyVectorRaw,
    vectorRegister,extendedReg,h0,h1,h2,h3]

theorem external_legacy_vector_store_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec externalLegacyStoreBytes) :
    legacyVectorFetch mem pc=some ⟨4,.store128 (Mochi.Machine.Mmap.memory .rbx 8) .mm0⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  simp [externalLegacyStoreBytes] at h0 h1 h2 h3
  simp [legacyVectorFetch,legacyVectorFetchAux,legacyVectorExact,decodeLegacyVector,legacyVectorRaw,
    vectorRegister,extendedReg,Encoding.memory,Encoding.unsigned,Encoding.signed,
    Mochi.Machine.Mmap.memory,h0,h1,h2,h3]

theorem external_map_move_effect (d : MachineData) (pc : Int64) :
    (legacyVectorInstruction ⟨5,.movq .mm1 .r13⟩ ⟨d,pc⟩).All
      (fun t => t.data=d.setAvxLegacyReg (.xmm .mm1) (d.regs.r13.toBitVec.setWidth 128) ∧ t.pc=pc+5) := by
  simp [legacyVectorInstruction,Reg64s.get64,Effects.All]

theorem external_unpack_effect (d : MachineData) (pc : Int64) :
    (legacyVectorInstruction ⟨4,.unpackLowQ .mm0 .mm0 .mm1⟩ ⟨d,pc⟩).All
      (fun t => t.data=d.setAvxLegacyReg (.xmm .mm0)
        ((d.zmms.get (.xmm .mm1)).take 64 ++ (d.zmms.get (.xmm .mm0)).take 64) ∧ t.pc=pc+4) := by
  simp [legacyVectorInstruction,Effects.All]

theorem external_legacy_store_effect (d : MachineData) (pc : Int64) (oldWord : Int)
    (hslot : Mem.loadInt d.dmem (d.regs.rbx.toBitVec+8#64) 16=some oldWord) :
    (legacyVectorInstruction ⟨4,.store128 (Mochi.Machine.Mmap.memory .rbx 8) .mm0⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with
          dmem := Mem.storeInt d.dmem (d.regs.rbx.toBitVec+8#64) 16
            (d.zmms.get (.xmm .mm0)).toInt } ∧ t.pc=pc+4) := by
  simp [legacyVectorInstruction,MachineData.setAvxLegacy,MachineData.storeAvx,base_address,
    Reg64s.get64,Effects.All,hslot,AvxWidth.bytes]

theorem constructor_existing_legacy (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (decoded : VectorDecoded)
    (hnew : constructorVectorFetch s.data.dmem s.pc=none)
    (hfetch : legacyVectorFetch s.data.dmem s.pc=some decoded) :
    stepConstructorVectorUsing lookup s=legacyVectorInstruction decoded s := by
  rw [stepConstructorVectorUsing_base lookup s hnew,stepLegacyVectorUsing_legacy lookup s decoded hfetch]

theorem legacy_xmm1_set (d : MachineData) (value : BitVec 128) :
    (d.setAvxLegacyReg (.xmm .mm1) value).zmms.get (.xmm .mm1)=value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 128 at hi
  simp [MachineData.setAvxLegacyReg,RegZmms.setLegacy,RegZmms.set512,RegZmms.get,RegZmms.get512,
    AvxReg.base,BitVec.take,BitVec.replaceLow,BitVec.drop,hi]
  rw [BitVec.getLsbD_append]
  simp [hi]

theorem widen_take_word (value : BitVec 64) : (value.setWidth 128).take 64=value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take,hi,show i < 128 by omega]

def externalLegacyWrapData (classPointer : UInt64) (d : MachineData) : MachineData :=
  let loaded := d.setAvxLegacyReg (.xmm .mm0) (classPointer.toBitVec.setWidth 128)
  let moved := loaded.setAvxLegacyReg (.xmm .mm1) (d.regs.r13.toBitVec.setWidth 128)
  let header := {moved with regs := {moved.regs with rax := externalObjectHeader}}
  let unpacked := header.setAvxLegacyReg (.xmm .mm0) (d.regs.r13.toBitVec ++ classPointer.toBitVec)
  {unpacked with dmem := externalObjectMemory d.dmem d.regs.rbx classPointer d.regs.r13}

/-- All six fetched legacy instructions load the saved class word, install
the external object and retain selected outside RAM. -/
theorem external_legacy_wrap_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d : MachineData)
    (classPointer : UInt64) (pc stop : Int64) (oldHead oldPair : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,6,11,21,24,28] →
      BytesAt e.dmem pc.toBitVec externalLegacyWrapBytes →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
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
  let d1 := d.setAvxLegacyReg (.xmm .mm0) (classPointer.toBitVec.setWidth 128)
  let d2 := d1.setAvxLegacyReg (.xmm .mm1) (d.regs.r13.toBitVec.setWidth 128)
  let d3 := {d2 with regs := {d2.regs with rax := externalObjectHeader}}
  let d4 := {d3 with dmem := Mem.storeInt d.dmem d.regs.rbx.toBitVec 8 externalObjectHeader.toBitVec.toInt}
  let d5 := d4.setAvxLegacyReg (.xmm .mm0) (d.regs.r13.toBitVec ++ classPointer.toBitVec)
  have hFrameHead (p : BitVec 64) (hp : owned p) : d4.dmem.get? p=d.dmem.get? p :=
    Mem.get?_storeInt_of_ne d.dmem d.regs.rbx.toBitVec p 8 _
      (fun i hi => hSeparate p hp i (by omega))
  have hc4 : BytesAt d4.dmem pc.toBitVec externalLegacyWrapBytes :=
    bytesAt_frame hFrameHead (fun i hi => hCodeOwned i (by simpa [externalLegacyWrapBytes,
      constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,externalHeaderStoreBytes,
      externalUnpackBytes,externalLegacyStoreBytes] using hi)) hc
  have hPair4 : Mem.loadInt d4.dmem (d.regs.rbx.toBitVec+8#64) 16=some oldPair := by
    have hkeep := load_store_offsets_disjoint d.dmem d.regs.rbx.toBitVec 0 8 8 16
      externalObjectHeader.toBitVec.toInt (by decide) (by decide) (by decide)
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hkeep
    exact hkeep.trans hPair
  have hLoad : BytesAt d.dmem pc.toBitVec constructorLoadBytes := by
    have h := bytesAt_fragment pc.toBitVec externalLegacyWrapBytes constructorLoadBytes 0 hc (by decide) (by decide)
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using h
  have h0 : execute ⟨d,pc⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d,pc⟩ := by
    simpa using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_next execute d d1 pc (pc+6) stop (fuel+5) post hs0 ?_ ?_
  · rw [h0,stepConstructorVectorUsing_constructor (fetchG fsBase) ⟨d,pc⟩ _ (constructor_load_fetch pc hLoad)]
    have hClass : BitVec.ofInt 64 (classPointer.toNat : Int)=classPointer.toBitVec := by
      change BitVec.ofInt 64 (classPointer.toBitVec.toNat : Int)=classPointer.toBitVec
      simp only [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simpa only [hClass] using constructor_load_effect d pc (classPointer.toNat : Int) hStack
  · have hMove : BytesAt d1.dmem (pc+6).toBitVec externalMapMoveBytes := by
      rw [Int64.toBitVec_add]
      change BytesAt d.dmem (pc.toBitVec+6#64) externalMapMoveBytes
      exact bytesAt_fragment pc.toBitVec externalLegacyWrapBytes externalMapMoveBytes 6 hc (by decide) (by decide)
    have h6byte : d1.dmem.get? (pc+6).toBitVec=some 0x66 := by
      simpa [externalMapMoveBytes] using hMove 0 (by decide)
    have hNewMove := constructor_vector_fetch_nonprefix d1.dmem (pc+6) 0x66 h6byte (by decide) (by decide)
    refine runsWith_next execute d1 d2 (pc+6) (pc+11) stop (fuel+4) post (hs 6 (by decide)) ?_ ?_
    · rw [show execute ⟨d1,pc+6⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d1,pc+6⟩ by
        simpa only [show Int64.ofNat 6=(6 : Int64) by decide] using hcode d1 6 (by decide) hc,
        constructor_existing_legacy (fetchG fsBase) ⟨d1,pc+6⟩ _ hNewMove (external_map_move_fetch (pc+6) hMove)]
      simpa only [show d1.regs.r13=d.regs.r13 by rfl,Int64.add_assoc,
        show (6+5 : Int64)=11 by decide] using external_map_move_effect d1 (pc+6)
    · have h11byte : d2.dmem.get? (pc+11).toBitVec=some 0x48 := by
        change d.dmem.get? (pc+11).toBitVec=some 0x48
        have h := hc 11 (by decide)
        simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
          externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,Int64.toBitVec_add] using h
      have h11 : execute ⟨d2,pc+11⟩=stepWith (fetchG fsBase) ⟨d2,pc+11⟩ := by
        rw [show execute ⟨d2,pc+11⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d2,pc+11⟩ by
          simpa only [show Int64.ofNat 11=(11 : Int64) by decide] using hcode d2 11 (by decide) hc]
        exact constructor_scalar_48 (fetchG fsBase) ⟨d2,pc+11⟩ h11byte
      refine runsWith_step h11 (hs 11 (by decide)) (external_legacy_value_fetch fsBase pc hc) ?_
      simp only [Encoding.plain]
      simp_mmap_at
      change runsWith execute stop post (fuel+3) ⟨d3,pc+21⟩
      have h21byte : d3.dmem.get? (pc+21).toBitVec=some 0x48 := by
        change d.dmem.get? (pc+21).toBitVec=some 0x48
        have h := hc 21 (by decide)
        simpa [externalLegacyWrapBytes,constructorLoadBytes,externalMapMoveBytes,externalHeaderValueBytes,
          externalHeaderStoreBytes,externalUnpackBytes,externalLegacyStoreBytes,Int64.toBitVec_add] using h
      have h21 : execute ⟨d3,pc+21⟩=stepWith (fetchG fsBase) ⟨d3,pc+21⟩ := by
        rw [show execute ⟨d3,pc+21⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d3,pc+21⟩ by
          simpa only [show Int64.ofNat 21=(21 : Int64) by decide] using hcode d3 21 (by decide) hc]
        exact constructor_scalar_48 (fetchG fsBase) ⟨d3,pc+21⟩ h21byte
      refine runsWith_step h21 (hs 21 (by decide)) (external_legacy_store_fetch fsBase pc hc) ?_
      simp only [Encoding.plain]
      simp_mmap_at
      simp only [MachineData.store,Width.bytes,show d3.regs.rbx=d.regs.rbx by rfl,
        show d3.dmem=d.dmem by rfl,hHead,Effects.All]
      change runsWith execute stop post (fuel+2) ⟨d4,pc+24⟩
      have hUnpack : BytesAt d4.dmem (pc+24).toBitVec externalUnpackBytes := by
        rw [Int64.toBitVec_add]
        change BytesAt d4.dmem (pc.toBitVec+24#64) externalUnpackBytes
        exact bytesAt_fragment pc.toBitVec externalLegacyWrapBytes externalUnpackBytes 24 hc4 (by decide) (by decide)
      have h24byte : d4.dmem.get? (pc+24).toBitVec=some 0x66 := by
        simpa [externalUnpackBytes] using hUnpack 0 (by decide)
      have hNewUnpack := constructor_vector_fetch_nonprefix d4.dmem (pc+24) 0x66 h24byte (by decide) (by decide)
      refine runsWith_next execute d4 d5 (pc+24) (pc+28) stop (fuel+1) post (hs 24 (by decide)) ?_ ?_
      · rw [show execute ⟨d4,pc+24⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d4,pc+24⟩ by
          simpa only [show Int64.ofNat 24=(24 : Int64) by decide] using hcode d4 24 (by decide) hc4,
          constructor_existing_legacy (fetchG fsBase) ⟨d4,pc+24⟩ _ hNewUnpack (external_unpack_fetch (pc+24) hUnpack)]
        have hLow : (d4.zmms.get (.xmm .mm0)).take 64=classPointer.toBitVec := by
          change ((d.setAvxLegacyReg (.xmm .mm0) (classPointer.toBitVec.setWidth 128)).zmms.get (.xmm .mm0)).take 64=classPointer.toBitVec
          rw [legacy_xmm0_set,widen_take_word]
        have hHigh : (d4.zmms.get (.xmm .mm1)).take 64=d.regs.r13.toBitVec := by
          change ((d1.setAvxLegacyReg (.xmm .mm1) (d.regs.r13.toBitVec.setWidth 128)).zmms.get (.xmm .mm1)).take 64=d.regs.r13.toBitVec
          rw [legacy_xmm1_set,widen_take_word]
        simpa only [hLow,hHigh,Int64.add_assoc,show (24+4 : Int64)=28 by decide] using external_unpack_effect d4 (pc+24)
      · have hStore : BytesAt d5.dmem (pc+28).toBitVec externalLegacyStoreBytes := by
          rw [Int64.toBitVec_add]
          change BytesAt d4.dmem (pc.toBitVec+28#64) externalLegacyStoreBytes
          exact bytesAt_fragment pc.toBitVec externalLegacyWrapBytes externalLegacyStoreBytes 28 hc4 (by decide) (by decide)
        have h28byte : d5.dmem.get? (pc+28).toBitVec=some 0x0f := by
          simpa [externalLegacyStoreBytes] using hStore 0 (by decide)
        have hNewStore := constructor_vector_fetch_nonprefix d5.dmem (pc+28) 0x0f h28byte (by decide) (by decide)
        refine runsWith_next execute d5 (externalLegacyWrapData classPointer d) (pc+28) (pc+32) stop fuel post
          (hs 28 (by decide)) ?_ ?_
        · rw [show execute ⟨d5,pc+28⟩=stepConstructorVectorUsing (fetchG fsBase) ⟨d5,pc+28⟩ by
            simpa only [show Int64.ofNat 28=(28 : Int64) by decide] using hcode d5 28 (by decide) hc4,
            constructor_existing_legacy (fetchG fsBase) ⟨d5,pc+28⟩ _ hNewStore (external_legacy_vector_store_fetch (pc+28) hStore)]
          have hValue : d5.zmms.get (.xmm .mm0)=d.regs.r13.toBitVec ++ classPointer.toBitVec := legacy_xmm0_set d4 _
          have hFinal : {d5 with
              dmem := Mem.storeInt d5.dmem (d5.regs.rbx.toBitVec+8#64) 16
                (d5.zmms.get (.xmm .mm0)).toInt}=externalLegacyWrapData classPointer d := by
            rw [hValue]
            rfl
          simpa only [hFinal,Int64.add_assoc,show (28+4 : Int64)=32 by decide] using
            external_legacy_store_effect d5 (pc+28) oldPair hPair4
        · apply cont
          exact external_object_memory_frame owned d.dmem d.regs.rbx classPointer d.regs.r13 hSeparate

end Mochi.Machine.Mmap
