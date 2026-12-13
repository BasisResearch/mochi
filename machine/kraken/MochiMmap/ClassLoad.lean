import MochiMmap.ConstructorStore
import MochiMmap.InitAddress
import MochiMmap.RipCode
import MochiMmap.HeaderWords
import MochiMmap.ExternalLegacyWrap

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def classVectorLoadBytes (a b c z : UInt8) : List UInt8 :=
  [0xf3,0x0f,0x7e,0x05,a,b,c,z]

theorem class_vector_load_decodes (a b c z : UInt8) :
    decodeConstructorVector (classVectorLoadBytes a b c z)=some
      (⟨8,.loadQ .mm0 ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩⟩,[]) := by
  let value := ((([a,b,c,z].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)
  have hu : unsigned 4 [a,b,c,z]=some (value,[]) := by rfl
  have hm := memory_rip_of_unsigned (⟨0,false,false,0,0,0,0⟩ : Prefix)
    [a,b,c,z] [] value hu
  have hr : constructorVectorRaw (classVectorLoadBytes a b c z)=some
      (⟨8,.loadQ .mm0 ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩⟩,[]) := by
    change ((Encoding.memory (⟨0,false,false,0,0,0,0⟩ : Prefix) 0 5 [a,b,c,z]).bind
      (fun (address,used,tail) => some ((⟨4+used,.loadQ .mm0 address⟩ : ConstructorVectorDecoded),tail))) = _
    rw [hm]
    rfl
  rw [decodeConstructorVector,hr]
  rfl

theorem class_vector_load_fetch {mem : DataMem} (pc : Int64) (a b c z : UInt8)
    (hc : BytesAt mem pc.toBitVec (classVectorLoadBytes a b c z)) :
    constructorVectorFetch mem pc=some
      ⟨8,.loadQ .mm0 ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩⟩ := by
  have h0 := hc 0 (by simp [classVectorLoadBytes])
  have h1 := hc 1 (by simp [classVectorLoadBytes])
  have h2 := hc 2 (by simp [classVectorLoadBytes])
  have h3 := hc 3 (by simp [classVectorLoadBytes])
  have h4 := hc 4 (by simp [classVectorLoadBytes])
  have h5 := hc 5 (by simp [classVectorLoadBytes])
  have h6 := hc 6 (by simp [classVectorLoadBytes])
  have h7 := hc 7 (by simp [classVectorLoadBytes])
  simp [classVectorLoadBytes] at h0 h1 h2 h3 h4 h5 h6 h7
  have hfull : constructorVectorExact [0xf3,0x0f,0x7e,0x05,a,b,c,z]=some
      ⟨8,.loadQ .mm0 ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩⟩ := by
    change constructorVectorExact (classVectorLoadBytes a b c z)=_
    rw [constructorVectorExact,class_vector_load_decodes]
  simp only [constructorVectorFetch,constructorVectorFetchAux,
    show constructorVectorExact []=none by rfl,
    show constructorVectorExact [0xf3]=none by rfl,
    show constructorVectorExact [0xf3,0x0f]=none by rfl,
    show constructorVectorExact [0xf3,0x0f,0x7e]=none by rfl,
    show constructorVectorExact [0xf3,0x0f,0x7e,0x05]=none by rfl,
    show constructorVectorExact [0xf3,0x0f,0x7e,0x05,a]=none by rfl,
    show constructorVectorExact [0xf3,0x0f,0x7e,0x05,a,b]=none by rfl,
    show constructorVectorExact [0xf3,0x0f,0x7e,0x05,a,b,c]=none by rfl,
    List.length_nil,List.length_cons,List.nil_append,List.cons_append,
    Nat.reduceAdd,Std.ExtHashMap.get?_eq_getElem?,BitVec.add_zero,h0,h1,h2,h3,h4,h5,h6,h7,hfull]


theorem class_vector_load_effect (d : MachineData) (pc slot : Int64)
    (a b c z : UInt8) (classPointer : UInt64)
    (ht : slot=pc+8+rel32Offset a b c z)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int)) :
    (constructorVectorInstruction
      ⟨8,.loadQ .mm0 ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩⟩ ⟨d,pc⟩).All
      (fun t => t.data=d.setAvxLegacyReg (.xmm .mm0) (classPointer.toBitVec.setWidth 128) ∧ t.pc=pc+8) := by
  have hClass : BitVec.ofInt 64 (classPointer.toNat : Int)=classPointer.toBitVec := by
    change BitVec.ofInt 64 (classPointer.toBitVec.toNat : Int)=classPointer.toBitVec
    simp only [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  simp [constructorVectorInstruction,MachineData.load,rip_address,Width.bytes,
    Effects.All,← ht,hslot,hClass]

theorem class_vector_load_loaded (execute : MachineState → Effects)
    (lookup : DataMem → Int64 → Option Encoding.Decoded) (d : MachineData)
    (pc slot stop : Int64) (a b c z : UInt8) (classPointer : UInt64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepConstructorStoreUsing lookup ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec (classVectorLoadBytes a b c z))
    (ht : slot=pc+8+rel32Offset a b c z) (hs : pc ≠ stop)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int))
    (cont : runsWith execute stop post fuel
      ⟨d.setAvxLegacyReg (.xmm .mm0) (classPointer.toBitVec.setWidth 128),pc+8⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_next execute d _ pc (pc+8) stop fuel post hs ?_ cont
  have hb : d.dmem.get? pc.toBitVec=some 0xf3 := by
    simpa [classVectorLoadBytes] using hc 0 (by simp [classVectorLoadBytes])
  rw [hcode,stepConstructorStoreUsing_nonprefix lookup ⟨d,pc⟩ 0xf3 hb (by decide),
    stepConstructorVectorUsing_constructor lookup ⟨d,pc⟩ _
      (class_vector_load_fetch pc a b c z hc)]
  exact class_vector_load_effect d pc slot a b c z classPointer ht hslot


def classVectorPrefixBytes (a b c z : UInt8) : List UInt8 :=
  classVectorLoadBytes a b c z ++ constructorClassSpillBytes

def classVectorPrefixData (d : MachineData) (classPointer : UInt64) : MachineData :=
  let loaded := d.setAvxLegacyReg (.xmm .mm0) (classPointer.toBitVec.setWidth 128)
  {loaded with dmem := Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 classPointer.toBitVec.toInt}

/-- The complete legacy prefix loads the linked class word and saves every
pointer bit in its actual stack slot before the heartbeat call. -/
theorem class_vector_prefix_loaded (execute : MachineState → Effects)
    (lookup : DataMem → Int64 → Option Encoding.Decoded) (owned : BitVec 64 → Prop)
    (d : MachineData) (pc slot stop : Int64) (a b c z : UInt8)
    (classPointer : UInt64) (oldWord : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,8] →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorStoreUsing lookup ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (classVectorPrefixBytes a b c z))
    (ht : slot=pc+8+rel32Offset a b c z)
    (hs : ∀ off : Nat, off ∈ [0,8] → pc+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int))
    (hstack : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some oldWord)
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
    (cont : (∀ p, owned p → (classVectorPrefixData d classPointer).dmem.get? p=d.dmem.get? p) →
      Mem.loadInt (classVectorPrefixData d classPointer).dmem (d.regs.rsp.toBitVec+8#64) 8=
        some (classPointer.toNat : Int) →
      runsWith execute stop post fuel ⟨classVectorPrefixData d classPointer,pc+14⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  let loaded := d.setAvxLegacyReg (.xmm .mm0) (classPointer.toBitVec.setWidth 128)
  have hLoad : BytesAt d.dmem pc.toBitVec (classVectorLoadBytes a b c z) := by
    have h := bytesAt_fragment pc.toBitVec (classVectorPrefixBytes a b c z)
      (classVectorLoadBytes a b c z) 0 hc (by rfl) (by simp [classVectorLoadBytes,classVectorPrefixBytes,constructorClassSpillBytes])
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using h
  have hSpill : BytesAt loaded.dmem (pc+8).toBitVec constructorClassSpillBytes := by
    rw [Int64.toBitVec_add]
    change BytesAt d.dmem (pc.toBitVec+8#64) constructorClassSpillBytes
    exact bytesAt_fragment pc.toBitVec (classVectorPrefixBytes a b c z) constructorClassSpillBytes 8 hc
      (by rfl) (by simp [classVectorLoadBytes,classVectorPrefixBytes,constructorClassSpillBytes])
  have h0 : execute ⟨d,pc⟩=stepConstructorStoreUsing lookup ⟨d,pc⟩ := by
    simpa using hcode d 0 (by decide)
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  change runsWith execute stop post ((fuel+1)+1) ⟨d,pc⟩
  apply class_vector_load_loaded execute lookup d pc slot stop a b c z classPointer (fuel+1) post
    h0 hLoad ht hs0 hslot
  have h8 : execute ⟨loaded,pc+8⟩=stepConstructorStoreUsing lookup ⟨loaded,pc+8⟩ := by
    simpa only [show Int64.ofNat 8=(8 : Int64) by rfl] using hcode loaded 8 (by decide)
  have hLow : (loaded.zmms.get (.xmm .mm0)).take 64=classPointer.toBitVec := by
    rw [show loaded.zmms.get (.xmm .mm0)=classPointer.toBitVec.setWidth 128 from
      legacy_xmm0_set d _,widen_take_word]
  apply constructor_class_spill_loaded execute lookup loaded (pc+8) stop oldWord fuel post
    h8 hSpill (hs 8 (by decide)) hstack
  have hFinal : {loaded with
      dmem := Mem.storeInt loaded.dmem (loaded.regs.rsp.toBitVec+8#64) 8
        ((loaded.zmms.get (.xmm .mm0)).take 64).toInt}=classVectorPrefixData d classPointer := by
    rw [hLow]
    rfl
  rw [hFinal]
  simp only [Int64.add_assoc,show (8+6 : Int64)=14 by decide]
  apply cont
  · intro p hp
    exact Mem.get?_storeInt_of_ne d.dmem (d.regs.rsp.toBitVec+8#64) p 8 _ (hSeparate p hp)
  · have hword := load_stored_u64 d.dmem (d.regs.rsp.toBitVec+8#64) classPointer.toBitVec
    change Mem.loadInt (Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 classPointer.toBitVec.toInt)
      (d.regs.rsp.toBitVec+8#64) 8=some (classPointer.toBitVec.toNat : Int) at hword
    simpa only [classVectorPrefixData,UInt64.toNat_toBitVec] using hword


def classScalarLoadBytes (a b c z : UInt8) : List UInt8 := [0x48,0x8b,0x2d,a,b,c,z]

theorem class_scalar_load_decodes (pc : Int64) (a b c z : UInt8) :
    decodeF pc (classScalarLoadBytes a b c z)=some
      (⟨7,plain .W64 (.mov (.reg (.low .rbp .W64))
        (.regOrMem (.mem ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩)))⟩,[]) := by
  apply decodeF_eq_of_some
  apply decodeE_eq_of_some
  apply decodeD_eq_of_some
  apply decodeC_eq_of_some
  let value := ((([a,b,c,z].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)
  have hu : unsigned 4 [a,b,c,z]=some (value,[]) := by rfl
  have hm := memory_rip_of_unsigned (⟨1,true,false,1,0,0,0⟩ : Prefix) [a,b,c,z] [] value hu
  have hrm : rmOperand ⟨1,true,false,1,0,0,0⟩ .W64 0 5 [a,b,c,z]=some
      (.mem ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩,4,[]) := by
    change (Encoding.memory ⟨1,true,false,1,0,0,0⟩ 0 5 [a,b,c,z]).map
      (fun (address,used,tail) => ((.mem address : RegOrMem .W64),used,tail)) = _
    rw [hm]
    rfl
  have hr : raw pc (classScalarLoadBytes a b c z)=some
      (⟨7,plain .W64 (.mov (.reg (.low .rbp .W64))
        (.regOrMem (.mem ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩)))⟩,[]) := by
    change ((rmOperand ⟨1,true,false,1,0,0,0⟩ .W64 0 5 [a,b,c,z]).bind
      (fun (other,used,tail) => some (plain .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem other)),used,tail))).map
      (fun (kind,used,tail) => ((⟨1+2+used,kind⟩ : Decoded),tail)) = _
    rw [hrm]
    rfl
  rw [decodeOne,hr]
  rfl

theorem class_scalar_load_fetch (fsBase : BitVec 64) {mem : DataMem}
    (pc : Int64) (a b c z : UInt8)
    (hc : BytesAt mem pc.toBitVec (classScalarLoadBytes a b c z)) :
    fetchG fsBase mem pc=some ⟨7,plain .W64 (.mov (.reg (.low .rbp .W64))
      (.regOrMem (.mem ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩)))⟩ := by
  have hb : mem.get? pc.toBitVec=some 0x48 := by
    simpa [classScalarLoadBytes] using hc 0 (by simp [classScalarLoadBytes])
  rw [fetchG_non_fs fsBase mem pc (by rw [hb]; decide)]
  exact fetchWith_seven decodeF pc 0x48 0x8b 0x2d a b c z _ hc
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (class_scalar_load_decodes pc a b c z)

/-- The small layout reads every bit of the same linked class word into RBP. -/
theorem class_scalar_load_loaded (execute : MachineState → Effects)
    (fsBase : BitVec 64) (d : MachineData) (pc slot stop : Int64)
    (a b c z : UInt8) (classPointer : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec (classScalarLoadBytes a b c z))
    (ht : slot=pc+7+rel32Offset a b c z) (hs : pc ≠ stop)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int))
    (cont : runsWith execute stop post fuel
      ⟨{d with regs := {d.regs with rbp := classPointer}},pc+7⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  have hb : d.dmem.get? pc.toBitVec=some 0x48 := by
    simpa [classScalarLoadBytes] using hc 0 (by simp [classScalarLoadBytes])
  have hcodeScalar : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    rw [hcode,stepConstructorStoreUsing_nonprefix (fetchG fsBase) ⟨d,pc⟩ 0x48 hb (by decide),
      constructor_scalar_48 (fetchG fsBase) ⟨d,pc⟩ hb]
  refine runsWith_step hcodeScalar hs (class_scalar_load_fetch fsBase pc a b c z hc) ?_
  have hClass : BitVec.ofInt 64 (classPointer.toNat : Int)=classPointer.toBitVec := by
    change BitVec.ofInt 64 (classPointer.toBitVec.toNat : Int)=classPointer.toBitVec
    simp only [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  simpa only [Encoding.plain,instruction,Instr.interp,Operation.interp,Operand.interp,
    RegOrMem.interp,MachineData.load,rip_address,BitVec.setWidth_eq,
    show Int64.ofNat 7=(7 : Int64) by rfl,← ht,hslot,Width.bytes,Effects.All,
    hClass,MachineData.set,MachineData.setReg,Reg64s.set,Reg64s.set64] using cont

end Mochi.Machine.Mmap
