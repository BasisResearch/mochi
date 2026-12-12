import MochiMmap.SliceReturnFetch
import MochiMmap.Stack
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The four saved caller registers and return word above the helper's locals. -/
structure SliceReturnStack (d caller : MachineData) (stop : Int64) : Prop where
  rbx : ∃ word : Int, Mem.loadInt d.dmem (d.regs.rsp.toBitVec+24#64) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.rbx.toBitVec
  rbp : ∃ word : Int, Mem.loadInt d.dmem (d.regs.rsp.toBitVec+32#64) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.rbp.toBitVec
  r12 : ∃ word : Int, Mem.loadInt d.dmem (d.regs.rsp.toBitVec+40#64) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.r12.toBitVec
  r13 : ∃ word : Int, Mem.loadInt d.dmem (d.regs.rsp.toBitVec+48#64) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.r13.toBitVec
  returnPC : ∃ word : Int, Mem.loadInt d.dmem (d.regs.rsp.toBitVec+56#64) 8 = some word ∧
    BitVec.ofInt 64 word = stop.toBitVec
  stack : d.regs.rsp.toBitVec+56#64 = caller.regs.rsp.toBitVec
  r14 : d.regs.r14 = caller.regs.r14
  r15 : d.regs.r15 = caller.regs.r15

theorem slice_short_returns (execute : MachineState → Effects) (d caller : MachineData)
    (base stop : Int64)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hs : ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] → base+.ofNat pc ≠ stop)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (U8Result { caller with dmem := d.dmem,zmms := d.zmms } d.regs.rcx)
      7 ⟨d,base+156⟩ := by
  obtain ⟨vb,hb,hvb⟩ := hstack.rbx
  obtain ⟨vp,hp,hvp⟩ := hstack.rbp
  obtain ⟨v12,h12,hv12⟩ := hstack.r12
  obtain ⟨v13,h13,hv13⟩ := hstack.r13
  obtain ⟨vr,hr,hvr⟩ := hstack.returnPC
  have hb' : Mem.loadInt d.dmem (24#64+d.regs.rsp.toBitVec) 8 = some vb := by simpa only [BitVec.add_comm] using hb
  have hp' : Mem.loadInt d.dmem (32#64+d.regs.rsp.toBitVec) 8 = some vp := by simpa only [BitVec.add_comm] using hp
  have h12' : Mem.loadInt d.dmem (40#64+d.regs.rsp.toBitVec) 8 = some v12 := by simpa only [BitVec.add_comm] using h12
  have h13' : Mem.loadInt d.dmem (48#64+d.regs.rsp.toBitVec) 8 = some v13 := by simpa only [BitVec.add_comm] using h13
  have hr' : Mem.loadInt d.dmem (56#64+d.regs.rsp.toBitVec) 8 = some vr := by simpa only [BitVec.add_comm] using hr
  have hs32 : 24#64+d.regs.rsp.toBitVec+8#64 = 32#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  have hs40 : 32#64+d.regs.rsp.toBitVec+8#64 = 40#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  have hs48 : 40#64+d.regs.rsp.toBitVec+8#64 = 48#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  have hs56 : 48#64+d.regs.rsp.toBitVec+8#64 = 56#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  refine runsWith_step (hcode _ 156 (by decide) hc) (hs 156 (by decide)) (slice_short_return_fetch_156 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 160 (by decide) hc) (hs 160 (by decide)) (slice_short_return_fetch_160 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 163 (by decide) hc) (hs 163 (by decide)) (slice_short_return_fetch_163 base hc) ?_
  simp_mmap_at
  simp [hb',Effects.All]
  refine runsWith_step (hcode _ 164 (by decide) hc) (hs 164 (by decide)) (slice_short_return_fetch_164 base hc) ?_
  simp_mmap_at
  simp only [hs32,hp',Effects.All]
  refine runsWith_step (hcode _ 165 (by decide) hc) (hs 165 (by decide)) (slice_short_return_fetch_165 base hc) ?_
  simp_mmap_at
  simp only [hs32,hs40,h12',Effects.All]
  refine runsWith_step (hcode _ 167 (by decide) hc) (hs 167 (by decide)) (slice_short_return_fetch_167 base hc) ?_
  simp_mmap_at
  simp only [hs32,hs40,hs48,h13',Effects.All]
  refine runsWith_step (hcode _ 169 (by decide) hc) (hs 169 (by decide)) (slice_short_return_fetch_169 base hc) ?_
  simp_mmap_at
  simp only [hs32,hs40,hs48,hs56,hr',Effects.All]
  have hvret : Int64.ofInt vr = stop := by
    apply Int64.toBitVec_inj.mp
    simpa only [Int64.toBitVec_ofInt] using hvr
  rw [hvret]
  simp only [runsWith,↓reduceIte,U8Result]
  refine ⟨True.intro,True.intro,True.intro,?_,?_,?_,?_,?_,hstack.r14,hstack.r15⟩
  · simp only [UInt64.toBitVec_add,UInt64.toBitVec_ofNat]
    rw [hs32,hs40,hs48,hs56,BitVec.add_comm 56#64 d.regs.rsp.toBitVec,hstack.stack]
    rfl
  · apply UInt64.toBitVec_inj.mp
    exact hvb
  · apply UInt64.toBitVec_inj.mp
    exact hvp
  · apply UInt64.toBitVec_inj.mp
    exact hv12
  · apply UInt64.toBitVec_inj.mp
    exact hv13


theorem slice_payload_returns (execute : MachineState → Effects) (d caller : MachineData)
    (base stop : Int64)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc ∈ [211,215,216,217,220,222,224] →
      BytesAt e.dmem (base+211).toBitVec slicePayloadReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (hs : ∀ pc : Nat, pc ∈ [211,215,216,217,220,222,224] → base+.ofNat pc ≠ stop)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (U8Result { caller with dmem := d.dmem,zmms := d.zmms } d.regs.rcx)
      7 ⟨d,base+211⟩ := by
  obtain ⟨vb,hb,hvb⟩ := hstack.rbx
  obtain ⟨vp,hp,hvp⟩ := hstack.rbp
  obtain ⟨v12,h12,hv12⟩ := hstack.r12
  obtain ⟨v13,h13,hv13⟩ := hstack.r13
  obtain ⟨vr,hr,hvr⟩ := hstack.returnPC
  have hb' : Mem.loadInt d.dmem (24#64+d.regs.rsp.toBitVec) 8 = some vb := by simpa only [BitVec.add_comm] using hb
  have hp' : Mem.loadInt d.dmem (32#64+d.regs.rsp.toBitVec) 8 = some vp := by simpa only [BitVec.add_comm] using hp
  have h12' : Mem.loadInt d.dmem (40#64+d.regs.rsp.toBitVec) 8 = some v12 := by simpa only [BitVec.add_comm] using h12
  have h13' : Mem.loadInt d.dmem (48#64+d.regs.rsp.toBitVec) 8 = some v13 := by simpa only [BitVec.add_comm] using h13
  have hr' : Mem.loadInt d.dmem (56#64+d.regs.rsp.toBitVec) 8 = some vr := by simpa only [BitVec.add_comm] using hr
  have hs32 : 24#64+d.regs.rsp.toBitVec+8#64 = 32#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  have hs40 : 32#64+d.regs.rsp.toBitVec+8#64 = 40#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  have hs48 : 40#64+d.regs.rsp.toBitVec+8#64 = 48#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  have hs56 : 48#64+d.regs.rsp.toBitVec+8#64 = 56#64+d.regs.rsp.toBitVec := by
    rw [BitVec.add_assoc,BitVec.add_comm d.regs.rsp.toBitVec 8#64,←BitVec.add_assoc]
    rfl
  refine runsWith_step (hcode _ 211 (by decide) hc) (hs 211 (by decide)) (slice_payload_return_fetch_211 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 215 (by decide) hc) (hs 215 (by decide)) (slice_payload_return_fetch_215 base hc) ?_
  simp_mmap_at
  simp [hb',Effects.All]
  refine runsWith_step (hcode _ 216 (by decide) hc) (hs 216 (by decide)) (slice_payload_return_fetch_216 base hc) ?_
  simp_mmap_at
  simp only [hs32,hp',Effects.All]
  refine runsWith_step (hcode _ 217 (by decide) hc) (hs 217 (by decide)) (slice_payload_return_fetch_217 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 220 (by decide) hc) (hs 220 (by decide)) (slice_payload_return_fetch_220 base hc) ?_
  simp_mmap_at
  simp only [hs32,hs40,h12',Effects.All]
  refine runsWith_step (hcode _ 222 (by decide) hc) (hs 222 (by decide)) (slice_payload_return_fetch_222 base hc) ?_
  simp_mmap_at
  simp only [hs32,hs40,hs48,h13',Effects.All]
  refine runsWith_step (hcode _ 224 (by decide) hc) (hs 224 (by decide)) (slice_payload_return_fetch_224 base hc) ?_
  simp_mmap_at
  simp only [hs32,hs40,hs48,hs56,hr',Effects.All]
  have hvret : Int64.ofInt vr = stop := by
    apply Int64.toBitVec_inj.mp
    simpa only [Int64.toBitVec_ofInt] using hvr
  rw [hvret]
  simp only [runsWith,↓reduceIte,U8Result]
  refine ⟨True.intro,True.intro,True.intro,?_,?_,?_,?_,?_,hstack.r14,hstack.r15⟩
  · simp only [UInt64.toBitVec_add,UInt64.toBitVec_ofNat]
    rw [hs32,hs40,hs48,hs56,BitVec.add_comm 56#64 d.regs.rsp.toBitVec,hstack.stack]
    rfl
  · apply UInt64.toBitVec_inj.mp
    exact hvb
  · apply UInt64.toBitVec_inj.mp
    exact hvp
  · apply UInt64.toBitVec_inj.mp
    exact hv12
  · apply UInt64.toBitVec_inj.mp
    exact hv13

end Mochi.Machine.Mmap
