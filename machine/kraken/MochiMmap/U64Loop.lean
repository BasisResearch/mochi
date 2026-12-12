module

public import MochiMmap.U64
public import MochiMmap.U64Executor

@[expose] public section
namespace Mochi.Machine.Mmap

/-- The unboxed word result and the frame preserved by its read-only loop. -/
structure WordFrame (d e : MachineData) : Prop where
  memory : e.dmem = d.dmem
  vectors : e.zmms = d.zmms
  stack : e.regs.rsp = d.regs.rsp
  rbx : e.regs.rbx = d.regs.rbx
  rbp : e.regs.rbp = d.regs.rbp
  r12 : e.regs.r12 = d.regs.r12
  r13 : e.regs.r13 = d.regs.r13
  r14 : e.regs.r14 = d.regs.r14
  r15 : e.regs.r15 = d.regs.r15

def wordBits (byte : BitVec 64 → UInt8) (i : Nat) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc => wordBits byte i n ((acc <<< 8) ||| (byte (.ofNat 64 (i+n))).toBitVec.setWidth 64)

/-- One header/payload read iteration, with a continuation at its next block. -/
theorem u64_read_iteration_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8) (i j : Nat) (fuel : Nat) (post : MachineState → Prop)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 106 → base + .ofNat pc ≠ stop)
    (hmap : d.regs.rsi = map) (hi : d.regs.rcx.toNat = i) (hj : d.regs.rax.toNat = j)
    (hindex : j < size.toNat)
    (hp : Mem.loadInt d.dmem map.toBitVec 8 = some payload.toNat)
    (hb : ∀ k : BitVec 64, k.toNat < size.toNat →
      (k.toNat < 16 → Mem.loadInt d.dmem (map.toBitVec + k + 16#64) 1 = some (byte k).toNat) ∧
      (16 ≤ k.toNat → Mem.loadInt d.dmem (payload.toBitVec + k) 1 = some (byte k).toNat))
    (cont : ∀ e : MachineData, WordFrame d e → e.regs.rsi = map → e.regs.rcx.toNat = i →
      e.regs.rax.toNat = j → e.regs.rdi.toBitVec =
        ((d.regs.rdi.toBitVec <<< 8) ||| (byte d.regs.rax.toBitVec).toBitVec.setWidth 64) →
      runsWith execute stop post fuel ⟨e, base + (if i = j then 106 else 77)⟩) :
    runsWith execute stop post (fuel + 10) ⟨d, base + 81⟩ := by
  have h64 := hs 64 (by decide)
  have h69 := hs 69 (by decide)
  have h72 := hs 72 (by decide)
  have h75 := hs 75 (by decide)
  have h81 := hs 81 (by decide)
  have h85 := hs 85 (by decide)
  have h89 := hs 89 (by decide)
  have h91 := hs 91 (by decide)
  have h94 := hs 94 (by decide)
  have h98 := hs 98 (by decide)
  have h101 := hs 101 (by decide)
  have h104 := hs 104 (by decide)
  refine runsWith_step (hexec.code _ 81 (by decide)) h81 (u64_fetch_81 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro shift_af shift_of
  refine runsWith_step (hexec.code _ 85 (by decide)) h85 (u64_fetch_85 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 89 (by decide)) h89 (u64_fetch_89 base hc) ?_
  simp_mmap_at
  have hz : d.regs.rax.toBitVec - 15#64 = 0#64 ↔ j = 15 := by
    constructor
    · intro h
      have hh := congrArg (fun v : BitVec 64 => (v + 15#64).toNat) h
      simpa [BitVec.sub_add_cancel, hj] using hh
    · intro h
      have hh : d.regs.rax.toBitVec = 15#64 := BitVec.eq_of_toNat_eq (by simp [hj, h])
      simp [hh]
  have heq : d.regs.rcx.toBitVec - d.regs.rax.toBitVec = 0#64 ↔ i = j := by
    constructor
    · intro h
      have hh := congrArg (fun v : BitVec 64 => (v + d.regs.rax.toBitVec).toNat) h
      simpa [BitVec.sub_add_cancel, hi, hj] using hh
    · intro h
      have hh : d.regs.rcx.toBitVec = d.regs.rax.toBitVec :=
        BitVec.eq_of_toNat_eq (by simpa [hi, hj] using h)
      simp [hh]
  split
  · rename_i hheader
    rw [hz] at hheader
    have hh : d.regs.rax.toNat < 16 := by omega
    have hread := (hb d.regs.rax.toBitVec (by simpa [hj] using hindex)).1 hh
    simp only [Effects.All]
    refine runsWith_step (hexec.code _ 64 (by decide)) h64 (u64_fetch_64 base hc) ?_
    simp_mmap_at
    simp [hmap, hread, Effects.All]
    refine runsWith_step (hexec.code _ 69 (by decide)) h69 (u64_fetch_69 base hc) ?_
    simp_mmap_at
    intro or_af
    refine runsWith_step (hexec.code _ 72 (by decide)) h72 (u64_fetch_72 base hc) ?_
    simp_mmap_at
    refine runsWith_step (hexec.code _ 75 (by decide)) h75 (u64_fetch_75 base hc) ?_
    simp_mmap_at
    simp only [heq]
    split <;> rename_i hlast
    all_goals
      simp only [Effects.All]
      apply runsWith_fuel_mono (n := fuel) (by omega)
      try simp only [show (75 + 2 : Int64) = 77 by decide]
      first
      | rw [show (106 : Int64) = (if i = j then 106 else 77) by simp [hlast]]
      | rw [show (77 : Int64) = (if i = j then 106 else 77) by simp [hlast]]
      apply cont
      · constructor <;> rfl
      · rfl
      · exact hi
      · exact hj
      · simp
  · rename_i hheader
    rw [hz] at hheader
    have hh : 16 ≤ d.regs.rax.toNat := by omega
    have hread := (hb d.regs.rax.toBitVec (by simpa [hj] using hindex)).2 hh
    simp only [Effects.All]
    refine runsWith_step (hexec.code _ 91 (by decide)) h91 (u64_fetch_91 base hc) ?_
    simp_mmap_at
    simp [hmap, hp, Effects.All]
    refine runsWith_step (hexec.code _ 94 (by decide)) h94 (u64_fetch_94 base hc) ?_
    simp_mmap_at
    simp [hread, Effects.All]
    refine runsWith_step (hexec.code _ 98 (by decide)) h98 (u64_fetch_98 base hc) ?_
    simp_mmap_at
    intro or_af
    refine runsWith_step (hexec.code _ 101 (by decide)) h101 (u64_fetch_101 base hc) ?_
    simp_mmap_at
    refine runsWith_step (hexec.code _ 104 (by decide)) h104 (u64_fetch_104 base hc) ?_
    simp_mmap_at
    simp only [heq]
    split <;> rename_i hlast
    all_goals
      simp only [Effects.All]
      apply runsWith_fuel_mono (n := fuel) (by omega)
      try simp only [show (104 + 2 : Int64) = 106 by decide]
      first
      | rw [show (106 : Int64) = (if i = j then 106 else 77) by simp [hlast]]
      | rw [show (77 : Int64) = (if i = j then 106 else 77) by simp [hlast]]
      apply cont
      · constructor <;> rfl
      · rfl
      · exact hi
      · exact hj
      · simp


theorem u64_read_iteration (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8) (i j : Nat) (fuel : Nat) (post : MachineState → Prop)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 106 → base + .ofNat pc ≠ stop)
    (hmap : d.regs.rsi = map) (hi : d.regs.rcx.toNat = i) (hj : d.regs.rax.toNat = j)
    (hindex : j < size.toNat)
    (hp : Mem.loadInt d.dmem map.toBitVec 8 = some payload.toNat)
    (hb : ∀ k : BitVec 64, k.toNat < size.toNat →
      (k.toNat < 16 → Mem.loadInt d.dmem (map.toBitVec + k + 16#64) 1 = some (byte k).toNat) ∧
      (16 ≤ k.toNat → Mem.loadInt d.dmem (payload.toBitVec + k) 1 = some (byte k).toNat))
    (cont : ∀ e : MachineData, WordFrame d e → e.regs.rsi = map → e.regs.rcx.toNat = i →
      e.regs.rax.toNat = j → e.regs.rdi.toBitVec =
        ((d.regs.rdi.toBitVec <<< 8) ||| (byte d.regs.rax.toBitVec).toBitVec.setWidth 64) →
      returnsWith fetchC stop post fuel ⟨e, base + (if i = j then 106 else 77)⟩) :
    returnsWith fetchC stop post (fuel + 10) ⟨d, base + 81⟩ := by
  simpa only [runsWith_base] using
    u64_read_iteration_exec (stepWith fetchC) d base stop map payload size byte i j fuel post
      (U64Executor.base base) hc hs hmap hi hj hindex hp hb
      (fun e hf hm hi hj hv => by simpa only [runsWith_base] using cont e hf hm hi hj hv)


theorem WordFrame.trans {d e f : MachineData} (h : WordFrame d e) (k : WordFrame e f) :
    WordFrame d f :=
  ⟨k.memory.trans h.memory, k.vectors.trans h.vectors, k.stack.trans h.stack,
   k.rbx.trans h.rbx, k.rbp.trans h.rbp, k.r12.trans h.r12, k.r13.trans h.r13,
   k.r14.trans h.r14, k.r15.trans h.r15⟩

/-- The backward loop finishes after all remaining bytes, preserving its frame. -/
theorem u64_word_loop_exec (execute : MachineState → Effects) (n : Nat) (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8) (i : Nat) (fuel : Nat) (post : MachineState → Prop)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 106 → base + .ofNat pc ≠ stop)
    (hmap : d.regs.rsi = map) (hi : d.regs.rcx.toNat = i)
    (hj : d.regs.rax.toNat = i + n) (hindex : i + n < size.toNat)
    (hp : Mem.loadInt d.dmem map.toBitVec 8 = some payload.toNat)
    (hb : ∀ k : BitVec 64, k.toNat < size.toNat →
      (k.toNat < 16 → Mem.loadInt d.dmem (map.toBitVec + k + 16#64) 1 = some (byte k).toNat) ∧
      (16 ≤ k.toNat → Mem.loadInt d.dmem (payload.toBitVec + k) 1 = some (byte k).toNat))
    (cont : ∀ e : MachineData, WordFrame d e →
      e.regs.rdi.toBitVec = wordBits byte i (n+1) d.regs.rdi.toBitVec →
      runsWith execute stop post fuel ⟨e, base + 106⟩) :
    runsWith execute stop post (fuel + 12 * (n+1)) ⟨d, base + 81⟩ := by
  induction n generalizing d with
  | zero =>
    apply runsWith_fuel_mono (n := fuel + 10) (by omega)
    apply u64_read_iteration_exec execute d base stop map payload size byte i i fuel post hexec hc hs hmap hi
      (by simpa using hj) (by simpa using hindex) hp hb
    intro e hf _ _ _ ha
    simp only [ite_true]
    apply cont e hf
    have hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 i := by
      rw [←show d.regs.rax.toNat = i by simpa using hj]
      simp
    simpa only [wordBits, Nat.add_zero, hrax] using ha
  | succ n ih =>
    apply runsWith_fuel_mono (n := (fuel + 12*(n+1)+1)+10) (by omega)
    apply u64_read_iteration_exec execute d base stop map payload size byte i (i+(n+1))
      (fuel + 12*(n+1)+1) post hexec hc hs hmap hi hj hindex hp hb
    intro e hf hmap' hi' hj' ha
    simp only [ite_eq_right (show ¬i = i+(n+1) by omega)]
    have hc' : BytesAt e.dmem base.toBitVec u64Bytes := by simpa only [hf.memory] using hc
    refine runsWith_step (hexec.code _ 77 (by decide)) (hs 77 (by decide)) (u64_fetch_77 base hc') ?_
    simp_mmap_at
    apply ih
    · exact hc'
    · exact hmap'
    · exact hi'
    · change (e.regs.rax - 1).toNat = i + n
      simp only [UInt64.toNat_sub, show (1 : UInt64).toNat = 1 by rfl]
      have he := e.regs.rax.toNat_lt
      omega
    · omega
    · simpa only [hf.memory] using hp
    · simpa only [hf.memory] using hb
    · intro f hframe hval
      apply cont f
      · exact hf.trans ⟨hframe.memory, hframe.vectors, hframe.stack, hframe.rbx,
          hframe.rbp, hframe.r12, hframe.r13, hframe.r14, hframe.r15⟩
      · change f.regs.rdi.toBitVec = wordBits byte i (n+1) e.regs.rdi.toBitVec at hval
        rw [ha] at hval
        have hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (i+(n+1)) := by
          rw [←hj]
          simp
        simpa only [wordBits, hrax] using hval

theorem u64_word_loop (n : Nat) (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8) (i : Nat) (fuel : Nat) (post : MachineState → Prop)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 106 → base + .ofNat pc ≠ stop)
    (hmap : d.regs.rsi = map) (hi : d.regs.rcx.toNat = i)
    (hj : d.regs.rax.toNat = i + n) (hindex : i + n < size.toNat)
    (hp : Mem.loadInt d.dmem map.toBitVec 8 = some payload.toNat)
    (hb : ∀ k : BitVec 64, k.toNat < size.toNat →
      (k.toNat < 16 → Mem.loadInt d.dmem (map.toBitVec + k + 16#64) 1 = some (byte k).toNat) ∧
      (16 ≤ k.toNat → Mem.loadInt d.dmem (payload.toBitVec + k) 1 = some (byte k).toNat))
    (cont : ∀ e : MachineData, WordFrame d e →
      e.regs.rdi.toBitVec = wordBits byte i (n+1) d.regs.rdi.toBitVec →
      returnsWith fetchC stop post fuel ⟨e, base + 106⟩) :
    returnsWith fetchC stop post (fuel + 12 * (n+1)) ⟨d, base + 81⟩ := by
  simpa only [runsWith_base] using
    u64_word_loop_exec (stepWith fetchC) n d base stop map payload size byte i fuel post
      (U64Executor.base base) hc hs hmap hi hj hindex hp hb
      (fun e hf hv => by simpa only [runsWith_base] using cont e hf hv)


/-- The loop's frame suffices to transport a function return to its caller. -/
theorem WordFrame.result {d e : MachineData} {value : UInt64} {t : MachineState}
    (hf : WordFrame d e) (hr : U8Result e value t) : U8Result d value t := by
  rcases hr with ⟨ha, hm, hz, hs, hb, hp, h12, h13, h14, h15⟩
  exact ⟨ha, hm.trans hf.memory, hz.trans hf.vectors, by simpa only [hf.stack] using hs,
    hb.trans hf.rbx, hp.trans hf.rbp, h12.trans hf.r12, h13.trans hf.r13,
    h14.trans hf.r14, h15.trans hf.r15⟩

end Mochi.Machine.Mmap
