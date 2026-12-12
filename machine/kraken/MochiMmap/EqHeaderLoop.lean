import MochiMmap.EqHeader

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The bounded saved-header loop either finds a differing byte, finishes the
whole comparison, or hands the unmatched payload suffix to the next block. -/
theorem eq_header_loop (execute : MachineState → Effects) (n : Nat) (d : MachineData)
    (base stop : Int64) (start len k : Nat) (left right : Nat → UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base+.ofNat pc ≠ stop)
    (hb : start+len < 2^64)
    (hstart : d.regs.r8.toNat = start) (hlen : d.regs.rcx.toNat = len)
    (hk : d.regs.rax.toNat = k) (hkl : k < len)
    (hcount : k+n = min len (16-start))
    (hprefix : ∀ j, j < k → left j = right j)
    (hread : ∀ j, j < min len (16-start) →
      Mem.loadInt d.dmem (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64) 1 = some (left j).toNat ∧
      Mem.loadInt d.dmem (d.regs.r9.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (right j).toNat)
    (different : ∀ e : MachineData, EqLoopFrame d e → (∃ j, j < len ∧ left j ≠ right j) →
      runsWith execute stop post fuel ⟨e,base+376⟩)
    (equal : ∀ e : MachineData, EqLoopFrame d e → e.regs.rax.toNat = len →
      (∀ j, j < len → left j = right j) → runsWith execute stop post fuel ⟨e,base+179⟩)
    (payload : ∀ e : MachineData, EqLoopFrame d e →
      e.regs.rax.toNat = min len (16-start) →
      e.regs.rdi.toBitVec = BitVec.ofNat 64 (start+min len (16-start)) →
      (∀ j, j < min len (16-start) → left j = right j) →
      runsWith execute stop post fuel ⟨e,base+192⟩) :
    runsWith execute stop post (fuel+9*n+3) ⟨d,base+144⟩ := by
  induction n generalizing d k with
  | zero =>
    have hlimit : k = min len (16-start) := by omega
    have hsum : (d.regs.rax.toBitVec+d.regs.r8.toBitVec).toNat = k+start := by
      simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, hk, hstart]
      apply Nat.mod_eq_of_lt
      omega
    apply eq_payload_entry execute d base stop fuel post hexec hc hs
    · rw [hsum]
      omega
    · intro e hf he hi
      apply payload e hf
      · simpa only [he] using hk.trans hlimit
      · rw [hi]
        apply BitVec.eq_of_toNat_eq
        rw [hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro j hj
        apply hprefix j
        omega
  | succ n ih =>
    have hlimit : k < min len (16-start) := by omega
    have hsum : (d.regs.rax.toBitVec+d.regs.r8.toBitVec).toNat = k+start := by
      simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, hk, hstart]
      apply Nat.mod_eq_of_lt
      omega
    have hword : d.regs.rax.toBitVec = BitVec.ofNat 64 k := by
      rw [←hk]
      simp
    apply runsWith_fuel_mono (n := (fuel+9*n+3)+9) (by omega)
    apply eq_header_iteration execute d base stop (left k) (right k) (fuel+9*n+3) post hexec hc hs
    · rw [hsum]
      omega
    · simpa only [hword, BitVec.add_comm] using (hread k hlimit).1
    · simpa only [hword] using (hread k hlimit).2
    · intro e hf hrax hrdi
      by_cases heq : left k = right k
      · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hrax ⊢
        have hk' : e.regs.rax.toNat = k+1 := by
          have h := congrArg BitVec.toNat hrax
          simpa only [UInt64.toNat_toBitVec, BitVec.toNat_add, hk,
            show (1 : BitVec 64).toNat = 1 by rfl, Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)] using h
        have hprefix' : ∀ j, j < k+1 → left j = right j := by
          intro j hj
          by_cases hjk : j < k
          · exact hprefix j hjk
          · have hjk : j = k := by omega
            simpa only [hjk] using heq
        have hend : d.regs.rcx.toBitVec = d.regs.rax.toBitVec+1 ↔ len = k+1 := by
          constructor
          · intro h
            have h := congrArg BitVec.toNat h
            simpa only [UInt64.toNat_toBitVec, hlen, BitVec.toNat_add, hk,
              show (1 : BitVec 64).toNat = 1 by rfl, Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)] using h
          · intro h
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, hk, hlen, h,
              show (1 : BitVec 64).toNat = 1 by rfl, Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)]
        simp only [hend]
        by_cases hlast : len = k+1
        · simp only [hlast, ↓reduceIte]
          apply runsWith_fuel_mono (n := fuel) (by omega)
          apply equal e hf (hk'.trans hlast.symm)
          simpa only [hlast] using hprefix'
        · simp only [hlast, ↓reduceIte]
          apply ih e (k+1)
          · simpa only [hf.frame.memory] using hc
          · simpa only [hf.start] using hstart
          · simpa only [hf.length] using hlen
          · exact hk'
          · omega
          · omega
          · exact hprefix'
          · simpa only [hf.frame.memory, hf.header, hf.array] using hread
          · intro f hff hd
            exact different f (hf.trans hff) hd
          · intro f hff hn hp
            exact equal f (hf.trans hff) hn hp
          · intro f hff hn hi hp
            exact payload f (hf.trans hff) hn hi hp
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
        apply runsWith_fuel_mono (n := fuel) (by omega)
        exact different e hf ⟨k,hkl,heq⟩

/-- At most sixteen saved-header bytes are compared in one invocation. -/
theorem eq_header_bound (start len k n : Nat) (h : k+n = min len (16-start)) :
    9*n+3 ≤ 147 := by
  have hmin := Nat.min_le_right len (16-start)
  omega

end Mochi.Machine.Mmap
