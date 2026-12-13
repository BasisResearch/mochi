import MochiMmap.World

namespace Mochi.Machine.Mmap

/-- A completed Linux libc open call returns a descriptor or sets positive errno.
The separate interrupted case is the constructor's exact retry condition. -/
inductive LinuxOpenReply where
  | interrupted
  | error (errno : UInt32) (positive : 0 < errno.toNat)
      (signed : errno.toNat < 2^31) (terminal : errno ≠ 4)
  | descriptor (fd : UInt32) (signed : fd.toNat < 2^31)

namespace LinuxOpenReply

/-- Only the low 32 result bits are specified by the System V int return ABI. -/
def result : LinuxOpenReply → UInt32
  | .interrupted | .error _ _ _ _ => 0xffffffff
  | .descriptor fd _ => fd

def errorNumber : LinuxOpenReply → Option UInt32
  | .interrupted => some 4
  | .error errno _ _ _ => some errno
  | .descriptor _ _ => none

theorem result_sign (reply : LinuxOpenReply) :
    reply.result.toBitVec.msb = match reply with
      | .descriptor _ _ => false
      | _ => true := by
  cases reply with
  | interrupted => rfl
  | error errno positive signed terminal => simp [result,BitVec.msb_eq_decide]
  | descriptor fd signed =>
    simp only [result,BitVec.msb_eq_decide,UInt32.toNat_toBitVec]
    exact decide_eq_false (by simpa using Nat.not_le_of_lt signed)

theorem retry_iff (reply : LinuxOpenReply) :
    reply.errorNumber = some 4 ↔ reply = .interrupted := by
  cases reply with
  | interrupted => simp [errorNumber]
  | error errno positive signed terminal => simp [errorNumber,terminal]
  | descriptor fd signed => simp [errorNumber]

end LinuxOpenReply

/-- The external response stream permits every finite or infinite EINTR pattern. -/
structure LinuxOpenStream where
  reply : Nat → LinuxOpenReply
  cursor : Nat

namespace LinuxOpenStream

def current (s : LinuxOpenStream) : LinuxOpenReply := s.reply s.cursor

def advance (s : LinuxOpenStream) : LinuxOpenStream := { s with cursor := s.cursor+1 }

def skip (s : LinuxOpenStream) (n : Nat) : LinuxOpenStream := { s with cursor := s.cursor+n }

theorem skip_zero (s : LinuxOpenStream) : s.skip 0 = s := by cases s; rfl

theorem skip_succ (s : LinuxOpenStream) (n : Nat) : s.skip (n+1) = (s.skip n).advance := by
  rfl

theorem advance_skip (s : LinuxOpenStream) (n : Nat) : s.advance.skip n = s.skip (n+1) := by
  simp only [advance,skip,Nat.add_assoc,Nat.add_comm 1 n]

/-- The first n replies interrupt, and the next completed call terminates retry. -/
def InterruptedPrefix (s : LinuxOpenStream) (n : Nat) : Prop :=
  (∀ i, i < n → (s.skip i).current = .interrupted) ∧
  (s.skip n).current ≠ .interrupted

/-- Completion assumes a finite interruption prefix. Safety imposes no such bound. -/
def Responsive (s : LinuxOpenStream) : Prop := ∃ n, s.InterruptedPrefix n

theorem prefix_zero (s : LinuxOpenStream) :
    s.InterruptedPrefix 0 ↔ s.current ≠ .interrupted := by
  constructor
  · rintro ⟨_,ht⟩
    simpa only [skip_zero] using ht
  · intro ht
    exact ⟨by intro i hi; omega,by simpa only [skip_zero] using ht⟩

theorem prefix_succ (s : LinuxOpenStream) (n : Nat) :
    s.InterruptedPrefix (n+1) ↔
      s.current = .interrupted ∧ s.advance.InterruptedPrefix n := by
  constructor
  · rintro ⟨hi,ht⟩
    refine ⟨?_,?_,?_⟩
    · simpa only [skip_zero] using hi 0 (by omega)
    · intro i hit
      rw [advance_skip]
      exact hi (i+1) (by omega)
    · simpa only [advance_skip] using ht
  · rintro ⟨hc,hi,ht⟩
    constructor
    · intro i hit
      cases i with
      | zero => simpa only [skip_zero] using hc
      | succ i =>
        rw [← advance_skip]
        exact hi i (by omega)
    · simpa only [advance_skip] using ht

theorem prefix_unique (s : LinuxOpenStream) (n m : Nat)
    (hn : s.InterruptedPrefix n) (hm : s.InterruptedPrefix m) : n = m := by
  rcases hn with ⟨hni,hnt⟩
  rcases hm with ⟨hmi,hmt⟩
  rcases Nat.lt_trichotomy n m with hlt | heq | hgt
  · exact False.elim (hnt (hmi n hlt))
  · exact heq
  · exact False.elim (hmt (hni m hgt))

/-- Every stream has a prefix of the declared length or encounters an earlier
terminal response. This statement also covers the everywhere-EINTR stream. -/
theorem prefix_or_terminal (s : LinuxOpenStream) (n : Nat) :
    (∀ i, i < n → (s.skip i).current = .interrupted) ∨
    ∃ i, i < n ∧ s.InterruptedPrefix i := by
  induction n with
  | zero => exact Or.inl (by intro i hi; omega)
  | succ n ih =>
    rcases ih with hi | ⟨i,hit,hp⟩
    · by_cases hn : (s.skip n).current = .interrupted
      · left
        intro i hit
        by_cases hil : i < n
        · exact hi i hil
        · have hie : i = n := by omega
          simpa only [hie] using hn
      · exact Or.inr ⟨n,by omega,hi,hn⟩
    · exact Or.inr ⟨i,by omega,hp⟩

/-- No finite completion assumption can be derived for permanent EINTR. -/
theorem interrupted_not_responsive (cursor : Nat) :
    ¬ Responsive ⟨fun _ => .interrupted,cursor⟩ := by
  rintro ⟨n,_,ht⟩
  exact ht rfl

end LinuxOpenStream

end Mochi.Machine.Mmap
