import Mochi.Crash.FS

/-!
# Facts about the file-system model

* byte-level effects of the operations the protocol uses;
* `Persist` lemmas;
* inversion of `Step` for each kind of call.
-/

namespace Mochi.Crash.Proof

open Mochi.Crash

/-! ## Operations on bytes -/

theorem write_end (b d : Bytes) : (FOp.write b.length d).apply b = b ++ d := by
  simp [FOp.apply]

theorem write_zero_nil (d : Bytes) : (FOp.write 0 d).apply [] = d := by
  simp [FOp.apply]

theorem applyOps_nil (b : Bytes) : applyOps [] b = b := rfl

theorem applyOps_append (l₁ l₂ : List FOp) (b : Bytes) :
    applyOps (l₁ ++ l₂) b = applyOps l₂ (applyOps l₁ b) := by
  simp [applyOps, List.foldl_append]

theorem applyOps_snoc (l : List FOp) (o : FOp) (b : Bytes) :
    applyOps (l ++ [o]) b = o.apply (applyOps l b) := by
  rw [applyOps_append]; rfl

/-! ## Persist -/

theorem persist_full (b : Bytes) (ops : List FOp) : Persist b ops (applyOps ops b) :=
  ⟨ops.length, Nat.le_refl _, Or.inl (by rw [List.take_length])⟩

theorem persist_nil {b x : Bytes} : Persist b [] x ↔ x = b := by
  constructor
  · rintro ⟨k, hk, h | ⟨off, d, j, hget, -, -⟩⟩
    · have : k = 0 := by simp at hk; omega
      subst this; simpa [applyOps] using h
    · simp at hget
  · rintro rfl; exact ⟨0, Nat.le_refl _, Or.inl rfl⟩

/-- Persisting `ops ++ [o]`: a persist of `ops`, or all of `ops` then a
(possibly torn) `o`. -/
theorem persist_snoc {b x : Bytes} {ops : List FOp} {o : FOp} (h : Persist b (ops ++ [o]) x) :
    Persist b ops x ∨ x = o.apply (applyOps ops b) ∨
      ∃ off d j, o = .write off d ∧ j < d.length ∧
        x = (FOp.write off (d.take j)).apply (applyOps ops b) := by
  obtain ⟨k, hk, h | ⟨off, d, j, hget, hj, hx⟩⟩ := h
  · by_cases hk' : k ≤ ops.length
    · left; refine ⟨k, hk', Or.inl ?_⟩
      rw [h, List.take_append_of_le_length hk']
    · right; left
      have : k = ops.length + 1 := by simp at hk; omega
      subst this
      rw [h, List.take_of_length_le (by simp), applyOps_snoc]
  · by_cases hk' : k < ops.length
    · left; refine ⟨k, Nat.le_of_lt hk', Or.inr ⟨off, d, j, ?_, hj, ?_⟩⟩
      · rw [List.getElem?_append_left hk'] at hget; exact hget
      · rw [hx, List.take_append_of_le_length (Nat.le_of_lt hk')]
    · have hk2 : k = ops.length := by
        rcases Nat.lt_or_ge k (ops.length + 1) with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hget; cases hget
      subst hk2
      rw [List.getElem?_append_right (Nat.le_refl _)] at hget
      simp at hget
      right; right
      refine ⟨off, d, j, hget, hj, ?_⟩
      rw [hx, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

/-- An invariant of bytes kept by every operation and every torn write in
`ops` holds of every persist of `ops`. -/
theorem persist_prefix {b x : Bytes} {ops : List FOp} {P : Bytes → Prop}
    (hb : P b) (hstep : ∀ k, k < ops.length → ∀ y, P y → ∀ o, ops[k]? = some o →
      P (o.apply y) ∧ ∀ off d j, o = .write off d → j ≤ d.length → P ((FOp.write off (d.take j)).apply y))
    (h : Persist b ops x) : P x := by
  have hall : ∀ k, k ≤ ops.length → P (applyOps (ops.take k) b) := by
    intro k
    induction k with
    | zero => intro _; simpa [applyOps] using hb
    | succ k ih =>
      intro hk
      have hk' : k < ops.length := by omega
      have hget : ops[k]? = some ops[k] := List.getElem?_eq_getElem hk'
      rw [List.take_add_one, hget]
      simp only [Option.toList_some]
      rw [applyOps_snoc]
      exact (hstep k hk' _ (ih (by omega)) _ hget).1
  obtain ⟨k, hk, h | ⟨off, d, j, hget, hj, hx⟩⟩ := h
  · rw [h]; exact hall k hk
  · have hk' : k < ops.length := by
      rcases Nat.lt_or_ge k ops.length with h' | h'
      · exact h'
      · simp [List.getElem?_eq_none h'] at hget
    rw [hx]
    exact (hstep k hk' _ (hall k hk) _ hget).2 off d j rfl (Nat.le_of_lt hj)

/-! ## Inversion of steps -/

theorem step_read {fs fs' : FS} {f : Name} {r : Ret} (h : Step fs (.read f) r fs') :
    fs' = fs ∧ (r = .err ∨ (fs.dcache f = none ∧ r = .enoent) ∨
      ∃ i, fs.dcache f = some i ∧ r = .data (fs.files i).cache) := by
  cases h with
  | read hi => exact ⟨rfl, Or.inr (Or.inr ⟨_, hi, rfl⟩)⟩
  | enoent hc hn => simp [Call.file?] at hc; subst hc; exact ⟨rfl, Or.inr (Or.inl ⟨hn, rfl⟩)⟩
  | fail _ _ => exact ⟨rfl, Or.inl rfl⟩

theorem step_create {fs fs' : FS} {f : Name} {r : Ret} (h : Step fs (.create f) r fs') :
    (fs' = fs ∧ (r = .err ∨ (fs.dcache f ≠ none ∧ r = .eexist))) ∨
    (fs.dcache f = none ∧ r = .ok ∧
      fs' = { fs with dcache := (DOp.create f fs.next).apply fs.dcache,
                      dpend := fs.dpend ++ [.create f fs.next],
                      files := fun j => if j = fs.next then File.empty else fs.files j,
                      next := fs.next + 1 }) := by
  cases h with
  | create hn => exact Or.inr ⟨hn, rfl, rfl⟩
  | eexist hi => exact Or.inl ⟨rfl, Or.inr ⟨by simp [hi], rfl⟩⟩
  | enoent hc _ => simp [Call.file?] at hc
  | fail _ _ => exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem step_rename {fs fs' : FS} {a b : Name} {r : Ret} (h : Step fs (.rename a b) r fs') :
    (fs' = fs ∧ r ≠ .ok) ∨
    ((∃ i, fs.dcache a = some i) ∧ r = .ok ∧
      fs' = { fs with dcache := (DOp.rename a b).apply fs.dcache, dpend := fs.dpend ++ [.rename a b] }) := by
  cases h with
  | rename hi => exact Or.inr ⟨⟨_, hi⟩, rfl, rfl⟩
  | enoent _ _ => exact Or.inl ⟨rfl, by simp⟩
  | fail _ _ => exact Or.inl ⟨rfl, by simp⟩

theorem step_write {fs fs' : FS} {f : Name} {off : Nat} {d : Bytes} {r : Ret}
    (h : Step fs (.write f off d) r fs') :
    (fs' = fs ∧ (r = .err ∨ r = .enoent)) ∨
    ∃ i j, fs.dcache f = some i ∧ j ≤ d.length ∧ r = writeRet d j ∧
      fs' = fs.setFile i { fs.files i with
          cache := (FOp.write off (d.take j)).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.write off (d.take j)] } := by
  cases h with
  | write hi hj => exact Or.inr ⟨_, _, hi, hj, rfl, rfl⟩
  | enoent _ _ => exact Or.inl ⟨rfl, Or.inr rfl⟩
  | fail _ _ => exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem step_append {fs fs' : FS} {f : Name} {d : Bytes} {r : Ret}
    (h : Step fs (.append f d) r fs') :
    (fs' = fs ∧ (r = .err ∨ r = .enoent)) ∨
    ∃ i j, fs.dcache f = some i ∧ j ≤ d.length ∧ r = writeRet d j ∧
      fs' = fs.setFile i { fs.files i with
          cache := (FOp.write (fs.files i).cache.length (d.take j)).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.write (fs.files i).cache.length (d.take j)] } := by
  cases h with
  | append hi hj => exact Or.inr ⟨_, _, hi, hj, rfl, rfl⟩
  | enoent _ _ => exact Or.inl ⟨rfl, Or.inr rfl⟩
  | fail _ _ => exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem step_trunc {fs fs' : FS} {f : Name} {n : Nat} {r : Ret} (h : Step fs (.trunc f n) r fs') :
    (fs' = fs ∧ r ≠ .ok) ∨
    ∃ i, fs.dcache f = some i ∧ r = .ok ∧
      fs' = fs.setFile i { fs.files i with
          cache := (FOp.trunc n).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.trunc n] } := by
  cases h with
  | trunc hi => exact Or.inr ⟨_, hi, rfl, rfl⟩
  | enoent _ _ => exact Or.inl ⟨rfl, by simp⟩
  | fail _ _ => exact Or.inl ⟨rfl, by simp⟩

theorem step_fsync {fs fs' : FS} {f : Name} {r : Ret} (h : Step fs (.fsync f) r fs') :
    (fs' = fs ∧ r = .enoent) ∨
    ∃ i, fs.dcache f = some i ∧
      ((r = .ok ∧ fs' = fs.setFile i { fs.files i with
          dur := applyOps (fs.files i).pend (fs.files i).dur, pend := [] }) ∨
       (r = .err ∧ ∃ b, Persist (fs.files i).dur (fs.files i).pend b ∧
          fs' = fs.setFile i { fs.files i with dur := b, pend := [] })) := by
  cases h with
  | fsync hi => exact Or.inr ⟨_, hi, Or.inl ⟨rfl, rfl⟩⟩
  | fsyncFail hi hp => exact Or.inr ⟨_, hi, Or.inr ⟨rfl, _, hp, rfl⟩⟩
  | enoent _ _ => exact Or.inl ⟨rfl, rfl⟩
  | fail _ hf => exact absurd rfl (hf f)

theorem step_fsyncdir {fs fs' : FS} {r : Ret} (h : Step fs .fsyncdir r fs') :
    (r = .ok ∧ fs' = { fs with ddur := applyDOps fs.dpend fs.ddur, dpend := [] }) ∨
    (r = .err ∧ ∃ k, k ≤ fs.dpend.length ∧
      fs' = { fs with ddur := applyDOps (fs.dpend.take k) fs.ddur, dpend := [] }) := by
  cases h with
  | fsyncdir => exact Or.inl ⟨rfl, rfl⟩
  | fsyncdirFail hk => exact Or.inr ⟨rfl, _, hk, rfl⟩
  | enoent hc _ => simp [Call.file?] at hc
  | fail hc _ => exact absurd rfl hc

/-! ## Directories -/

theorem applyDOps_append (l₁ l₂ : List DOp) (d : Dir) :
    applyDOps (l₁ ++ l₂) d = applyDOps l₂ (applyDOps l₁ d) := by
  simp [applyDOps, List.foldl_append]

theorem applyDOps_snoc (l : List DOp) (o : DOp) (d : Dir) :
    applyDOps (l ++ [o]) d = o.apply (applyDOps l d) := by
  rw [applyDOps_append]; rfl

/-- A prefix of `l ++ [o]` is a prefix of `l`, or all of it. -/
theorem take_snoc_cases (l : List DOp) (o : DOp) (k : Nat) (d : Dir) :
    (k ≤ l.length ∧ applyDOps ((l ++ [o]).take k) d = applyDOps (l.take k) d) ∨
    applyDOps ((l ++ [o]).take k) d = o.apply (applyDOps l d) := by
  by_cases hk : k ≤ l.length
  · exact Or.inl ⟨hk, by rw [List.take_append_of_le_length hk]⟩
  · right
    rw [List.take_append, List.take_of_length_le (by omega), applyDOps_append]
    have : k - l.length ≥ 1 := by omega
    obtain ⟨m, hm⟩ : ∃ m, k - l.length = m + 1 := ⟨k - l.length - 1, by omega⟩
    rw [hm, List.take_of_length_le (by simp)]; rfl

theorem setFile_files (fs : FS) (i : Ino) (f : File) (j : Ino) :
    (fs.setFile i f).files j = if j = i then f else fs.files j := rfl

end Mochi.Crash.Proof

namespace Mochi.Crash.Proof
open Mochi.Crash

theorem step_unlink {fs fs' : FS} {f : Name} {r : Ret} (h : Step fs (.unlink f) r fs') :
    (fs' = fs ∧ r ≠ .ok) ∨
    ((∃ i, fs.dcache f = some i) ∧ r = .ok ∧
      fs' = { fs with dcache := (DOp.unlink f).apply fs.dcache, dpend := fs.dpend ++ [.unlink f] }) := by
  cases h with
  | unlink hi => exact Or.inr ⟨⟨_, hi⟩, rfl, rfl⟩
  | enoent _ _ => exact Or.inl ⟨rfl, by simp⟩
  | fail _ _ => exact Or.inl ⟨rfl, by simp⟩

theorem step_mkdir {fs fs' : FS} {r : Ret} (h : Step fs .mkdir r fs') :
    (fs' = fs ∧ ((r = .eexist ∧ fs.rcache = true) ∨ r = .err)) ∨
    (fs.rcache = false ∧ r = .ok ∧ fs' = { fs with rcache := true, rpend := true }) := by
  cases h with
  | mkdir hc => exact Or.inr ⟨hc, rfl, rfl⟩
  | mkdirExists hc => exact Or.inl ⟨rfl, Or.inl ⟨rfl, hc⟩⟩
  | enoent hc _ => simp [Call.file?] at hc
  | fail _ _ => exact Or.inl ⟨rfl, Or.inr rfl⟩

theorem step_fsyncparent {fs fs' : FS} {r : Ret} (h : Step fs .fsyncparent r fs') :
    (r = .ok ∧ fs' = { fs with rdur := fs.rdur || fs.rpend, rpend := false }) ∨
    (r = .err ∧ (fs' = fs ∨ fs' = { fs with rdur := fs.rdur || fs.rpend, rpend := false })) := by
  cases h with
  | fsyncparent => exact Or.inl ⟨rfl, rfl⟩
  | fsyncparentFail => exact Or.inr ⟨rfl, Or.inr rfl⟩
  | enoent hc _ => simp [Call.file?] at hc
  | fail _ _ => exact Or.inr ⟨rfl, Or.inl rfl⟩

end Mochi.Crash.Proof
