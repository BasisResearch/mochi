import Mochi.Git.Object

/-! Helper lemmas for the codec proofs: `splitOn?`, decimal sizes, hex. -/

namespace Mochi.Git.Proof

theorem toNat_toUInt8' (k : Nat) : k.toUInt8.toNat = k % 256 := by simp
theorem toNat_ofNat8 (k : Nat) : (UInt8.ofNat k).toNat = k % 256 := by simp

theorem splitOn?_some {p : UInt8} {b x r : Bytes} (h : splitOn? p b = some (x, r)) :
    b = x ++ p :: r ∧ p ∉ x := by
  induction b generalizing x r with
  | nil => simp [splitOn?] at h
  | cons y b ih =>
    simp only [splitOn?] at h
    by_cases hy : y = p
    · subst hy; simp at h; obtain ⟨rfl, rfl⟩ := h; simp
    · simp only [hy, ite_false] at h
      cases e : splitOn? p b with
      | none => simp [e] at h
      | some ar =>
        obtain ⟨a, r'⟩ := ar
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih e
        refine ⟨by simp [h1], ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hy h.symm, h2⟩

theorem splitOn?_append' {p : UInt8} {x r : Bytes} (h : p ∉ x) :
    splitOn? p (x ++ p :: r) = some (x, r) := by
  induction x with
  | nil => simp [splitOn?]
  | cons z x ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, splitOn?, Ne.symm h.1, ite_false, ih h.2, Option.map_some]

theorem splitOn?_eq_some {p : UInt8} {b x r : Bytes} :
    splitOn? p b = some (x, r) ↔ b = x ++ p :: r ∧ p ∉ x :=
  ⟨splitOn?_some, fun ⟨h1, h2⟩ => h1 ▸ splitOn?_append' h2⟩

theorem splitOn?_append {p : UInt8} {x r : Bytes} (h : p ∉ x) :
    splitOn? p (x ++ p :: r) = some (x, r) := splitOn?_eq_some.2 ⟨rfl, h⟩

/-! ## Decimal -/

theorem digitChar_toNat {d : Nat} (h : d < 10) : (Nat.digitChar d).toNat = 48 + d := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

theorem parseDigits_snoc {l : Bytes} {v : Nat} {d : UInt8} (hl : parseDigits l = some v)
    (h1 : 48 ≤ d) (h2 : d ≤ 57) : parseDigits (l ++ [d]) = some (v * 10 + (d.toNat - 48)) := by
  induction l generalizing v with
  | nil =>
    simp [parseDigits] at hl; subst hl
    simp [parseDigits, h1, h2]
  | cons c l ih =>
    simp only [parseDigits] at hl
    split at hl
    · rename_i hc
      cases e : parseDigits l with
      | none => simp [e] at hl
      | some v' =>
        simp only [e, Option.map_some, Option.some.injEq] at hl
        subst hl
        simp only [List.cons_append, parseDigits, hc, and_self, ite_true, ih e,
          Option.map_some, List.length_append, List.length_cons, List.length_nil,
          Option.some.injEq]
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        generalize (c.toNat - 48) * 10 ^ l.length = X
        omega
    · simp at hl

theorem decimal_digit {n : Nat} (h : n < 10) : (Nat.digitChar n).toNat.toUInt8 = (48 + n).toUInt8 := by
  rw [digitChar_toNat h]

theorem parseDigits_decimal (n : Nat) : parseDigits (decimal n) = some n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold decimal
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i hn
      simp only [List.map_cons, List.map_nil]
      have := parseDigits_snoc (l := []) (v := 0) (d := (Nat.digitChar n).toNat.toUInt8) rfl
      simp only [List.nil_append] at this
      rw [this]
      · rw [decimal_digit hn]; simp; omega
      · rw [decimal_digit hn]; simp [UInt8.le_iff_toNat_le]; omega
      · rw [decimal_digit hn]; simp [UInt8.le_iff_toNat_le]; omega
    · rename_i hn
      simp only [List.map_append, List.map_cons, List.map_nil]
      have hm : n % 10 < 10 := Nat.mod_lt _ (by decide)
      have := ih (n / 10) (by omega)
      unfold decimal at this
      rw [parseDigits_snoc this] <;> rw [decimal_digit hm]
      · simp only [Option.some.injEq, toNat_toUInt8']; omega
      · simp [UInt8.le_iff_toNat_le]; omega
      · simp [UInt8.le_iff_toNat_le]; omega

theorem mem_decimal {n : Nat} {b : UInt8} (h : b ∈ decimal n) : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  simp only [decimal, List.mem_map] at h
  obtain ⟨c, hc, rfl⟩ := h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  have h1 : 48 ≤ c.toNat := this.1
  have h2 : c.toNat ≤ 57 := this.2
  rw [toNat_toUInt8']
  omega

theorem length_decimal {n : Nat} (h : n < 10 ^ 20) : (decimal n).length ≤ 20 := by
  simp only [decimal, List.length_map]
  exact (Nat.length_toDigits_le_iff (by decide) (by decide)).2 h

theorem parseDecimal_decimal (n : Nat) : parseDecimal (decimal n) = some n := by
  simp [parseDecimal, parseDigits_decimal]

theorem decimal_parseDecimal {b : Bytes} {n : Nat} (h : parseDecimal b = some n) : decimal n = b := by
  unfold parseDecimal at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-! ## Hex -/

theorem unhexDigit_hexDigit : ∀ n, n < 16 → unhexDigit (hexDigit n) = some n := by decide

theorem hexDigit_unhexDigit_all : (List.range 256).all (fun k =>
    match unhexDigit k.toUInt8 with
    | some n => decide (n < 16) && hexDigit n == k.toUInt8
    | none => true) = true := by decide +kernel

theorem hexDigit_unhexDigit {c : UInt8} {n : Nat} (h : unhexDigit c = some n) :
    n < 16 ∧ hexDigit n = c := by
  have := List.all_eq_true.1 hexDigit_unhexDigit_all c.toNat (List.mem_range.2 c.toNat_lt)
  have hc : c.toNat.toUInt8 = c := by simp
  simp only [hc, h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem unhex_hex (h : Bytes) : unhex (hex h) = some h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    have h1 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
    have h2 : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [hex, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp only [unhex, unhexDigit_hexDigit _ h1, unhexDigit_hexDigit _ h2, ih, Option.bind_eq_bind,
      Option.bind_some, Option.some.injEq, List.cons.injEq, and_true]
    apply UInt8.toNat_inj.1
    simp only [toNat_toUInt8']
    have := b.toNat_lt
    omega

theorem hex_unhex {b h : Bytes} (e : unhex b = some h) : hex h = b := by
  induction b using unhex.induct generalizing h with
  | case1 => simp [unhex] at e; subst e; rfl
  | case2 a c r ih =>
    simp only [unhex, Option.bind_eq_bind] at e
    cases ea : unhexDigit a with
    | none => simp [ea] at e
    | some x =>
      cases ec : unhexDigit c with
      | none => simp [ea, ec] at e
      | some y =>
        cases er : unhex r with
        | none => simp [ea, ec, er] at e
        | some t =>
          simp only [ea, ec, er, Option.bind_some, Option.some.injEq] at e
          subst e
          obtain ⟨hx, rfl⟩ := hexDigit_unhexDigit ea
          obtain ⟨hy, rfl⟩ := hexDigit_unhexDigit ec
          simp only [hex, List.flatMap_cons, List.cons_append, List.nil_append]
          have : ((x * 16 + y).toUInt8).toNat = x * 16 + y := by
            simp only [toNat_toUInt8']; omega
          rw [this, ← ih er]
          simp only [hex]
          congr 2 <;> congr 1 <;> omega
  | case3 r h3 h4 =>
    cases r with
    | nil => exact absurd rfl h3
    | cons a r =>
      cases r with
      | nil => simp [unhex] at e
      | cons c r => exact absurd rfl (h4 a c r)

end Mochi.Git.Proof
