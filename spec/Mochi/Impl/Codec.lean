import Mochi.Impl.ListEqTR
/-!
# Byte encodings with round-trip laws

Every value Mochi writes to disk goes through a `Codec`: an encoder, a
decoder that reads one value off the front of a byte list and returns the
rest, and the law `dec (enc a ++ rest) = some (a, rest)`. The law is bundled,
so codecs built from combinators are correct by construction, and
`decode ∘ encode = id` (`Codec.decode_encode`) holds for every codec.

Bytes are `List UInt8`; the I/O shell converts to and from `ByteArray`.
-/

namespace Mochi.Impl

abbrev Bytes := List UInt8

structure Codec (α : Type) where
  enc : α → Bytes
  dec : Bytes → Option (α × Bytes)
  dec_enc : ∀ a rest, dec (enc a ++ rest) = some (a, rest)

namespace Codec

variable {α β : Type}

/-- Decode a whole byte list: one value, nothing left over. -/
def decode (c : Codec α) (b : Bytes) : Option α :=
  match c.dec b with
  | some (a, []) => some a
  | _ => none

theorem decode_encode (c : Codec α) (a : α) : c.decode (c.enc a) = some a := by
  have := c.dec_enc a []
  rw [List.append_nil] at this
  simp [decode, this]

/-- Encodings are injective. -/
theorem enc_inj (c : Codec α) {a b : α} (h : c.enc a = c.enc b) : a = b := by
  have h1 := c.decode_encode a
  rw [h, c.decode_encode b] at h1
  exact (Option.some.inj h1).symm

/-! ## Base codecs -/

/-- One byte. -/
def byte : Codec UInt8 where
  enc b := [b]
  dec | b :: r => some (b, r) | [] => none
  dec_enc _ _ := rfl

/-- LEB128 varint encoding of a natural number. -/
def encNat (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: encNat (n / 128)
termination_by n
decreasing_by omega

def decNat : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: r =>
    if b.toNat < 128 then some (b.toNat, r)
    else (decNat r).map fun (m, r') => (b.toNat - 128 + 128 * m, r')

theorem decNat_encNat (n : Nat) (rest : Bytes) : decNat (encNat n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold encNat
    by_cases h : n < 128
    · have hb : (UInt8.ofNat n).toNat = n := by simp; omega
      simp only [h, ↓reduceIte, List.cons_append, List.nil_append, decNat, hb]
    · have hb : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by simp; omega
      have hn : ¬ n % 128 + 128 < 128 := by omega
      simp only [h, hn, ↓reduceIte, List.cons_append, decNat, hb]
      rw [ih (n / 128) (by omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      omega

def nat : Codec Nat := ⟨encNat, decNat, decNat_encNat⟩

def bool : Codec Bool where
  enc b := [if b then 1 else 0]
  dec | b :: r => some (b == 1, r) | [] => none
  dec_enc b _ := by cases b <;> rfl

/-! ## Combinators -/

/-- Transport along a section `f ∘ g = id`. -/
def iso (c : Codec α) (f : α → β) (g : β → α) (h : ∀ b, f (g b) = b) : Codec β where
  enc b := c.enc (g b)
  dec b := (c.dec b).map fun (a, r) => (f a, r)
  dec_enc b rest := by simp [c.dec_enc, h]

def prod (ca : Codec α) (cb : Codec β) : Codec (α × β) where
  enc p := ca.enc p.1 ++ cb.enc p.2
  dec b := do
    let (a, r) ← ca.dec b
    let (x, r) ← cb.dec r
    pure ((a, x), r)
  dec_enc p rest := by simp [List.append_assoc, ca.dec_enc, cb.dec_enc]

/-- Dependent pairs: the second codec may depend on the first value. -/
def sigma {γ : α → Type} (ca : Codec α) (cb : ∀ a, Codec (γ a)) : Codec (Σ a, γ a) where
  enc p := ca.enc p.1 ++ (cb p.1).enc p.2
  dec b := do
    let (a, r) ← ca.dec b
    let (x, r) ← (cb a).dec r
    pure (⟨a, x⟩, r)
  dec_enc p rest := by
    obtain ⟨a, x⟩ := p
    simp [List.append_assoc, ca.dec_enc, (cb a).dec_enc]

def decN (c : Codec α) : Nat → Bytes → Option (List α × Bytes)
  | 0, r => some ([], r)
  | n + 1, r => do
    let (a, r) ← c.dec r
    let (as, r) ← decN c n r
    pure (a :: as, r)

/-- `decN` as a loop (`decN_eq_decNTR`): one stack frame however many
elements, as `BCodec.decNB`. -/
def decNTR (c : Codec α) (n : Nat) (r : Bytes) : Option (List α × Bytes) := go n r #[]
where
  go : Nat → Bytes → Array α → Option (List α × Bytes)
  | 0, r, acc => some (acc.toList, r)
  | n + 1, r, acc => match c.dec r with
    | none => none
    | some (a, r) => go n r (acc.push a)

theorem decNTR_go (c : Codec α) : ∀ (n : Nat) (r : Bytes) (acc : Array α),
    decNTR.go c n r acc = (decN c n r).map fun p => (acc.toList ++ p.1, p.2)
  | 0, r, acc => by simp [decNTR.go, decN]
  | n + 1, r, acc => by
    simp only [decNTR.go, decN]
    cases c.dec r with
    | none => rfl
    | some p =>
      obtain ⟨a, r'⟩ := p
      show decNTR.go c n r' (acc.push a) = _
      rw [decNTR_go c n r' (acc.push a)]
      cases h : decN c n r' <;> simp [h]

@[csimp] theorem decN_eq_decNTR : @decN = @decNTR := by
  funext α c n r; simp [decNTR, decNTR_go]

theorem decN_enc (c : Codec α) (l : List α) (rest : Bytes) :
    decN c l.length (l.flatMap c.enc ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [decN, List.append_assoc, c.dec_enc, ih]

/-- Length-prefixed lists. -/
def list (c : Codec α) : Codec (List α) where
  enc l := encNat l.length ++ l.flatMap c.enc
  dec b := do
    let (n, r) ← decNat b
    decN c n r
  dec_enc l rest := by simp [List.append_assoc, decNat_encNat, decN_enc]

def option (c : Codec α) : Codec (Option α) where
  enc | none => [0] | some a => 1 :: c.enc a
  dec
    | 0 :: r => some (none, r)
    | 1 :: r => (c.dec r).map fun (a, r) => (some a, r)
    | _ => none
  dec_enc o rest := by cases o <;> simp [c.dec_enc]

/-- Raw byte strings, length-prefixed (decoded with `take`/`drop`, not byte
by byte, so large blobs do not recurse deeply, and without measuring the
rest of the input). -/
def bytes : Codec Bytes where
  enc b := encNat b.length ++ b
  dec b := do
    let (n, r) ← decNat b
    let t := r.take n
    if t.length = n then pure (t, r.drop n) else none
  dec_enc b rest := by simp [List.append_assoc, decNat_encNat]

/-- Characters as their code points. -/
def char : Codec Char := iso nat Char.ofNat Char.toNat Char.ofNat_toNat

def string : Codec String := iso (list char) String.ofList String.toList fun _ => String.ofList_toList

end Codec
end Mochi.Impl
