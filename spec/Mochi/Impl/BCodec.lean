import Mochi.Impl.Log

/-!
# Fast codecs over `ByteArray`, proved equal to the list codecs

A `BCodec c` is an encoder that appends to a `ByteArray` and a decoder that
reads at an index of a `ByteArray`, tied to the list codec `c` in both
directions:

* `enc_ok`: appending `a` adds exactly the bytes `c.enc a`;
* `dec_ok`: on *every* array and index (not only on valid encodings), the fast
  decoder returns what `c.dec` returns on the bytes from that index on, with
  the rest of the input given by its start index (`dec_eq`).

Instances for the base codecs and combinators of `Codec.lean` are here; those
for every other codec the checkpoint (`Fast/Ckpt.lean`'s `ckptC`) is built
from, and `ckptB` itself, are in `Fast/CkptB.lean`. Bytes values are still lists (`Bytes`), so a byte string is
read off the array with one pass building its list (`sliceList`), no
`take`/`drop`/`length` of the input; payloads are cut out with
`ByteArray.extract`.
-/

namespace Mochi.Impl

/-! ## `ByteArray` as a list -/

namespace BA

theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih =>
    rw [ih]
    have hi : i < bs.data.toList.length := by simpa using h
    have : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i+1) := by
      rw [List.drop_eq_getElem_cons hi]
      congr 1
      cases bs with
      | mk d =>
      simp only [ByteArray.get!]
      simp at hi
      rw [getElem!_pos d i hi]; simp
    simp [this]
  | case2 i r h =>
    rw [List.drop_eq_nil_of_le (by simp; omega)]; simp

theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, toList_loop]

@[simp] theorem length_toList (bs : ByteArray) : bs.toList.length = bs.size := by
  simp [toList_eq]

@[simp] theorem toList_push (bs : ByteArray) (x : UInt8) : (bs.push x).toList = bs.toList ++ [x] := by
  cases bs; simp [toList_eq, ByteArray.push]

@[simp] theorem toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [toList_eq]

@[simp] theorem toList_empty' : ByteArray.empty.toList = [] := ByteArray.toList_empty

theorem toList_extract (a : ByteArray) (b e : Nat) :
    (a.extract b e).toList = (a.toList.drop b).take (e - b) := by
  simp [toList_eq]

theorem getElem_toList (a : ByteArray) (i : Nat) (h : i < a.size) :
    a.toList[i]'(by simpa using h) = a[i] := by
  cases a; simp [toList_eq, ByteArray.getElem_eq_getElem_data]

theorem drop_cons (a : ByteArray) {i : Nat} (h : i < a.size) :
    a.toList.drop i = a[i] :: a.toList.drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), getElem_toList]

theorem drop_size (a : ByteArray) : a.toList.drop a.size = [] := by
  simp

theorem drop_pos {a : ByteArray} {r : Bytes} (h : r <:+ a.toList) :
    a.toList.drop (a.size - r.length) = r := by
  obtain ⟨t, ht⟩ := h
  have : a.size - r.length = t.length := by
    rw [← length_toList, ← ht]; simp
  rw [this, ← ht]; simp

theorem pos_le (a : ByteArray) (r : Bytes) : a.size - r.length ≤ a.size := Nat.sub_le _ _

theorem drop_suffix (a : ByteArray) (i : Nat) : a.toList.drop i <:+ a.toList := List.drop_suffix _ _

theorem pos_drop (a : ByteArray) {i : Nat} (h : i ≤ a.size) : a.size - (a.toList.drop i).length = i := by
  simp; omega

/-- The byte at a suffix's start. -/
theorem cons_pos {a : ByteArray} {x : UInt8} {r : Bytes} (h : x :: r <:+ a.toList) :
    ∃ hi : a.size - (x :: r).length < a.size, a[a.size - (x :: r).length] = x ∧
      a.size - r.length = a.size - (x :: r).length + 1 ∧ r <:+ a.toList := by
  have hl := h.length_le
  simp only [length_toList, List.length_cons] at hl
  have hlt : a.size - (x :: r).length < a.size := by simp; omega
  refine ⟨hlt, ?_, by simp; omega, (List.suffix_cons x r).trans h⟩
  have := drop_pos h
  rw [drop_cons a hlt] at this
  exact (List.cons.inj this).1

end BA

/-! ## Agreement of a fast and a list decoder's result -/

/-- `x` (fast, the rest as an index) and `y` (list, the rest as a list) agree on `arr`:
same value, and the list rest is the suffix of `arr` at the fast index. -/
def Agree {β : Type} (arr : ByteArray) (x : Option (β × Nat)) (y : Option (β × Bytes)) : Prop :=
  x = y.map (fun p => (p.1, arr.size - p.2.length)) ∧ ∀ p, y = some p → p.2 <:+ arr.toList

namespace Agree

variable {α β : Type} {arr : ByteArray}

theorem none : Agree arr (none : Option (β × Nat)) none := ⟨rfl, by simp⟩

theorem some {b : β} {r : Bytes} (h : r <:+ arr.toList) :
    Agree arr (Option.some (b, arr.size - r.length)) (Option.some (b, r)) :=
  ⟨rfl, by simp; exact h⟩

theorem pure {b : β} {r : Bytes} (h : r <:+ arr.toList) :
    Agree arr (Pure.pure (b, arr.size - r.length)) (Pure.pure (b, r)) := some h

theorem bind {x : Option (α × Nat)} {y : Option (α × Bytes)}
    {f : α × Nat → Option (β × Nat)} {g : α × Bytes → Option (β × Bytes)}
    (h : Agree arr x y) (hfg : ∀ a r, r <:+ arr.toList → Agree arr (f (a, arr.size - r.length)) (g (a, r))) :
    Agree arr (x >>= f) (y >>= g) := by
  obtain ⟨h1, h2⟩ := h
  subst h1
  cases y with
  | none => exact none
  | some p =>
    obtain ⟨a, r⟩ := p
    exact hfg a r (h2 _ rfl)

theorem map {x : Option (α × Nat)} {y : Option (α × Bytes)}
    {f : α × Nat → β × Nat} {g : α × Bytes → β × Bytes}
    (h : Agree arr x y) (hfg : ∀ a r, r <:+ arr.toList → Agree arr (Option.some (f (a, arr.size - r.length)))
      (Option.some (g (a, r)))) :
    Agree arr (x.map f) (y.map g) := by
  have := bind (f := fun p => Option.some (f p)) (g := fun p => Option.some (g p)) h hfg
  simpa [Option.map_eq_bind, Function.comp_def] using this

/-- The equation form. -/
theorem eq {x : Option (β × Nat)} {y : Option (β × Bytes)} (h : Agree arr x y) :
    x = y.map (fun p => (p.1, arr.size - p.2.length)) := h.1

end Agree

/-! ## Fast codecs -/

structure BCodec {α : Type} (c : Codec α) where
  /-- append the encoding of a value -/
  enc : α → ByteArray → ByteArray
  /-- decode a value at an index; returns the index after it -/
  dec : ByteArray → Nat → Option (α × Nat)
  enc_ok : ∀ a buf, (enc a buf).toList = buf.toList ++ c.enc a
  dec_ok : ∀ arr i, i ≤ arr.size → Agree arr (dec arr i) (c.dec (arr.toList.drop i))

namespace BCodec

variable {α β : Type} {c : Codec α}

/-- The fast decoder is the list decoder, on every input. -/
theorem dec_eq (B : BCodec c) (arr : ByteArray) (i : Nat) (h : i ≤ arr.size) :
    B.dec arr i = (c.dec (arr.toList.drop i)).map fun (a, r) => (a, arr.size - r.length) :=
  (B.dec_ok arr i h).eq

/-- The fast encoder is the list encoder. -/
theorem enc_eq (B : BCodec c) (a : α) : (B.enc a ByteArray.empty).toList = c.enc a := by
  simp [B.enc_ok]

theorem dec_at (B : BCodec c) {arr : ByteArray} {r : Bytes} (h : r <:+ arr.toList) :
    Agree arr (B.dec arr (arr.size - r.length)) (c.dec r) := by
  have := B.dec_ok arr _ (BA.pos_le arr r)
  rwa [BA.drop_pos h] at this

/-- Decode a whole array: one value, nothing left over (`Codec.decode`). -/
def decode (B : BCodec c) (arr : ByteArray) : Option α :=
  match B.dec arr 0 with
  | Option.some (a, j) => if j = arr.size then Option.some a else Option.none
  | Option.none => Option.none

theorem decode_eq (B : BCodec c) (arr : ByteArray) : B.decode arr = c.decode arr.toList := by
  have h := B.dec_ok arr 0 (Nat.zero_le _)
  simp only [List.drop_zero] at h
  obtain ⟨h1, h2⟩ := h
  unfold decode Codec.decode
  rw [h1]
  cases hc : c.dec arr.toList with
  | none => simp
  | some p =>
    obtain ⟨a, r⟩ := p
    cases r with
    | nil => simp
    | cons x r =>
      simp only [Option.map_some]
      have := (h2 _ hc).length_le
      simp at this ⊢; omega

/-- Build from a proof at every suffix of the array. -/
theorem dec_ok_of_suffix {arr : ByteArray} {f : Nat → Option (α × Nat)} {g : Bytes → Option (α × Bytes)}
    (h : ∀ r, r <:+ arr.toList → Agree arr (f (arr.size - r.length)) (g r)) (i : Nat) (hi : i ≤ arr.size) :
    Agree arr (f i) (g (arr.toList.drop i)) := by
  have := h _ (BA.drop_suffix arr i)
  rwa [BA.pos_drop arr hi] at this

end BCodec

/-! ## Base codecs -/

namespace BCodec

open Codec

variable {α β : Type}

def encNatB (n : Nat) (buf : ByteArray) : ByteArray :=
  if n < 128 then buf.push (UInt8.ofNat n) else encNatB (n / 128) (buf.push (UInt8.ofNat (n % 128 + 128)))
termination_by n
decreasing_by omega

theorem encNatB_ok (n : Nat) (buf : ByteArray) : (encNatB n buf).toList = buf.toList ++ encNat n := by
  induction n using Nat.strongRecOn generalizing buf with
  | ind n ih =>
    unfold encNatB encNat
    by_cases h : n < 128
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [ih _ (by omega)]
      simp

def decNatB (arr : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if h : i < arr.size then
    let b := arr[i]
    if b.toNat < 128 then some (b.toNat, i + 1)
    else (decNatB arr (i + 1)).map fun (m, j) => (b.toNat - 128 + 128 * m, j)
  else none
termination_by arr.size - i

theorem decNatB_ok (arr : ByteArray) :
    ∀ r, r <:+ arr.toList → Agree arr (decNatB arr (arr.size - r.length)) (decNat r)
  | [], _ => by
    unfold decNatB; simp [decNat]; exact Agree.none
  | x :: r, h => by
    obtain ⟨hi, hx, hp, hr⟩ := BA.cons_pos h
    unfold decNatB
    simp only [hi, ↓reduceDIte]
    simp only [hx, decNat]
    split
    · rw [← hp]; exact Agree.some hr
    · rw [← hp]
      exact Agree.map (decNatB_ok arr r hr) fun _ _ hr' => Agree.some hr'

def nat : BCodec Codec.nat where
  enc := encNatB
  dec := decNatB
  enc_ok := encNatB_ok
  dec_ok _ := dec_ok_of_suffix (decNatB_ok _)

def bool : BCodec Codec.bool where
  enc b buf := buf.push (if b then 1 else 0)
  dec arr i := if h : i < arr.size then some (arr[i] == 1, i + 1) else none
  enc_ok b buf := by simp [Codec.bool]
  dec_ok _ := dec_ok_of_suffix fun r h => by
    cases r with
    | nil => simp [Codec.bool]; exact Agree.none
    | cons x r =>
      obtain ⟨hi, hx, hp, hr⟩ := BA.cons_pos h
      simp only [hi, ↓reduceDIte, hx, Codec.bool]
      rw [← hp]; exact Agree.some hr

/-! ## Combinators -/

def iso {c : Codec α} (B : BCodec c) (f : α → β) (g : β → α) (h : ∀ b, f (g b) = b) :
    BCodec (Codec.iso c f g h) where
  enc b buf := B.enc (g b) buf
  dec arr i := (B.dec arr i).map fun (a, j) => (f a, j)
  enc_ok b buf := B.enc_ok (g b) buf
  dec_ok arr i hi := Agree.map (B.dec_ok arr i hi) fun _ _ hr => Agree.some hr

def prod {ca : Codec α} {cb : Codec β} (A : BCodec ca) (B : BCodec cb) : BCodec (Codec.prod ca cb) where
  enc p buf := B.enc p.2 (A.enc p.1 buf)
  dec arr i := do
    let (a, j) ← A.dec arr i
    let (b, k) ← B.dec arr j
    pure ((a, b), k)
  enc_ok p buf := by simp [Codec.prod, A.enc_ok, B.enc_ok, List.append_assoc]
  dec_ok arr i hi := Agree.bind (A.dec_ok arr i hi) fun _ _ hr =>
    Agree.bind (B.dec_at hr) fun _ _ hr' => Agree.pure hr'

def sigma {γ : α → Type} {ca : Codec α} {cb : ∀ a, Codec (γ a)} (A : BCodec ca) (B : ∀ a, BCodec (cb a)) :
    BCodec (Codec.sigma ca cb) where
  enc p buf := (B p.1).enc p.2 (A.enc p.1 buf)
  dec arr i := do
    let (a, j) ← A.dec arr i
    let (x, k) ← (B a).dec arr j
    pure (⟨a, x⟩, k)
  enc_ok p buf := by simp [Codec.sigma, A.enc_ok, (B p.1).enc_ok, List.append_assoc]
  dec_ok arr i hi := Agree.bind (A.dec_ok arr i hi) fun a _ hr =>
    Agree.bind ((B a).dec_at hr) fun _ _ hr' => Agree.pure hr'

/-- `n` values, accumulated in an array. -/
def decNB {c : Codec α} (B : BCodec c) (arr : ByteArray) : Nat → Nat → Array α → Option (List α × Nat)
  | 0, i, acc => some (acc.toList, i)
  | n + 1, i, acc => match B.dec arr i with
    | none => none
    | some (a, j) => decNB B arr n j (acc.push a)

theorem decNB_ok {c : Codec α} (B : BCodec c) (arr : ByteArray) :
    ∀ n r (acc : Array α), r <:+ arr.toList →
      Agree arr (decNB B arr n (arr.size - r.length) acc)
        ((decN c n r).map fun (as, r) => (acc.toList ++ as, r))
  | 0, r, acc, h => by simp [decNB, decN]; exact Agree.some h
  | n + 1, r, acc, h => by
    obtain ⟨h1, h2⟩ := B.dec_at h
    simp only [decNB, decN]
    rw [h1]
    cases hc : c.dec r with
    | none => simp; exact Agree.none
    | some p =>
      obtain ⟨a, r1⟩ := p
      have := decNB_ok B arr n r1 (acc.push a) (h2 _ hc)
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      revert this
      cases decN c n r1 <;> simp [pure]

theorem foldl_enc {c : Codec α} (B : BCodec c) (l : List α) (buf : ByteArray) :
    (l.foldl (fun b a => B.enc a b) buf).toList = buf.toList ++ l.flatMap c.enc := by
  induction l generalizing buf with
  | nil => simp
  | cons a l ih => simp [ih, B.enc_ok, List.append_assoc]

def list {c : Codec α} (B : BCodec c) : BCodec (Codec.list c) where
  enc l buf := l.foldl (fun b a => B.enc a b) (encNatB l.length buf)
  dec arr i := do
    let (n, j) ← decNatB arr i
    decNB B arr n j #[]
  enc_ok l buf := by simp [Codec.list, foldl_enc, encNatB_ok, List.append_assoc]
  dec_ok arr i hi := Agree.bind (nat.dec_ok arr i hi) fun n r hr => by
    have := decNB_ok B arr n r #[] hr
    simpa using this

def option {c : Codec α} (B : BCodec c) : BCodec (Codec.option c) where
  enc o buf := match o with
    | none => buf.push 0
    | some a => B.enc a (buf.push 1)
  dec arr i := if h : i < arr.size then
      let x := arr[i]
      if x = 0 then some (none, i + 1)
      else if x = 1 then (B.dec arr (i + 1)).map fun (a, j) => (some a, j)
      else none
    else none
  enc_ok o buf := by cases o <;> simp [Codec.option, B.enc_ok]
  dec_ok _ := dec_ok_of_suffix fun r h => by
    cases r with
    | nil => simp [Codec.option]; exact Agree.none
    | cons x r =>
      obtain ⟨hi, hx, hp, hr⟩ := BA.cons_pos h
      simp only [hi, ↓reduceDIte, hx]
      rw [← hp]
      by_cases h0 : x = 0
      · subst h0; simp [Codec.option]; exact Agree.some hr
      by_cases h1 : x = 1
      · subst h1; simp [Codec.option]; exact Agree.map (B.dec_at hr) fun _ _ hr' => Agree.some hr'
      simp [Codec.option, h0, h1]; exact Agree.none

/-- The bytes `arr[j, e)` followed by `acc`, built from the end (one cons per byte). -/
def sliceList (arr : ByteArray) (j : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | k + 1, acc => if h : j ≤ k ∧ k < arr.size then sliceList arr j k (arr[k] :: acc) else acc

theorem sliceList_eq (arr : ByteArray) (j : Nat) :
    ∀ e acc, j ≤ e → e ≤ arr.size → sliceList arr j e acc = (arr.toList.drop j).take (e - j) ++ acc
  | 0, acc, h1, _ => by
    have : j = 0 := by omega
    subst this; simp [sliceList]
  | k + 1, acc, h1, h2 => by
    unfold sliceList
    by_cases hk : j ≤ k
    · have hc : j ≤ k ∧ k < arr.size := ⟨hk, by omega⟩
      simp only [hc, and_self, ↓reduceDIte]
      rw [sliceList_eq arr j k _ hk (by omega)]
      have : k + 1 - j = (k - j) + 1 := by omega
      rw [this, List.take_add_one, List.getElem?_drop, List.append_assoc]
      have hk' : j + (k - j) = k := by omega
      rw [hk', List.getElem?_eq_getElem (by simp; omega), BA.getElem_toList _ _ (by omega)]
      simp
    · have : j = k + 1 := by omega
      subst this
      have hc : ¬ (k + 1 ≤ k ∧ k < arr.size) := by omega
      simp only [hc, ↓reduceDIte]
      simp

def bytes : BCodec Codec.bytes where
  enc b buf := b.foldl (fun buf x => buf.push x) (encNatB b.length buf)
  dec arr i := do
    let (n, j) ← decNatB arr i
    if j + n ≤ arr.size then some (sliceList arr j (j + n) [], j + n) else none
  enc_ok b buf := by
    have : ∀ (l : Bytes) (buf : ByteArray),
        (l.foldl (fun buf x => buf.push x) buf).toList = buf.toList ++ l := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => intro buf; simp [ih]
    simp [Codec.bytes, this, encNatB_ok]
  dec_ok arr i hi := Agree.bind (nat.dec_ok arr i hi) fun n r hr => by
    dsimp only
    have hd := BA.drop_pos hr
    have hl := hr.length_le
    simp only [BA.length_toList] at hl
    by_cases hn : arr.size - r.length + n ≤ arr.size
    · simp only [hn, ↓reduceIte]
      have ht : (r.take n).length = n := by simp; omega
      simp only [ht, ↓reduceIte]
      rw [sliceList_eq arr _ _ _ (by omega) hn, List.append_nil, hd]
      have : arr.size - r.length + n - (arr.size - r.length) = n := by omega
      rw [this]
      have hpos : arr.size - r.length + n = arr.size - (r.drop n).length := by simp; omega
      rw [hpos]
      exact Agree.pure ((List.drop_suffix n r).trans hr)
    · simp only [hn, ↓reduceIte]
      have ht : ¬ (r.take n).length = n := by simp; omega
      simp only [ht, ↓reduceIte]
      exact Agree.none

def char : BCodec Codec.char := iso nat Char.ofNat Char.toNat Char.ofNat_toNat

def string : BCodec Codec.string :=
  iso (list char) String.ofList String.toList fun _ => String.ofList_toList

end BCodec

end Mochi.Impl
