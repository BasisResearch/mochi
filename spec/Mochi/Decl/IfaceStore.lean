import Mochi.Decl.Stored
import Mochi.Decl.Layer

/-!
# Slice 2: the `@iface` stored encoding

A declaration read has to reach the landing engine, and the engine is
path-level. C25-E solved this for *spans* by storing a read as a read **path**
(`Decl.drEnc`, decoded to footprint keys by `Decl.readKeys`), so
`Generic.landFlags` never changed. This slice does the same for interfaces, and
is the obligation `Reads.EncodingFaithful` names: `Decl.readKeys` recognises
`@decl` and nothing else, so the interface design needs its own encoding and its
own `readKeys_enc`.

**One read is one key, so nothing needs parsing.** A span read decodes to many
keys — two or four per line of the span — which is why `Decl.readKeys` carries
`splitSep` and its lemmas. An interface read is a single `(declaration, hash)`
pair, so its footprint key is its stored path with the tag swapped. That removes
the parser and every obligation that came with it; `readKeysI_ifEnc` below is the
whole of `EncodingFaithful` for this encoding.

Proved here:

* `readKeysI_ifEnc`: a stored interface read decodes to exactly its key.
* `readKeysI_decl`: a stored `@decl` read decodes exactly as before, so C25-E's
  spans and their proofs are untouched.
* `readKeysI_plain`: any other path is its own path key, as today.
* `ifKey_inj`: two interface reads with the same key are the same read — so a
  landing cannot be flagged by a pair it did not read.
-/

namespace Mochi.Decl.IfaceStore

open Mochi.Impl Mochi.Decl

/-- A declaration read: the declaration, and the interface hash the change saw
there. `ord` disambiguates same-named declarations in one file, as `DKey` does. -/
structure IfRead where
  file : Path
  name : List String
  ord : Nat
  hash : String
  deriving DecidableEq, Repr

/-- The footprint key an interface read reads. A landing writes this key when it
changes that declaration's interface to or from that hash.

The tag is `"if"`, not `"i"`. `"i"` would **alias an operation key**:
`Decl.opKeys` files an insert under `tagKey "i" o.id k`, so an interface key with
hash `"7"` and an insert of line 7 in the same file are the same key. That is a
soundness bug — a landing inserting a line would flag a reader of an unrelated
interface, and worse, `pathKey_ne_ifKey` is not enough to rule it out because
both keys are tagged. It surfaced only when slice 3b tried to prove the mixed
path-and-interface case; `opKeys` uses only the single-letter tags `"d"`, `"i"`,
`"u"` and `"v"`, and `pathKey` uses `"p"`, so a two-letter tag cannot collide
with any of them. -/
def ifKey (r : IfRead) : Path :=
  "if" :: r.hash :: toString r.ord :: (r.name ++ "" :: r.file)

/-- The read path an interface read is stored as. Same shape as `ifKey` with the
tag swapped, which is what makes the decoder trivial. -/
def ifEnc (r : IfRead) : Path :=
  "@iface" :: r.hash :: toString r.ord :: (r.name ++ "" :: r.file)

/-- The footprint keys a stored read path reads, extending `Decl.readKeys` with
the interface tag. Every path `Decl.readKeys` already handled is handled exactly
as before. -/
def readKeysI : Path → List Path
  | t :: rest => if t = "@iface" then ["if" :: rest] else Decl.readKeys (t :: rest)
  | [] => Decl.readKeys []

/-- **A stored interface read reads exactly its key.** `Reads.EncodingFaithful`
for this encoding. -/
theorem readKeysI_ifEnc (r : IfRead) : readKeysI (ifEnc r) = [ifKey r] := by
  simp [readKeysI, ifEnc, ifKey]

/-- **A stored `@decl` read decodes exactly as it did before**, so C25-E's spans
and everything proved about them are untouched by this slice. -/
theorem readKeysI_decl {p : Path} (h : p.head? = some "@decl") :
    readKeysI p = Decl.readKeys p := by
  cases p with
  | nil => rfl
  | cons t rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simp [readKeysI, h]

/-- **Any other path is its own path key**, as today. -/
theorem readKeysI_plain {p : Path} (hi : p.head? ≠ some "@iface")
    (hd : p.head? ≠ some "@decl") : readKeysI p = [Decl.pathKey p] := by
  cases p with
  | nil => exact Decl.readKeys_plain hd
  | cons t rest =>
    have ht : t ≠ "@iface" := by
      intro hh; exact hi (by simp [hh])
    simp only [readKeysI, ht, ite_false]
    exact Decl.readKeys_plain hd

/-- **An interface key is never an operation key.** `Decl.opKeys` files
everything under a single-letter tag, so a two-letter tag cannot collide. This
is the lemma the mixed case of slice 3b needs, and the reason `ifKey`'s tag is
`"if"` rather than `"i"`. -/
theorem ifKey_ne_tagKey (r : IfRead) {tg : String} {x : Nat} {k : Path}
    (h : tg = "d" ∨ tg = "i" ∨ tg = "u" ∨ tg = "v") : ifKey r ≠ Decl.tagKey tg x k := by
  intro he
  simp only [ifKey, Decl.tagKey, List.cons.injEq] at he
  rcases h with rfl | rfl | rfl | rfl <;> exact absurd he.1 (by decide)

/-- **An interface key is in no operation key list.** Every member of
`Decl.opKeys` is filed under one of the single-letter tags, so the two-letter
`"if"` cannot be among them. Proved by case analysis on the operation rather
than through `Decl.mem_opKeys`, which gives only `tg ≠ "p"` and so cannot rule
out `"i"`. -/
theorem ifKey_not_mem_opKeys (r : IfRead) (k : Path) (o : Lines.Op) :
    ifKey r ∉ Decl.opKeys k o := by
  have hne : ∀ (tg : String) (x : Nat), tg = "d" ∨ tg = "i" ∨ tg = "u" ∨ tg = "v" →
      ifKey r ≠ Decl.tagKey tg x k := fun tg x h => ifKey_ne_tagKey r h
  unfold Decl.opKeys
  cases hraw : o.raw with
  | del x =>
    simp only [List.mem_singleton]
    exact hne "d" x (Or.inl rfl)
  | ins u v =>
    simp only [List.mem_cons, List.mem_append, not_or]
    refine ⟨hne "i" o.id (Or.inr (Or.inl rfl)), ?_, ?_⟩
    · cases u with
      | atom x => simpa [Decl.anchorKeys] using hne "u" x (Or.inr (Or.inr (Or.inl rfl)))
      | start => simp [Decl.anchorKeys]
      | stop => simp [Decl.anchorKeys]
    · cases v with
      | atom x => simpa [Decl.anchorKeys] using hne "v" x (Or.inr (Or.inr (Or.inr rfl)))
      | start => simp [Decl.anchorKeys]
      | stop => simp [Decl.anchorKeys]

/-- Splitting at an empty component is unambiguous when the left side has none.
The condition is real: `[""] ++ "" :: ["x"]` and `[] ++ "" :: ["", "x"]` are the
same list, so without it the encoding is not injective. A Lean name component is
never empty, which is why this hypothesis is discharged in practice rather than
assumed away. -/
theorem append_sep_inj {a b c d : List String} (ha : "" ∉ a) (hc : "" ∉ c)
    (h : a ++ "" :: b = c ++ "" :: d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      simp only [List.mem_cons, not_or] at hc
      exact absurd h.1 hc.1
  | cons x xs ih =>
    cases c with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      simp only [List.mem_cons, not_or] at ha
      exact absurd h.1.symm ha.1
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      simp only [List.mem_cons, not_or] at ha hc
      obtain ⟨h1, h2⟩ := ih ha.2 hc.2 hrest
      exact ⟨by rw [h1], h2⟩

/-- **An interface read is determined by its key**, so a landing cannot be
flagged through a pair it did not read. Needs non-empty name components, for the
reason `append_sep_inj` gives. -/
theorem ifKey_inj {r r' : IfRead} (hr : "" ∉ r.name) (hr' : "" ∉ r'.name)
    (h : ifKey r = ifKey r') : r = r' := by
  simp only [ifKey, List.cons.injEq, true_and, and_true] at h
  obtain ⟨hh, h2⟩ := h
  obtain ⟨ho, hrest⟩ := h2
  obtain ⟨hn, hf⟩ := append_sep_inj hr hr' hrest
  cases r; cases r'
  simp only [IfRead.mk.injEq]
  exact ⟨hf, hn, Nat.repr_injective ho, hh⟩

-- The key and the stored path differ only in the tag.
#guard readKeysI (ifEnc ⟨["A.lean"], ["A", "f"], 0, "deadbeef"⟩) ==
  [ifKey ⟨["A.lean"], ["A", "f"], 0, "deadbeef"⟩]
-- A plain path is still its path key, and a @decl read still decodes as before.
#guard readKeysI ["B.lean"] == [Decl.pathKey ["B.lean"]]
#guard readKeysI (Decl.drEnc ⟨["f", "7"], 3, 5, [3, 4, 5]⟩) ==
  Decl.rdKeys ⟨["f", "7"], 3, 5, [3, 4, 5]⟩
-- The separator really is ambiguous without the non-empty condition.
#guard (([""] ++ "" :: ["x"]) : List String) == ([] ++ "" :: ["", "x"])

#print axioms readKeysI_ifEnc
#print axioms readKeysI_decl
#print axioms readKeysI_plain
#print axioms ifKey_ne_tagKey
#print axioms ifKey_not_mem_opKeys
#print axioms append_sep_inj
#print axioms ifKey_inj

end Mochi.Decl.IfaceStore
