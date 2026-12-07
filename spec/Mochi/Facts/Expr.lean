import Mochi.Impl.Hash
import Lean.Expr

/-!
# Elaborated expressions as bytes

C17 reads facts straight from Lean's `Environment`, so a declaration's
statement is an elaborated `Lean.Expr`. This file is how such an expression
becomes bytes, and therefore what its *statement hash* means.

* `norm` is the statement up to irrelevant detail: `mdata` annotations are
  dropped and binder names are erased. Binder *info* is kept, because
  `{x : α} → p x` and `(x : α) → p x` are different statements to a caller.
* `eFlat` writes an expression as a preorder list of `EData` tokens, one per
  node, with no token for `mdata`. `eParse` reads it back: `eParse_flat`,
  `eFlat (norm e) = eFlat e` and `norm_norm` give `eFlat_inj`: two
  expressions with the same tokens have the same `norm`.
* `exprBytes` is the tokens through `Codec` (`Impl/Codec.lean`), so it is
  injective on token lists, and `stmtHash` is `objHash` (the proved SHA-256)
  of those bytes. Hence `stmtHash_inj`: statements with the same hash are the
  same statement, unless SHA-256 collides.
* `exprConsts` is the constants an expression mentions, specified by the
  inductive `ConstIn` (`mem_exprConsts`). That is the edge relation the
  dependency and axiom closures walk (`Facts/Graph.lean`).

Everything here is a pure function of the `Expr`; the only trusted step is
the shell reporting the `Expr` the elaborator produced (`docs/TCB.md`).
-/

namespace Mochi.Facts

open Mochi.Impl
open Lean (Name Level Expr Literal BinderInfo)

/-! ## Names -/

/-- One component of a `Name`: a string or a numeral. -/
structure NPart where
  isStr : Bool
  s : String
  k : Nat
  deriving DecidableEq, Repr, Inhabited

def npartCodec : Codec NPart :=
  Codec.iso (Codec.prod Codec.bool (Codec.prod Codec.string Codec.nat))
    (fun x => ⟨x.1, x.2.1, x.2.2⟩) (fun p => (p.isStr, p.s, p.k)) (fun _ => rfl)

/-- A name's components, outermost first. -/
def nameParts : Name → List NPart
  | .anonymous => []
  | .str p s => nameParts p ++ [⟨true, s, 0⟩]
  | .num p k => nameParts p ++ [⟨false, "", k⟩]

def ofParts (ps : List NPart) : Name :=
  ps.foldl (fun n p => if p.isStr then n.str p.s else n.num p.k) .anonymous

theorem ofParts_nameParts (n : Name) : ofParts (nameParts n) = n := by
  induction n with
  | anonymous => rfl
  | str p s ih => simp only [nameParts, ofParts, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at *; rw [ih]; rfl
  | num p k ih => simp only [nameParts, ofParts, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at *; rw [ih]; rfl

def nameCodec : Codec Name :=
  Codec.iso (Codec.list npartCodec) ofParts nameParts ofParts_nameParts

/-! ## Universe levels -/

/-- A token of a flattened `Level`: `tag` says which constructor, `name` is
the parameter or metavariable name. -/
structure LTok where
  tag : Nat
  name : Name
  deriving DecidableEq, Repr, Inhabited

def ltokCodec : Codec LTok :=
  Codec.iso (Codec.prod Codec.nat nameCodec) (fun x => ⟨x.1, x.2⟩)
    (fun t => (t.tag, t.name)) (fun _ => rfl)

/-- A level as a preorder token list, one token per node. -/
def lFlat : Level → List LTok
  | .zero => [⟨0, .anonymous⟩]
  | .succ u => ⟨1, .anonymous⟩ :: lFlat u
  | .max u v => ⟨2, .anonymous⟩ :: (lFlat u ++ lFlat v)
  | .imax u v => ⟨3, .anonymous⟩ :: (lFlat u ++ lFlat v)
  | .param n => [⟨4, n⟩]
  | .mvar m => [⟨5, m.name⟩]

/-- Read one level off the front of a token list. `fuel` bounds the recursion;
`lParse_flat` runs it with the list's own length, which is always enough. -/
def lParse : Nat → List LTok → Option (Level × List LTok)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, t :: r =>
    match t.tag with
    | 0 => some (.zero, r)
    | 1 => (lParse f r).map fun x => (.succ x.1, x.2)
    | 2 => (lParse f r).bind fun x => (lParse f x.2).map fun y => (.max x.1 y.1, y.2)
    | 3 => (lParse f r).bind fun x => (lParse f x.2).map fun y => (.imax x.1 y.1, y.2)
    | 4 => some (.param t.name, r)
    | 5 => some (.mvar ⟨t.name⟩, r)
    | _ => none

theorem lParse_flat (u : Level) : ∀ (f : Nat), (lFlat u).length ≤ f → ∀ rest,
    lParse f (lFlat u ++ rest) = some (u, rest) := by
  induction u with
  | zero => intro f hf rest; cases f with
    | zero => simp [lFlat] at hf
    | succ f => simp [lFlat, lParse]
  | succ v ih => intro f hf rest; cases f with
    | zero => simp [lFlat] at hf
    | succ f =>
      simp only [lFlat, List.length_cons] at hf
      simp [lFlat, lParse, ih f (by omega)]
  | max v w ihv ihw => intro f hf rest; cases f with
    | zero => simp [lFlat] at hf
    | succ f =>
      simp only [lFlat, List.length_cons, List.length_append] at hf
      simp [lFlat, lParse, List.append_assoc, ihv f (by omega), ihw f (by omega)]
  | imax v w ihv ihw => intro f hf rest; cases f with
    | zero => simp [lFlat] at hf
    | succ f =>
      simp only [lFlat, List.length_cons, List.length_append] at hf
      simp [lFlat, lParse, List.append_assoc, ihv f (by omega), ihw f (by omega)]
  | param n => intro f hf rest; cases f with
    | zero => simp [lFlat] at hf
    | succ f => simp [lFlat, lParse]
  | mvar m => intro f hf rest; cases f with
    | zero => simp [lFlat] at hf
    | succ f => simp [lFlat, lParse]

/-- Levels round-trip, so `lFlat` is injective. -/
def lDec (ts : List LTok) : Level := ((lParse ts.length ts).map Prod.fst).getD .zero

theorem lDec_lFlat (u : Level) : lDec (lFlat u) = u := by
  unfold lDec
  rw [show lFlat u = lFlat u ++ [] from (List.append_nil _).symm, lParse_flat u _ (by simp) []]
  rfl

def levelCodec : Codec Level := Codec.iso (Codec.list ltokCodec) lDec lFlat lDec_lFlat

/-! ## Expressions -/

/-- A token of a flattened `Expr`. `tag` says which constructor; `idx` carries
a de Bruijn index, a binder info, a projection index or a numeric literal;
`name` a constant, free variable, metavariable or projection type name;
`levels` a sort's level or a constant's levels; `str` a string literal. -/
structure EData where
  tag : Nat
  idx : Nat := 0
  name : Name := .anonymous
  levels : List Level := []
  str : String := ""
  /-- A `let`'s `nonDep` flag. -/
  nd : Bool := false
  deriving Repr, Inhabited

def edataCodec : Codec EData :=
  Codec.iso
    (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod nameCodec
      (Codec.prod (Codec.list levelCodec) (Codec.prod Codec.string Codec.bool)))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩)
    (fun d => (d.tag, d.idx, d.name, d.levels, d.str, d.nd)) (fun _ => rfl)

def biNat : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

def natBi (n : Nat) : BinderInfo :=
  if n = 1 then .implicit else if n = 2 then .strictImplicit
  else if n = 3 then .instImplicit else .default

theorem natBi_biNat (bi : BinderInfo) : natBi (biNat bi) = bi := by cases bi <;> rfl

/-- The statement an expression *is*: `mdata` dropped, binder names erased. -/
def norm : Expr → Expr
  | .app f a => .app (norm f) (norm a)
  | .lam _ t b bi => .lam .anonymous (norm t) (norm b) bi
  | .forallE _ t b bi => .forallE .anonymous (norm t) (norm b) bi
  | .letE _ t v b nd => .letE .anonymous (norm t) (norm v) (norm b) nd
  | .mdata _ e => norm e
  | .proj n i e => .proj n i (norm e)
  | e => e

/-- An expression as a preorder token list: one token per node, none for
`mdata`, and no binder names. -/
def eFlat : Expr → List EData
  | .bvar i => [⟨0, i, .anonymous, [], "", false⟩]
  | .fvar id => [⟨1, 0, id.name, [], "", false⟩]
  | .mvar id => [⟨2, 0, id.name, [], "", false⟩]
  | .sort u => [⟨3, 0, .anonymous, [u], "", false⟩]
  | .const n us => [⟨4, 0, n, us, "", false⟩]
  | .app f a => ⟨5, 0, .anonymous, [], "", false⟩ :: (eFlat f ++ eFlat a)
  | .lam _ t b bi => ⟨6, biNat bi, .anonymous, [], "", false⟩ :: (eFlat t ++ eFlat b)
  | .forallE _ t b bi => ⟨7, biNat bi, .anonymous, [], "", false⟩ :: (eFlat t ++ eFlat b)
  | .letE _ t v b nd => ⟨8, 0, .anonymous, [], "", nd⟩ :: (eFlat t ++ eFlat v ++ eFlat b)
  | .lit (.natVal k) => [⟨9, k, .anonymous, [], "", false⟩]
  | .lit (.strVal s) => [⟨10, 0, .anonymous, [], s, false⟩]
  | .mdata _ e => eFlat e
  | .proj n i e => ⟨11, i, n, [], "", false⟩ :: eFlat e

/-- Read one expression off the front of a token list. -/
def eParse : Nat → List EData → Option (Expr × List EData)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, d :: r =>
    match d.tag with
    | 0 => some (.bvar d.idx, r)
    | 1 => some (.fvar ⟨d.name⟩, r)
    | 2 => some (.mvar ⟨d.name⟩, r)
    | 3 => some (.sort (d.levels.head?.getD .zero), r)
    | 4 => some (.const d.name d.levels, r)
    | 5 => (eParse f r).bind fun x => (eParse f x.2).map fun y => (.app x.1 y.1, y.2)
    | 6 => (eParse f r).bind fun x => (eParse f x.2).map fun y =>
        (.lam .anonymous x.1 y.1 (natBi d.idx), y.2)
    | 7 => (eParse f r).bind fun x => (eParse f x.2).map fun y =>
        (.forallE .anonymous x.1 y.1 (natBi d.idx), y.2)
    | 8 => (eParse f r).bind fun x => (eParse f x.2).bind fun y => (eParse f y.2).map fun z =>
        (.letE .anonymous x.1 y.1 z.1 d.nd, z.2)
    | 9 => some (.lit (.natVal d.idx), r)
    | 10 => some (.lit (.strVal d.str), r)
    | 11 => (eParse f r).map fun x => (.proj d.name d.idx x.1, x.2)
    | _ => none

theorem eParse_flat (e : Expr) : ∀ (f : Nat), (eFlat e).length ≤ f → ∀ rest,
    eParse f (eFlat e ++ rest) = some (norm e, rest) := by
  induction e with
  | bvar i => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f => simp [eFlat, eParse, norm]
  | fvar id => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f => simp [eFlat, eParse, norm]
  | mvar id => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f => simp [eFlat, eParse, norm]
  | sort u => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f => simp [eFlat, eParse, norm]
  | const n us => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f => simp [eFlat, eParse, norm]
  | app a b iha ihb => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f =>
      simp only [eFlat, List.length_cons, List.length_append] at hf
      simp [eFlat, norm, eParse, List.append_assoc, iha f (by omega), ihb f (by omega)]
  | lam n t b bi iht ihb => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f =>
      simp only [eFlat, List.length_cons, List.length_append] at hf
      simp [eFlat, norm, eParse, List.append_assoc, iht f (by omega), ihb f (by omega),
        natBi_biNat]
  | forallE n t b bi iht ihb => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f =>
      simp only [eFlat, List.length_cons, List.length_append] at hf
      simp [eFlat, norm, eParse, List.append_assoc, iht f (by omega), ihb f (by omega),
        natBi_biNat]
  | letE n t v b nd iht ihv ihb => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f =>
      simp only [eFlat, List.length_cons, List.length_append] at hf
      simp [eFlat, norm, eParse, List.append_assoc, iht f (by omega), ihv f (by omega),
        ihb f (by omega)]
  | lit l => intro f hf rest; cases f with
    | zero => cases l <;> simp [eFlat] at hf
    | succ f => cases l <;> simp [eFlat, eParse, norm]
  | mdata d e ih =>
    intro f hf rest
    simp only [eFlat] at hf
    simp only [eFlat, norm, ih f hf rest]
  | proj s i e ih => intro f hf rest; cases f with
    | zero => simp [eFlat] at hf
    | succ f =>
      simp only [eFlat, List.length_cons] at hf
      simp [eFlat, norm, eParse, ih f (by omega)]

theorem norm_norm (e : Expr) : norm (norm e) = norm e := by
  induction e with
  | app a b iha ihb => simp [norm, iha, ihb]
  | lam n t b bi iht ihb => simp [norm, iht, ihb]
  | forallE n t b bi iht ihb => simp [norm, iht, ihb]
  | letE n t v b nd iht ihv ihb => simp [norm, iht, ihv, ihb]
  | mdata d e ih => simp [norm, ih]
  | proj s i e ih => simp [norm, ih]
  | _ => rfl

/-- Two expressions with the same tokens are the same statement. -/
theorem eFlat_inj {a b : Expr} (h : eFlat a = eFlat b) : norm a = norm b := by
  have ha := eParse_flat a (eFlat a).length (Nat.le_refl _) []
  have hb := eParse_flat b (eFlat b).length (Nat.le_refl _) []
  rw [List.append_nil] at ha hb
  rw [h] at ha
  rw [hb] at ha
  exact ((Prod.mk.injEq .. ▸ Option.some.inj ha).1).symm

/-! ## Bytes and hashes -/

/-- `eFlat` with an accumulator. Lean's terms are long left-nested
application spines, on which `eFlat`'s `++` is quadratic; this is the same
list (`eFlatA_eq`). -/
def eFlatA : Expr → List EData → List EData
  | .bvar i, acc => ⟨0, i, .anonymous, [], "", false⟩ :: acc
  | .fvar id, acc => ⟨1, 0, id.name, [], "", false⟩ :: acc
  | .mvar id, acc => ⟨2, 0, id.name, [], "", false⟩ :: acc
  | .sort u, acc => ⟨3, 0, .anonymous, [u], "", false⟩ :: acc
  | .const n us, acc => ⟨4, 0, n, us, "", false⟩ :: acc
  | .app f a, acc => ⟨5, 0, .anonymous, [], "", false⟩ :: eFlatA f (eFlatA a acc)
  | .lam _ t b bi, acc => ⟨6, biNat bi, .anonymous, [], "", false⟩ :: eFlatA t (eFlatA b acc)
  | .forallE _ t b bi, acc =>
      ⟨7, biNat bi, .anonymous, [], "", false⟩ :: eFlatA t (eFlatA b acc)
  | .letE _ t v b nd, acc =>
      ⟨8, 0, .anonymous, [], "", nd⟩ :: eFlatA t (eFlatA v (eFlatA b acc))
  | .lit (.natVal k), acc => ⟨9, k, .anonymous, [], "", false⟩ :: acc
  | .lit (.strVal s), acc => ⟨10, 0, .anonymous, [], s, false⟩ :: acc
  | .mdata _ e, acc => eFlatA e acc
  | .proj n i e, acc => ⟨11, i, n, [], "", false⟩ :: eFlatA e acc

theorem eFlatA_eq : ∀ (e : Expr) (acc : List EData), eFlatA e acc = eFlat e ++ acc
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .mvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, acc => by
      simp only [eFlatA, eFlat, eFlatA_eq f, eFlatA_eq a, List.cons_append, List.append_assoc]
  | .lam _ t b _, acc => by
      simp only [eFlatA, eFlat, eFlatA_eq t, eFlatA_eq b, List.cons_append, List.append_assoc]
  | .forallE _ t b _, acc => by
      simp only [eFlatA, eFlat, eFlatA_eq t, eFlatA_eq b, List.cons_append, List.append_assoc]
  | .letE _ t v b _, acc => by
      simp only [eFlatA, eFlat, eFlatA_eq t, eFlatA_eq v, eFlatA_eq b, List.cons_append,
        List.append_assoc]
  | .lit (.natVal _), _ => rfl
  | .lit (.strVal _), _ => rfl
  | .mdata _ e, acc => by simp only [eFlatA, eFlat, eFlatA_eq e]
  | .proj _ _ e, acc => by simp only [eFlatA, eFlat, eFlatA_eq e, List.cons_append]

/-- An expression's canonical bytes: its tokens through `Codec`. -/
def exprBytes (e : Expr) : Bytes := (Codec.list edataCodec).enc (eFlatA e [])

theorem exprBytes_eq (e : Expr) : exprBytes e = (Codec.list edataCodec).enc (eFlat e) := by
  rw [exprBytes, eFlatA_eq, List.append_nil]

theorem exprBytes_inj {a b : Expr} (h : exprBytes a = exprBytes b) : norm a = norm b := by
  rw [exprBytes_eq, exprBytes_eq] at h
  exact eFlat_inj (Codec.enc_inj _ h)

/-- A declaration's statement hash: the proved SHA-256 of its bytes. -/
def exprHash (e : Expr) : Bytes := objHash (exprBytes e)

/-- Equal statement hashes mean the same statement, unless SHA-256 collides. -/
theorem exprHash_inj {a b : Expr} (hcol : ∀ x y : Bytes, objHash x = objHash y → x = y)
    (h : exprHash a = exprHash b) : norm a = norm b :=
  exprBytes_inj (hcol _ _ h)

/-! ## The constants an expression mentions -/

/-- `n` occurs as a constant in `e`. `mdata` is read through, as in `norm`;
levels carry no constants; and a projection's structure name does not count,
because Lean's `Expr.getUsedConstants` does not count it and the axiom
closure must be Lean's (`FactsCheck.lean`, `factscheck axioms`). It is
reachable anyway, through the projection function's type. -/
inductive ConstIn (n : Name) : Expr → Prop
  | const (us : List Level) : ConstIn n (.const n us)
  | app_fn {f a : Expr} : ConstIn n f → ConstIn n (.app f a)
  | app_arg {f a : Expr} : ConstIn n a → ConstIn n (.app f a)
  | lam_type {b : Name} {t e : Expr} {bi : BinderInfo} : ConstIn n t → ConstIn n (.lam b t e bi)
  | lam_body {b : Name} {t e : Expr} {bi : BinderInfo} : ConstIn n e → ConstIn n (.lam b t e bi)
  | all_type {b : Name} {t e : Expr} {bi : BinderInfo} : ConstIn n t → ConstIn n (.forallE b t e bi)
  | all_body {b : Name} {t e : Expr} {bi : BinderInfo} : ConstIn n e → ConstIn n (.forallE b t e bi)
  | let_type {b : Name} {t v e : Expr} {nd : Bool} : ConstIn n t → ConstIn n (.letE b t v e nd)
  | let_value {b : Name} {t v e : Expr} {nd : Bool} : ConstIn n v → ConstIn n (.letE b t v e nd)
  | let_body {b : Name} {t v e : Expr} {nd : Bool} : ConstIn n e → ConstIn n (.letE b t v e nd)
  | mdata {d : Lean.MData} {e : Expr} : ConstIn n e → ConstIn n (.mdata d e)
  | proj {s : Name} {i : Nat} {e : Expr} : ConstIn n e → ConstIn n (.proj s i e)

/-- The constants an expression mentions, in order, with duplicates. -/
def exprConsts : Expr → List Name
  | .const n _ => [n]
  | .app f a => exprConsts f ++ exprConsts a
  | .lam _ t b _ => exprConsts t ++ exprConsts b
  | .forallE _ t b _ => exprConsts t ++ exprConsts b
  | .letE _ t v b _ => exprConsts t ++ exprConsts v ++ exprConsts b
  | .mdata _ e => exprConsts e
  | .proj _ _ e => exprConsts e
  | _ => []

/-- `exprConsts` with an accumulator, for the same reason as `eFlatA`. -/
def constsAux : Expr → List Name → List Name
  | .const n _, acc => n :: acc
  | .app f a, acc => constsAux f (constsAux a acc)
  | .lam _ t b _, acc => constsAux t (constsAux b acc)
  | .forallE _ t b _, acc => constsAux t (constsAux b acc)
  | .letE _ t v b _, acc => constsAux t (constsAux v (constsAux b acc))
  | .mdata _ e, acc => constsAux e acc
  | .proj _ _ e, acc => constsAux e acc
  | _, acc => acc

theorem constsAux_eq : ∀ (e : Expr) (acc : List Name), constsAux e acc = exprConsts e ++ acc
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .mvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, acc => by
      simp only [constsAux, exprConsts, constsAux_eq f, constsAux_eq a, List.append_assoc]
  | .lam _ t b _, acc => by
      simp only [constsAux, exprConsts, constsAux_eq t, constsAux_eq b, List.append_assoc]
  | .forallE _ t b _, acc => by
      simp only [constsAux, exprConsts, constsAux_eq t, constsAux_eq b, List.append_assoc]
  | .letE _ t v b _, acc => by
      simp only [constsAux, exprConsts, constsAux_eq t, constsAux_eq v, constsAux_eq b,
        List.append_assoc]
  | .lit _, _ => by cases ‹Literal› <;> rfl
  | .mdata _ e, acc => by simp only [constsAux, exprConsts, constsAux_eq e]
  | .proj _ _ e, acc => by simp only [constsAux, exprConsts, constsAux_eq e]

/-- The constants an expression mentions, computed in linear time. -/
def constsOf (e : Expr) : List Name := constsAux e []

theorem constsOf_eq (e : Expr) : constsOf e = exprConsts e := by
  rw [constsOf, constsAux_eq, List.append_nil]

theorem mem_exprConsts {n : Name} {e : Expr} : n ∈ exprConsts e ↔ ConstIn n e := by
  induction e with
  | const m us =>
    simp only [exprConsts, List.mem_singleton]
    exact ⟨fun h => h ▸ .const us, fun h => by cases h; rfl⟩
  | app f a ihf iha =>
    simp only [exprConsts, List.mem_append, ihf, iha]
    exact ⟨fun h => h.elim .app_fn .app_arg, fun h => by cases h with
      | app_fn h => exact Or.inl h
      | app_arg h => exact Or.inr h⟩
  | lam b t e bi iht ihe =>
    simp only [exprConsts, List.mem_append, iht, ihe]
    exact ⟨fun h => h.elim .lam_type .lam_body, fun h => by cases h with
      | lam_type h => exact Or.inl h
      | lam_body h => exact Or.inr h⟩
  | forallE b t e bi iht ihe =>
    simp only [exprConsts, List.mem_append, iht, ihe]
    exact ⟨fun h => h.elim .all_type .all_body, fun h => by cases h with
      | all_type h => exact Or.inl h
      | all_body h => exact Or.inr h⟩
  | letE b t v e nd iht ihv ihe =>
    simp only [exprConsts, List.mem_append, iht, ihv, ihe]
    constructor
    · rintro ((h | h) | h)
      · exact .let_type h
      · exact .let_value h
      · exact .let_body h
    · intro h; cases h with
      | let_type h => exact Or.inl (Or.inl h)
      | let_value h => exact Or.inl (Or.inr h)
      | let_body h => exact Or.inr h
  | mdata d e ih =>
    simp only [exprConsts, ih]
    exact ⟨.mdata, fun h => by cases h with | mdata h => exact h⟩
  | proj s i e ih =>
    simp only [exprConsts, ih]
    exact ⟨.proj, fun h => by cases h with | proj h => exact h⟩
  | bvar i => simp only [exprConsts, List.not_mem_nil]; exact ⟨fun h => h.elim, fun h => by cases h⟩
  | fvar id => simp only [exprConsts, List.not_mem_nil]; exact ⟨fun h => h.elim, fun h => by cases h⟩
  | mvar id => simp only [exprConsts, List.not_mem_nil]; exact ⟨fun h => h.elim, fun h => by cases h⟩
  | sort u => simp only [exprConsts, List.not_mem_nil]; exact ⟨fun h => h.elim, fun h => by cases h⟩
  | lit l => cases l <;>
      (simp only [exprConsts, List.not_mem_nil]; exact ⟨fun h => h.elim, fun h => by cases h⟩)

end Mochi.Facts
