import Mochi.Fields.Main
import Mochi.Forge.Json

/-!
# The two typed files: `lean-toolchain` and `lake-manifest.json`

The field documents (`Mochi/Fields/Basic.lean`) of the two files Lake keeps,
so that a toolchain bump or a dependency change is one structured change
(C15c, `docs/proof-plan-fields.md` L1–L3).

* **`lean-toolchain`** is one field, `["toolchain"]`, holding its single
  non-empty line (`leanprover/lean4:v4.34.1`). Stated on the file's *lines*,
  which is how the store already holds a file, so no `String.trim` reasoning
  is needed: `toolchainLines` and `toolchainFields` invert each other
  (`toolchain_roundtrip`, `toolchain_fields_lines`).
* **`lake-manifest.json`** flattens to `["version"]`, `["packagesDir"]`,
  `["name"]`, `["lakeDir"]` … and `["packages", <name>, <attr>]` per package.
  Keying a package by its `name` rather than by its position in the `packages`
  array is what makes concurrent dependency edits independent: reordering the
  array is not a change, and adding a dependency is adding fields under a
  fresh key.

A field value is a scalar's canonical JSON text (`"abc"`, `null`, `false`,
`12`), so `scalarVal`/`valScalar` invert each other by the forge's
`parse_enc`. `Manifest` is the parsed shape, `manifestOf` reads it and
`printManifest` writes it, and `manifest_roundtrip` is the statement the merge
needs: what a manifest prints to parses back to the same manifest, hence the
same fields. Reformatting and reordering the `packages` array therefore do not
change the fields.

Theorems here mention `String.toList`, which reaches `Classical.choice` in
core (as `Git/Hash/Sha256/Hex.lean` records); the fields theorems are already
at `[propext, Classical.choice, Quot.sound]`, so the ceiling is unchanged.
-/

namespace Mochi.Fields.Lake

open Mochi.Forge.Json

/-! ## `lean-toolchain` -/

def toolchainKey : Key := ["toolchain"]

/-- The toolchain field of a file's lines: its first non-empty line. -/
def toolchainFields (lines : List String) : List (Key × Val) :=
  match lines.filter (fun l => !l.isEmpty) with
  | [] => []
  | l :: _ => [(toolchainKey, l)]

/-- The lines of a `lean-toolchain` holding `v` (with its trailing newline,
which `splitLines` reads as a final empty line). -/
def toolchainLines (v : Val) : List String := [v, ""]

theorem toolchain_roundtrip {v : Val} (h : v.isEmpty = false) :
    toolchainFields (toolchainLines v) = [(toolchainKey, v)] := by
  unfold toolchainFields toolchainLines
  rw [List.filter_cons, List.filter_cons, List.filter_nil]
  simp [h]

/-- Printing the toolchain field of a document, if it has one. -/
def printToolchain (d : Doc) : Option (List String) := (d toolchainKey).map toolchainLines

/-- What a `lean-toolchain` denotes: one field. -/
theorem toolchain_fields_lines {lines : List String} {v : Val}
    (h : toolchainFields lines = [(toolchainKey, v)]) : v ∈ lines ∧ v.isEmpty = false := by
  unfold toolchainFields at h
  cases hf : lines.filter (fun l => !l.isEmpty) with
  | nil => rw [hf] at h; exact absurd h (by simp)
  | cons l r =>
    rw [hf] at h
    have hl : l = v := by
      have := List.cons.inj h
      exact (Prod.mk.inj this.1).2
    have hm : l ∈ lines.filter (fun l => !l.isEmpty) := by rw [hf]; exact List.mem_cons_self ..
    rw [List.mem_filter] at hm
    refine ⟨hl ▸ hm.1, ?_⟩
    rw [← hl]
    simpa using hm.2

/-! ## Scalars -/

/-- A scalar's canonical text; `none` for a composite. -/
def scalarVal (j : J) : Option Val :=
  match j with
  | .arr _ => none
  | .obj _ => none
  | _ => some (String.ofList j.enc)

def valScalar (v : Val) : Option J := parse v.toList

theorem valScalar_ofList (j : J) : valScalar (String.ofList j.enc) = some j := by
  unfold valScalar
  rw [String.toList_ofList]
  exact parse_enc j

theorem valScalar_scalarVal {j : J} {v : Val} (h : scalarVal j = some v) :
    valScalar v = some j := by
  cases j with
  | null => simp only [scalarVal, Option.some.injEq] at h; subst h; exact valScalar_ofList _
  | bool b => simp only [scalarVal, Option.some.injEq] at h; subst h; exact valScalar_ofList _
  | num n => simp only [scalarVal, Option.some.injEq] at h; subst h; exact valScalar_ofList _
  | str s => simp only [scalarVal, Option.some.injEq] at h; subst h; exact valScalar_ofList _
  | arr xs => simp [scalarVal] at h
  | obj kvs => simp [scalarVal] at h

/-- A value that is some scalar's canonical text. Parsed values always are. -/
def Canon (v : Val) : Prop := ∃ j, valScalar v = some j ∧ scalarVal j = some v

theorem canon_of_scalarVal {j : J} {v : Val} (h : scalarVal j = some v) : Canon v :=
  ⟨j, valScalar_scalarVal h, h⟩

/-! ## Lists of named scalars

Explicit recursions rather than `mapM`, so the round trips are plain
inductions. -/

def valsOf : List (String × Val) → Option (List (String × J))
  | [] => some []
  | (a, v) :: l => match valScalar v, valsOf l with
    | some j, some r => some ((a, j) :: r)
    | _, _ => none

def scalarsOf : List (String × J) → Option (List (String × Val))
  | [] => some []
  | (a, j) :: l => match scalarVal j, scalarsOf l with
    | some v, some r => some ((a, v) :: r)
    | _, _ => none

theorem valsOf_keys : ∀ {l : List (String × Val)} {js : List (String × J)},
    valsOf l = some js → js.map (·.1) = l.map (·.1)
  | [], js, h => by rw [valsOf, Option.some.injEq] at h; rw [← h]; rfl
  | (a, v) :: l, js, h => by
    unfold valsOf at h
    cases hv : valScalar v with
    | none => rw [hv] at h; exact absurd h (by simp)
    | some j =>
      cases hr : valsOf l with
      | none => rw [hv, hr] at h; exact absurd h (by simp)
      | some r =>
        rw [hv, hr, Option.some.injEq] at h
        rw [← h, List.map_cons, List.map_cons, valsOf_keys hr]

theorem valsOf_lookup : ∀ {l : List (String × Val)} {js : List (String × J)},
    valsOf l = some js → ∀ (a : String) (v : Val) (j : J), l.lookup a = some v →
    valScalar v = some j → js.lookup a = some j
  | [], js, h => by rw [valsOf, Option.some.injEq] at h; intro a v j hl; simp at hl
  | (b, w) :: l, js, h => by
    unfold valsOf at h
    cases hw : valScalar w with
    | none => rw [hw] at h; exact absurd h (by simp)
    | some jw =>
      cases hr : valsOf l with
      | none => rw [hw, hr] at h; exact absurd h (by simp)
      | some r =>
        rw [hw, hr, Option.some.injEq] at h
        intro a v j hl hv
        rw [← h, List.lookup_cons]
        rw [List.lookup_cons] at hl
        cases hab : a == b with
        | true =>
          simp only [hab] at hl
          have hwv : w = v := Option.some.inj hl
          rw [hwv] at hw
          exact hw.symm.trans hv
        | false =>
          simp only [hab] at hl
          exact valsOf_lookup hr a v j hl hv

/-- Values go to scalars and back, on a list of canonical values. -/
theorem scalarsOf_valsOf : ∀ (l : List (String × Val)), (∀ e ∈ l, Canon e.2) →
    ∃ js, valsOf l = some js ∧ scalarsOf js = some l
  | [], _ => ⟨[], rfl, rfl⟩
  | (a, v) :: l, h => by
    obtain ⟨j, hv, hs⟩ := h (a, v) (List.mem_cons_self ..)
    obtain ⟨js, h1, h2⟩ := scalarsOf_valsOf l (fun e he => h e (List.mem_cons_of_mem _ he))
    exact ⟨(a, j) :: js, by simp [valsOf, hv, h1], by simp [scalarsOf, hs, h2]⟩

/-- Everything a parse produces is canonical. -/
theorem scalarsOf_canon : ∀ {js : List (String × J)} {l : List (String × Val)},
    scalarsOf js = some l → ∀ e ∈ l, Canon e.2
  | [], l, h => by
    rw [scalarsOf, Option.some.injEq] at h
    rw [← h]; intro e he; exact absurd he List.not_mem_nil
  | (a, j) :: js, l, h => by
    unfold scalarsOf at h
    cases hj : scalarVal j with
    | none => rw [hj] at h; exact absurd h (by simp)
    | some v =>
      cases hr : scalarsOf js with
      | none => rw [hj, hr] at h; exact absurd h (by simp)
      | some r =>
        rw [hj, hr, Option.some.injEq] at h
        rw [← h]
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact canon_of_scalarVal hj
        · exact scalarsOf_canon hr e he

/-! ## `lake-manifest.json` -/

/-- A manifest: the top-level scalar fields, and the packages by name. -/
structure Manifest where
  top : List (String × Val)
  pkgs : List (String × List (String × Val))
  deriving Repr, DecidableEq, Inhabited

/-- The fields of a manifest: `["x"]` per top-level entry, and
`["packages", name, attr]` per package attribute. -/
def Manifest.fields (m : Manifest) : List (Key × Val) :=
  m.top.map (fun e => ([e.1], e.2)) ++
    m.pkgs.flatMap fun p => p.2.map fun e => (["packages", p.1, e.1], e.2)

def pkgOf (j : J) : Option (String × List (String × Val)) :=
  match j with
  | .obj kvs =>
    match kvs.lookup "name", scalarsOf kvs with
    | some (.str nm), some as => some (nm, as)
    | _, _ => none
  | _ => none

def pkgListOf : List J → Option (List (String × List (String × Val)))
  | [] => some []
  | x :: xs => match pkgOf x, pkgListOf xs with
    | some p, some r => some (p :: r)
    | _, _ => none

def pkgsOf : Option J → Option (List (String × List (String × Val)))
  | none => some []
  | some (.arr xs) => pkgListOf xs
  | some _ => none

/-- Read a manifest off a JSON object. -/
def ofJson (j : J) : Option Manifest :=
  match j with
  | .obj kvs =>
    match scalarsOf (kvs.filter fun e => e.1 != "packages"), pkgsOf (kvs.lookup "packages") with
    | some top, some pkgs => some ⟨top, pkgs⟩
    | _, _ => none
  | _ => none

def pkgsJson : List (String × List (String × Val)) → Option (List J)
  | [] => some []
  | p :: l => match valsOf p.2, pkgsJson l with
    | some kvs, some r => some (J.obj kvs :: r)
    | _, _ => none

/-- Write a manifest back as JSON: the top-level entries, then `packages`. -/
def toJson (m : Manifest) : Option J :=
  match valsOf m.top, pkgsJson m.pkgs with
  | some top, some pkgs => some (.obj (top ++ [("packages", .arr pkgs)]))
  | _, _ => none

/-- The manifest of a file's bytes, as characters. -/
def manifestOf (cs : List Char) : Option Manifest := (parse cs).bind ofJson

/-- The characters a manifest prints to. -/
def printManifest (m : Manifest) : Option (List Char) := (toJson m).map J.enc

/-- What a manifest a parse produced satisfies: every value canonical, no
top-level entry called `packages` (the array holds those), and every package's
`name` attribute matching the key it is filed under. -/
structure Manifest.WF (m : Manifest) : Prop where
  top_canon : ∀ e ∈ m.top, Canon e.2
  top_no_packages : ∀ e ∈ m.top, e.1 ≠ "packages"
  pkg_canon : ∀ p ∈ m.pkgs, ∀ e ∈ p.2, Canon e.2
  pkg_name : ∀ p ∈ m.pkgs, p.2.lookup "name" = some (String.ofList (J.enc (.str p.1)))

/-! ## Reading the whitespace Lake writes

`Forge.Json.parse` reads exactly what `J.enc` writes: no whitespace. Lake
writes `lake-manifest.json` pretty-printed, so reading it needs one more step,
and it is untrusted-but-checked, as the line diff keeps `lcsPairs` untrusted
and checks it with `validPairs`:

* `minify` strips whitespace outside string literals. Nothing is proved about
  it; it only proposes a candidate.
* `WsEq .out a b` says `b` **is** `a` with whitespace inserted at positions
  outside string literals: that is the whole meaning of "insignificant
  whitespace", and it is five constructors to read.
* `wsEqF` decides it and `wsEqF_sound` is the obligation.
* `manifestOfFile` returns a manifest only with that certificate
  (`manifestOfFile_wsEq`), so a `minify` bug can only make the typed layer
  decline — never merge a value the file does not hold. -/

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- Untrusted: strip whitespace outside string literals. `ins` is true inside
a literal, where every character is kept. -/
def strip : Bool → List Char → List Char
  | true, '\\' :: c :: cs => '\\' :: c :: strip true cs
  | true, '"' :: cs => '"' :: strip false cs
  | true, c :: cs => c :: strip true cs
  | false, '"' :: cs => '"' :: strip true cs
  | false, c :: cs => if isWs c then strip false cs else c :: strip false cs
  | _, [] => []

def minify (cs : List Char) : List Char := strip false cs

/-- Where a character sits while the file is being matched against the
canonical encoding. -/
inductive Mode where
  /-- Outside a string literal: whitespace may be inserted here. -/
  | out
  /-- Inside a string literal: every character must match. -/
  | inStr
  /-- Inside a literal, just after a backslash: this character must match and
  does not close the literal. -/
  | esc
  deriving DecidableEq, Repr

/-- `WsEq .out a b` says `b` **is** `a` with whitespace inserted at positions
outside string literals. That is the whole meaning of "insignificant
whitespace", and it is the certificate `manifestOfFile` returns with a
reading. -/
inductive WsEq : Mode → List Char → List Char → Prop
  /-- Outside a literal, the file may end with whitespace. -/
  | nil {b} : (∀ c ∈ b, isWs c = true) → WsEq .out [] b
  /-- Outside a literal, whitespace may be inserted anywhere. -/
  | skip {a b c} : isWs c = true → WsEq .out a b → WsEq .out a (c :: b)
  /-- A character outside a literal must match, and is not whitespace in the
  canonical encoding; `"` opens a literal. -/
  | out {a b c} : isWs c = false →
      WsEq (if c == '"' then .inStr else .out) a b → WsEq .out (c :: a) (c :: b)
  /-- A character inside a literal must match; `"` closes it and `\` escapes
  the next one. -/
  | inStr {a b c} :
      WsEq (if c == '"' then .out else if c == '\\' then .esc else .inStr) a b →
      WsEq .inStr (c :: a) (c :: b)
  /-- An escaped character must match and does not close the literal. -/
  | esc {a b c} : WsEq .inStr a b → WsEq .esc (c :: a) (c :: b)

/-- `WsEq`, decided with fuel (as the JSON parser is). -/
def wsEqF : Nat → Mode → List Char → List Char → Bool
  | 0, _, _, _ => false
  | _ + 1, .out, [], b => b.all isWs
  | _ + 1, .inStr, [], _ => false
  | _ + 1, .esc, [], _ => false
  | _ + 1, _, _ :: _, [] => false
  | n + 1, .out, x :: as, y :: bs =>
    if isWs y then wsEqF n .out (x :: as) bs
    else x == y && !isWs x && wsEqF n (if x == '"' then .inStr else .out) as bs
  | n + 1, .inStr, x :: as, y :: bs =>
    x == y && wsEqF n (if x == '"' then .out else if x == '\\' then .esc else .inStr) as bs
  | n + 1, .esc, x :: as, y :: bs => x == y && wsEqF n .inStr as bs

def wsEqB (a b : List Char) : Bool := wsEqF (a.length + b.length + 1) .out a b

/-! ## The round trip

`ofJson_toJson`: a well-formed manifest prints to a JSON that reads back as
the same manifest. `ofJson_wf`: everything a parse produces is well formed.
Together with the forge's `parse_enc` they give `manifest_roundtrip`: what a
manifest prints to parses back to it, so the fields are unchanged by
reformatting or by reordering the `packages` array. -/

theorem scalarsOf_keys : ∀ {js : List (String × J)} {l : List (String × Val)},
    scalarsOf js = some l → l.map (·.1) = js.map (·.1)
  | [], l, h => by rw [scalarsOf, Option.some.injEq] at h; rw [← h]; rfl
  | (a, j) :: js, l, h => by
    unfold scalarsOf at h
    cases hj : scalarVal j with
    | none => rw [hj] at h; exact absurd h (by simp)
    | some v =>
      cases hr : scalarsOf js with
      | none => rw [hj, hr] at h; exact absurd h (by simp)
      | some r =>
        rw [hj, hr, Option.some.injEq] at h
        rw [← h, List.map_cons, List.map_cons, scalarsOf_keys hr]

theorem scalarsOf_lookup : ∀ {js : List (String × J)} {l : List (String × Val)},
    scalarsOf js = some l → ∀ (a : String) (j : J) (v : Val), js.lookup a = some j →
    scalarVal j = some v → l.lookup a = some v
  | [], l, h => by rw [scalarsOf, Option.some.injEq] at h; intro a j v hl; simp at hl
  | (b, jb) :: js, l, h => by
    unfold scalarsOf at h
    cases hw : scalarVal jb with
    | none => rw [hw] at h; exact absurd h (by simp)
    | some w =>
      cases hr : scalarsOf js with
      | none => rw [hw, hr] at h; exact absurd h (by simp)
      | some r =>
        rw [hw, hr, Option.some.injEq] at h
        intro a j v hl hv
        rw [← h, List.lookup_cons]
        rw [List.lookup_cons] at hl
        cases hab : a == b with
        | true =>
          simp only [hab] at hl
          have hjb : jb = j := Option.some.inj hl
          rw [hjb] at hw
          exact hw.symm.trans hv
        | false =>
          simp only [hab] at hl
          exact scalarsOf_lookup hr a j v hl hv

theorem lookup_eq_none_of_keys {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α}
    (h : a ∉ l.map (·.1)) : l.lookup a = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.mem_cons] at h
    rw [List.lookup_cons]
    cases hab : a == e.1 with
    | true => exact absurd (by simpa using hab) (fun he => h (.inl he))
    | false => exact ih fun hm => h (.inr hm)

theorem lookup_append_of_none {α β : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List (α × β)} {a : α}
    (h : l₁.lookup a = none) : (l₁ ++ l₂).lookup a = l₂.lookup a := by
  induction l₁ with
  | nil => rfl
  | cons e l ih =>
    rw [List.lookup_cons] at h
    cases hab : a == e.1 with
    | true => rw [hab] at h; exact absurd h (by simp)
    | false =>
      rw [hab] at h
      show ((e :: (l ++ l₂)).lookup a) = _
      rw [List.lookup_cons, hab]
      exact ih h

/-- Each package prints and reads back. -/
theorem pkgListOf_pkgsJson : ∀ (ps : List (String × List (String × Val))),
    (∀ p ∈ ps, ∀ e ∈ p.2, Canon e.2) →
    (∀ p ∈ ps, p.2.lookup "name" = some (String.ofList (J.enc (.str p.1)))) →
    ∃ js, pkgsJson ps = some js ∧ pkgListOf js = some ps
  | [], _, _ => ⟨[], rfl, rfl⟩
  | (nm, as) :: ps, hc, hn => by
    obtain ⟨kvs, hv, hs⟩ := scalarsOf_valsOf as (hc (nm, as) (List.mem_cons_self ..))
    obtain ⟨js, h1, h2⟩ := pkgListOf_pkgsJson ps
      (fun p hp => hc p (List.mem_cons_of_mem _ hp))
      (fun p hp => hn p (List.mem_cons_of_mem _ hp))
    have hname : kvs.lookup "name" = some (.str nm) :=
      valsOf_lookup hv "name" _ _ (hn (nm, as) (List.mem_cons_self ..)) (valScalar_ofList _)
    refine ⟨J.obj kvs :: js, by simp [pkgsJson, hv, h1], ?_⟩
    simp [pkgListOf, pkgOf, hname, hs, h2]

/-- **L2**: a well-formed manifest prints to a JSON that reads back as it. -/
theorem ofJson_toJson {m : Manifest} (h : m.WF) :
    ∃ j, toJson m = some j ∧ ofJson j = some m := by
  obtain ⟨top, hv, hs⟩ := scalarsOf_valsOf m.top h.top_canon
  obtain ⟨pkgs, hp, hpl⟩ := pkgListOf_pkgsJson m.pkgs h.pkg_canon h.pkg_name
  -- no top-level entry is called `packages`
  have hkeys : ∀ e ∈ top, (e.1 != "packages") = true := by
    intro e he
    have hm : e.1 ∈ m.top.map (·.1) := by
      rw [← valsOf_keys hv]; exact List.mem_map_of_mem he
    obtain ⟨e', he', hee⟩ := List.mem_map.1 hm
    rw [← hee]
    simpa using h.top_no_packages e' he'
  have hfilt : top.filter (fun e => e.1 != "packages") = top := List.filter_eq_self.2 hkeys
  have hfil : (top ++ [("packages", J.arr pkgs)]).filter (fun e => e.1 != "packages") = top := by
    rw [List.filter_append, hfilt, List.filter_cons, List.filter_nil]
    simp
  have hnone : top.lookup "packages" = none := by
    apply lookup_eq_none_of_keys
    intro hm
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    have hk := hkeys e he
    rw [hee] at hk
    simp at hk
  have hlook : (top ++ [("packages", J.arr pkgs)]).lookup "packages" = some (J.arr pkgs) := by
    rw [lookup_append_of_none hnone, List.lookup_cons]
    simp
  refine ⟨.obj (top ++ [("packages", J.arr pkgs)]), by simp [toJson, hv, hp], ?_⟩
  simp [ofJson, hfil, hlook, hs, pkgsOf, hpl]

/-- Every package of a parsed manifest is well formed. -/
theorem pkgListOf_wf : ∀ {js : List J} {ps : List (String × List (String × Val))},
    pkgListOf js = some ps →
    (∀ p ∈ ps, ∀ e ∈ p.2, Canon e.2) ∧
      ∀ p ∈ ps, p.2.lookup "name" = some (String.ofList (J.enc (.str p.1)))
  | [], ps, h => by
    rw [pkgListOf, Option.some.injEq] at h
    rw [← h]
    exact ⟨fun p hp => absurd hp List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
  | x :: js, ps, h => by
    unfold pkgListOf at h
    cases hx : pkgOf x with
    | none => rw [hx] at h; exact absurd h (by simp)
    | some p =>
      cases hr : pkgListOf js with
      | none => rw [hx, hr] at h; exact absurd h (by simp)
      | some r =>
        rw [hx, hr, Option.some.injEq] at h
        obtain ⟨hc, hn⟩ := pkgListOf_wf hr
        -- what `pkgOf` guarantees about `p`
        have hp : ∃ kvs, kvs.lookup "name" = some (J.str p.1) ∧ scalarsOf kvs = some p.2 := by
          cases x with
          | obj kvs =>
            simp only [pkgOf] at hx
            cases hnm : kvs.lookup "name" with
            | none => rw [hnm] at hx; simp at hx
            | some jn =>
              cases jn with
              | str nm =>
                cases hsc : scalarsOf kvs with
                | none => rw [hnm, hsc] at hx; simp at hx
                | some as =>
                  rw [hnm, hsc] at hx
                  simp only [Option.some.injEq] at hx
                  subst hx
                  exact ⟨kvs, hnm, hsc⟩
              | null => rw [hnm] at hx; simp at hx
              | bool b => rw [hnm] at hx; simp at hx
              | num n => rw [hnm] at hx; simp at hx
              | arr xs => rw [hnm] at hx; simp at hx
              | obj kvs2 => rw [hnm] at hx; simp at hx
          | null => simp [pkgOf] at hx
          | bool b => simp [pkgOf] at hx
          | num n => simp [pkgOf] at hx
          | str t => simp [pkgOf] at hx
          | arr xs => simp [pkgOf] at hx
        obtain ⟨kvs, hname, hsc⟩ := hp
        rw [← h]
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact scalarsOf_canon hsc
          · exact hc q hq
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact scalarsOf_lookup hsc "name" _ _ hname rfl
          · exact hn q hq

/-- **L3**: everything a parse produces is well formed, hence printable. -/
theorem ofJson_wf {j : J} {m : Manifest} (h : ofJson j = some m) : m.WF := by
  cases j with
  | obj kvs =>
    simp only [ofJson] at h
    cases ht : scalarsOf (kvs.filter fun e => e.1 != "packages") with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some top =>
      cases hp : pkgsOf (kvs.lookup "packages") with
      | none => rw [ht, hp] at h; exact absurd h (by simp)
      | some pkgs =>
        rw [ht, hp, Option.some.injEq] at h
        have hpl : ∃ js, pkgListOf js = some pkgs := by
          unfold pkgsOf at hp
          cases hl : kvs.lookup "packages" with
          | none => rw [hl] at hp; exact ⟨[], by rw [pkgListOf]; exact hp⟩
          | some jp =>
            cases jp with
            | arr xs => rw [hl] at hp; exact ⟨xs, hp⟩
            | _ => rw [hl] at hp; exact absurd hp (by simp)
        obtain ⟨js, hjs⟩ := hpl
        obtain ⟨hc, hn⟩ := pkgListOf_wf hjs
        rw [← h]
        refine ⟨scalarsOf_canon ht, fun e he => ?_, hc, hn⟩
        have : e.1 ∈ (kvs.filter fun e => e.1 != "packages").map (·.1) := by
          rw [← scalarsOf_keys ht]; exact List.mem_map_of_mem he
        obtain ⟨e', he', hee⟩ := List.mem_map.1 this
        rw [List.mem_filter] at he'
        rw [← hee]
        simpa using he'.2
  | _ => exact absurd h (by simp [ofJson])

/-- **The statement the merge needs**: what a manifest prints to parses back to
the same manifest, so its fields are unchanged. Reformatting the file or
reordering the `packages` array therefore does not change the fields. -/
theorem manifest_roundtrip {m : Manifest} (h : m.WF) :
    ∃ cs, printManifest m = some cs ∧ manifestOf cs = some m := by
  obtain ⟨j, hto, hof⟩ := ofJson_toJson h
  refine ⟨j.enc, by simp [printManifest, hto], ?_⟩
  simp [manifestOf, parse_enc, hof]

/-- A manifest read off a file prints back and reads back unchanged. -/
theorem manifest_reparse {cs : List Char} {m : Manifest} (h : manifestOf cs = some m) :
    ∃ cs', printManifest m = some cs' ∧ manifestOf cs' = some m ∧
      (manifestOf cs').map Manifest.fields = some m.fields := by
  have hw : m.WF := by
    unfold manifestOf at h
    cases hpa : parse cs with
    | none => rw [hpa] at h; simp at h
    | some j =>
      rw [hpa] at h
      exact ofJson_wf (by simpa using h)
  obtain ⟨cs', hp, ho⟩ := manifest_roundtrip hw
  exact ⟨cs', hp, ho, by rw [ho]; rfl⟩

/-! ## The checker is sound, and the certified reader -/

theorem wsEqF_sound : ∀ (n : Nat) (m : Mode) (a b : List Char),
    wsEqF n m a b = true → WsEq m a b
  | 0, _, _, _, h => by simp [wsEqF] at h
  | n + 1, .out, [], b, h => by
    rw [wsEqF] at h
    exact WsEq.nil (fun c hc => (List.all_eq_true.1 h) c hc)
  | n + 1, .inStr, [], b, h => by rw [wsEqF] at h; exact absurd h (by simp)
  | n + 1, .esc, [], b, h => by rw [wsEqF] at h; exact absurd h (by simp)
  | n + 1, .out, x :: as, [], h => by rw [wsEqF] at h; exact absurd h (by simp)
  | n + 1, .inStr, x :: as, [], h => by rw [wsEqF] at h; exact absurd h (by simp)
  | n + 1, .esc, x :: as, [], h => by rw [wsEqF] at h; exact absurd h (by simp)
  | n + 1, .out, x :: as, y :: bs, h => by
    rw [wsEqF] at h
    by_cases hy : isWs y = true
    · simp only [hy, ite_true] at h
      exact WsEq.skip hy (wsEqF_sound n .out (x :: as) bs h)
    · have hyf : isWs y = false := by simpa using hy
      simp only [hyf, Bool.false_eq_true, ite_false] at h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hxy, hx⟩, hrec⟩ := h
      have hxe : x = y := by simpa using hxy
      have hxw : isWs x = false := by simpa using hx
      rw [← hxe]
      exact WsEq.out hxw (wsEqF_sound n _ as bs hrec)
  | n + 1, .inStr, x :: as, y :: bs, h => by
    rw [wsEqF, Bool.and_eq_true] at h
    obtain ⟨hxy, hrec⟩ := h
    have hxe : x = y := by simpa using hxy
    rw [← hxe]
    exact WsEq.inStr (wsEqF_sound n _ as bs hrec)
  | n + 1, .esc, x :: as, y :: bs, h => by
    rw [wsEqF, Bool.and_eq_true] at h
    obtain ⟨hxy, hrec⟩ := h
    have hxe : x = y := by simpa using hxy
    rw [← hxe]
    exact WsEq.esc (wsEqF_sound n .inStr as bs hrec)

theorem wsEqB_sound {a b : List Char} (h : wsEqB a b = true) : WsEq .out a b :=
  wsEqF_sound _ .out a b h

/-- Read a manifest from a file Lake wrote: strip the whitespace (untrusted),
parse, and check the file against the canonical encoding of what was parsed.
The check is what makes the reading honest, not `minify`. -/
def manifestOfFile (cs : List Char) : Option Manifest :=
  match parse (minify cs) with
  | none => none
  | some j => if wsEqB j.enc cs then ofJson j else none

/-- **The certificate**: a manifest read from a file comes with the fact that
the file *is* that JSON with insignificant whitespace. So a `minify` bug can
only make the typed layer decline; it can never merge a value the file does
not hold. -/
theorem manifestOfFile_wsEq {cs : List Char} {m : Manifest} (h : manifestOfFile cs = some m) :
    ∃ j, WsEq .out j.enc cs ∧ ofJson j = some m := by
  unfold manifestOfFile at h
  cases hp : parse (minify cs) with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some j =>
    rw [hp] at h
    simp only at h
    by_cases hw : wsEqB j.enc cs = true
    · simp only [hw, ite_true] at h
      exact ⟨j, wsEqB_sound hw, h⟩
    · have hwf : wsEqB j.enc cs = false := by simpa using hw
      simp only [hwf, Bool.false_eq_true, ite_false] at h
      exact absurd h (by simp)

/-! ## Writing a merged field document

The merge produces a *document* (a value per field); writing it back needs the
grouping that `Manifest.fields` undid. `ofFields` does that and is
**untrusted**: `printFields` prints it, reads it back with `manifestOf`, and
returns the text only if the two documents agree at every key either mentions
(`agreeOn`). So `printFields_denotes` holds with no obligation on `ofFields`:
a grouping bug can only make the write decline. -/

/-- The top-level fields of a document: the one-element keys. -/
def topOf (fs : List (Key × Val)) : List (String × Val) :=
  fs.filterMap fun e => match e.1 with
    | [a] => some (a, e.2)
    | _ => none

/-- The package names a document mentions, once each, in order. -/
def namesOf (fs : List (Key × Val)) : List String :=
  (fs.filterMap fun e => match e.1 with
    | ["packages", nm, _] => some nm
    | _ => none).eraseDups

/-- One package's attributes. -/
def attrsOf (fs : List (Key × Val)) (nm : String) : List (String × Val) :=
  fs.filterMap fun e => match e.1 with
    | ["packages", nm', a] => if nm' = nm then some (a, e.2) else none
    | _ => none

/-- Untrusted: group a field document back into a manifest. -/
def ofFields (fs : List (Key × Val)) : Manifest :=
  ⟨topOf fs, (namesOf fs).map fun nm => (nm, attrsOf fs nm)⟩

/-- The two documents agree at every key either of them mentions. -/
def agreeOn (fs gs : List (Key × Val)) : Bool :=
  (fs.map (·.1) ++ gs.map (·.1)).all fun k => fs.lookup k == gs.lookup k

theorem agreeOn_lookup {fs gs : List (Key × Val)} (h : agreeOn fs gs = true) (k : Key) :
    fs.lookup k = gs.lookup k := by
  by_cases hk : k ∈ fs.map (·.1) ++ gs.map (·.1)
  · have := (List.all_eq_true.1 h) k hk
    simpa using this
  · rw [List.mem_append] at hk
    have h1 : fs.lookup k = none :=
      lookup_eq_none_of_keys (l := fs) (a := k) (fun hm => hk (.inl hm))
    have h2 : gs.lookup k = none :=
      lookup_eq_none_of_keys (l := gs) (a := k) (fun hm => hk (.inr hm))
    rw [h1, h2]

/-- The text of a merged field document, printed as a `lake-manifest.json` and
checked by reading it back. -/
def printFields (fs : List (Key × Val)) : Option (List Char) :=
  match printManifest (ofFields fs) with
  | none => none
  | some cs =>
    match manifestOf cs with
    | none => none
    | some m => if agreeOn m.fields fs then some cs else none

/-- **The guarantee**: what `printFields` writes is a manifest, and its
document is exactly the one asked for. -/
theorem printFields_denotes {fs : List (Key × Val)} {cs : List Char}
    (h : printFields fs = some cs) :
    ∃ m, manifestOf cs = some m ∧ ∀ k, m.fields.lookup k = fs.lookup k := by
  unfold printFields at h
  cases hp : printManifest (ofFields fs) with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some cs' =>
    rw [hp] at h
    simp only at h
    cases hm : manifestOf cs' with
    | none => rw [hm] at h; exact absurd h (by simp)
    | some m =>
      rw [hm] at h
      by_cases ha : agreeOn m.fields fs = true
      · simp only [ha, ite_true, Option.some.injEq] at h
        exact ⟨m, h ▸ hm, agreeOn_lookup ha⟩
      · have haf : agreeOn m.fields fs = false := by simpa using ha
        simp only [haf, Bool.false_eq_true, ite_false] at h
        exact absurd h (by simp)

end Mochi.Fields.Lake
