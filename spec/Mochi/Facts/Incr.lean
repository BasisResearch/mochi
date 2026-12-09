import Mochi.Facts.Modules
import Mochi.Facts.Graph

/-!
# Incremental extraction: re-elaborate only what changed

Elaborating a repository costs minutes; a one-line edit must not. This file
is the rule that decides what to re-elaborate, and its soundness theorem.

A `ModOracle` is what the elaborator does to *one* module: given the module's
source and the report of everything elaborated before it, it returns the
module's own declarations. (The shell elaborates against the oleans the
earlier modules wrote; the report is the faithful projection of those oleans,
so this is the same thing one level up.)

A module's cache entry keeps its source, the declarations it reported, and
the **interface** each constant those declarations refer to had at the time:
`iface d = (d.stmt, d.value)`, the elaborated statement and, for definitions
only, the value. A theorem's proof is not part of its interface, so landing a
proof does not re-elaborate anything downstream — which is the common case
and the point of the whole exercise.

* `ModCache.fresh`: the module's source is unchanged and every interface it
  recorded is the interface the report gives now.
* `incrRaw`: one pass over the modules in order, reusing a fresh entry and
  elaborating the rest.
* `incrRaw_eq`: **the incremental report is the full report.** It needs two
  things: the cache is `Honest` (its entries came from real elaborations,
  which `incrRaw_honest` shows every cache `incrRaw` produces is), and the
  elaborator is `ElabLocal` — what it reports for a module depends only on
  the module's source and the interfaces its report refers to. `ElabLocal` is
  the property Lean's own incrementality rests on; it is a hypothesis of the
  theorem, not an axiom, and `docs/TCB.md` records that the shell is trusted
  to meet it.
-/

namespace Mochi.Facts

open Mochi.Impl

/-- What a declaration looks like from outside: its elaborated statement, and
its value when unfolding it matters. -/
def iface (d : RawDecl) : String × Option String := (d.stmt, d.value)

/-- The interface a report gives a name: the first entry with that name, as
an environment has only one. -/
def ifaceAt (G : Raw) (n : String) : Option (String × Option String) :=
  (G.find? (·.name == n)).map iface

/-- The same, as an index, so a freshness test costs a lookup and not a
search (`ifaceIx_get`). -/
def ifaceIx (G : Raw) : Std.HashMap String (String × Option String) :=
  G.reverse.foldl (fun m d => m.insert d.name (iface d)) {}

theorem ifaceIx_get : ∀ (G : Raw) (n : String), (ifaceIx G)[n]? = ifaceAt G n
  | [], _ => by simp [ifaceIx, ifaceAt]
  | d :: r, n => by
    have hr : ifaceIx (d :: r) = (ifaceIx r).insert d.name (iface d) := by
      unfold ifaceIx
      rw [List.reverse_cons, List.foldl_append]
      rfl
    rw [hr, Std.HashMap.getElem?_insert, ifaceAt, List.find?_cons]
    by_cases h : d.name = n
    · simp [h, ifaceAt]
    · have h' : ¬ ((d.name == n) = true) := by simpa using h
      simp only [h', Bool.false_eq_true, ite_false, if_neg h]
      exact ifaceIx_get r n

/-- An index extended by the declarations appended to its report: a name
already indexed keeps its interface, as the first entry wins in `ifaceAt`.
This is what the shell keeps between modules, so a pass over a Mathlib-sized
report builds the index once rather than once per module (`ixAppend_get`). -/
def ixAppend (ix : Std.HashMap String (String × Option String)) (ds : List RawDecl) :
    Std.HashMap String (String × Option String) :=
  ds.foldl (fun m d => if m.contains d.name then m else m.insert d.name (iface d)) ix

theorem ifaceAt_append (G ds : Raw) (n : String) :
    ifaceAt (G ++ ds) n = (ifaceAt G n).or (ifaceAt ds n) := by
  unfold ifaceAt
  rw [List.find?_append]
  cases G.find? (·.name == n) <;> simp

/-- An index that answers for `G`, extended by `ds`, answers for `G ++ ds`. -/
theorem ixAppend_get : ∀ (ds : Raw) (G : Raw) (ix : Std.HashMap String (String × Option String)),
    (∀ n, ix[n]? = ifaceAt G n) → ∀ n, (ixAppend ix ds)[n]? = ifaceAt (G ++ ds) n
  | [], G, ix, h, n => by simp [ixAppend, h]
  | d :: ds, G, ix, h, n => by
    have step : ∀ m, (if ix.contains d.name then ix else ix.insert d.name (iface d))[m]? =
        ifaceAt (G ++ [d]) m := by
      intro m
      rw [ifaceAt_append]
      have hd : ifaceAt [d] m = if d.name = m then some (iface d) else none := by
        by_cases hm : d.name = m
        · simp [ifaceAt, hm]
        · simp [ifaceAt, hm]
      by_cases hc : ix.contains d.name = true
      · rw [if_pos hc, h]
        have hs : (ifaceAt G d.name).isSome = true := by
          rw [← h, Std.HashMap.isSome_getElem?_eq_contains]; exact hc
        by_cases hm : d.name = m
        · subst hm
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
          rw [hv]; rfl
        · rw [hd, if_neg hm]; cases ifaceAt G m <;> rfl
      · rw [if_neg hc, Std.HashMap.getElem?_insert]
        have hn : ifaceAt G d.name = none := by
          rw [← h, ← Option.not_isSome_iff_eq_none, Std.HashMap.isSome_getElem?_eq_contains]
          exact hc
        by_cases hm : d.name = m
        · subst hm
          rw [hn, hd, if_pos rfl]; simp
        · have h2 : (d.name == m) = false := by simpa using hm
          rw [h2, hd, if_neg hm, h]; cases ifaceAt G m <;> rfl
    have := ixAppend_get ds (G ++ [d]) _ step n
    simpa [ixAppend, List.foldl_cons, List.append_assoc] using this

/-- What the elaborator does to one module: its source and the report of
everything before it in, its own declarations out. -/
abbrev ModOracle := SrcFile → Raw → List RawDecl

/-- One module's cache entry. -/
structure ModCache where
  path : List String
  src : Mochi.Impl.Bytes
  decls : List RawDecl
  /-- The interface each constant `decls` refers to had when it was
  elaborated. -/
  deps : List (String × Option (String × Option String))

abbrev Cache := List ModCache

/-- The interfaces a module's declarations depend on, read off the report
they were elaborated against. -/
def depsOfDecls (G : Raw) (ds : List RawDecl) : List (String × Option (String × Option String)) :=
  (ds.flatMap (·.refs)).map fun n => (n, ifaceAt G n)

/-- The same from an index. -/
def depsOfDeclsIx (ix : Std.HashMap String (String × Option String)) (ds : List RawDecl) :
    List (String × Option (String × Option String)) :=
  (ds.flatMap (·.refs)).map fun n => (n, ix[n]?)

theorem depsOfDeclsIx_eq (G : Raw) (ds : List RawDecl) :
    depsOfDeclsIx (ifaceIx G) ds = depsOfDecls G ds := by
  unfold depsOfDeclsIx depsOfDecls
  simp only [ifaceIx_get]

/-- The entry may be reused: same source, and every interface it depends on
is the one the report gives now. -/
def ModCache.fresh (c : ModCache) (f : SrcFile) (G : Raw) : Bool :=
  c.path == f.1 && c.src == f.2 && c.deps.all fun p => ifaceAt G p.1 == p.2

/-- The same from an index: what the shell computes. -/
def ModCache.freshIx (c : ModCache) (f : SrcFile)
    (ix : Std.HashMap String (String × Option String)) : Bool :=
  c.path == f.1 && c.src == f.2 && c.deps.all fun p => ix[p.1]? == p.2

theorem ModCache.freshIx_eq (c : ModCache) (f : SrcFile) (G : Raw) :
    c.freshIx f (ifaceIx G) = c.fresh f G := by
  unfold ModCache.freshIx ModCache.fresh
  simp only [ifaceIx_get]

/-- Any index that answers as `ifaceIx G` does gives the same freshness and
the same recorded interfaces: the form the shell runs with `ixAppend`. -/
theorem ModCache.freshIx_of {c : ModCache} {f : SrcFile} {G : Raw}
    {ix : Std.HashMap String (String × Option String)} (h : ∀ n, ix[n]? = ifaceAt G n) :
    c.freshIx f ix = c.fresh f G := by
  unfold ModCache.freshIx ModCache.fresh
  simp only [h]

theorem depsOfDeclsIx_of {G : Raw} {ix : Std.HashMap String (String × Option String)}
    (h : ∀ n, ix[n]? = ifaceAt G n) (ds : List RawDecl) :
    depsOfDeclsIx ix ds = depsOfDecls G ds := by
  unfold depsOfDeclsIx depsOfDecls
  simp only [h]

/-- Elaborate one module and record its entry. -/
def elabStep (E : ModOracle) (G : Raw) (out : Cache) (f : SrcFile) : Raw × Cache :=
  let ds := E f G
  (G ++ ds, out ++ [⟨f.1, f.2, ds, depsOfDecls G ds⟩])

/-- One module of an incremental pass: the first entry that is fresh for the
module is reused, so a cache may hold several versions of one file (main's
and each workspace's), and a landing re-elaborates a module once and not once
per side. -/
def incrStep (E : ModOracle) (cache : Cache) (st : Raw × Cache) (f : SrcFile) : Raw × Cache :=
  match cache.find? (fun c => c.fresh f st.1) with
  | some c => (st.1 ++ c.decls, st.2 ++ [c])
  | none => elabStep E st.1 st.2 f

/-- An incremental pass over the modules, in the checked order, on top of a
fixed report: the constants of the toolchain the repository imports, which no
edit of the repository changes. -/
def incrFrom (E : ModOracle) (cache : Cache) (base : Raw) (fs : List SrcFile) : Raw × Cache :=
  fs.foldl (incrStep E cache) (base, [])

/-- An incremental pass with nothing imported. -/
def incrRaw (E : ModOracle) (cache : Cache) (fs : List SrcFile) : Raw × Cache :=
  incrFrom E cache [] fs

/-- A full pass: no cache, so every module is elaborated. -/
def fullRaw (E : ModOracle) (fs : List SrcFile) : Raw × Cache := incrRaw E [] fs

/-! ## What reuse rests on -/

/-- The elaborator is local: what it reports for a module is determined by
the module's path and source and by the interfaces of the constants that
report refers to. -/
def ElabLocal (E : ModOracle) : Prop :=
  ∀ (f : SrcFile) (G G' : Raw),
    (∀ n, n ∈ (E f G).flatMap (·.refs) → ifaceAt G' n = ifaceAt G n) → E f G' = E f G

/-- A cache entry is honest: its declarations are what the elaborator
reported for that source, and its recorded interfaces are the ones the report
it was elaborated against gave. Every cache `incrRaw` produces is honest
(`incrRaw_honest`). -/
def ModCache.Honest (E : ModOracle) (c : ModCache) : Prop :=
  ∃ G₀, E (c.path, c.src) G₀ = c.decls ∧ c.deps = depsOfDecls G₀ c.decls

/-- A fresh, honest entry is exactly what the elaborator would report now. -/
theorem reuse_sound {E : ModOracle} (hE : ElabLocal E) {c : ModCache} (hc : c.Honest E)
    {f : SrcFile} {G : Raw} (hf : c.fresh f G = true) : E f G = c.decls := by
  obtain ⟨G₀, hG₀, hdeps⟩ := hc
  unfold ModCache.fresh at hf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hf
  obtain ⟨⟨hp, hs⟩, hif⟩ := hf
  have hfe : f = (c.path, c.src) := by
    rw [hp, hs]
  subst hfe
  have key : ∀ n, n ∈ (E (c.path, c.src) G₀).flatMap (·.refs) → ifaceAt G n = ifaceAt G₀ n := by
    intro n hn
    rw [hG₀] at hn
    have hp' : (n, ifaceAt G₀ n) ∈ c.deps := by
      rw [hdeps]
      exact List.mem_map.2 ⟨n, hn, rfl⟩
    have := hif _ hp'
    simpa using this
  rw [← hG₀]
  exact hE (c.path, c.src) G₀ G key

/-! ## The incremental report is the full report -/

theorem incrStep_fst {E : ModOracle} (hE : ElabLocal E) {cache : Cache}
    (hc : ∀ c ∈ cache, c.Honest E) (st : Raw × Cache) (f : SrcFile) :
    (incrStep E cache st f).1 = st.1 ++ E f st.1 := by
  unfold incrStep
  cases hfind : cache.find? (fun c => c.fresh f st.1) with
  | none => rfl
  | some c =>
    simp only
    have hfr : c.fresh f st.1 = true := List.find?_some (p := fun c : ModCache => c.fresh f st.1) hfind
    rw [reuse_sound hE (hc c (List.mem_of_find?_eq_some hfind)) hfr]

theorem incr_fold {E : ModOracle} (hE : ElabLocal E) {cache : Cache}
    (hc : ∀ c ∈ cache, c.Honest E) :
    ∀ (fs : List SrcFile) (st st' : Raw × Cache), st.1 = st'.1 →
      (fs.foldl (incrStep E cache) st).1 = (fs.foldl (incrStep E []) st').1
  | [], _, _, h => h
  | f :: fs, st, st', h => by
    rw [List.foldl_cons, List.foldl_cons]
    refine incr_fold hE hc fs _ _ ?_
    rw [incrStep_fst hE hc st f,
      incrStep_fst hE (fun c hcm => absurd hcm (List.not_mem_nil)) st' f, h]

/-- **The incremental report is the full report.** With an honest cache and a
local elaborator, reusing the modules the rule accepts gives exactly the
report a full elaboration would. -/
theorem incrFrom_eq {E : ModOracle} (hE : ElabLocal E) {cache : Cache}
    (hc : ∀ c ∈ cache, c.Honest E) (base : Raw) (fs : List SrcFile) :
    (incrFrom E cache base fs).1 = (incrFrom E [] base fs).1 :=
  incr_fold hE hc fs (base, []) (base, []) rfl

theorem incrRaw_eq {E : ModOracle} (hE : ElabLocal E) {cache : Cache}
    (hc : ∀ c ∈ cache, c.Honest E) (fs : List SrcFile) :
    (incrRaw E cache fs).1 = (fullRaw E fs).1 :=
  incrFrom_eq hE hc [] fs

/-- Every cache an incremental pass produces is honest, so the next pass may
reuse it. -/
theorem incrRaw_honest {E : ModOracle} {cache : Cache} (hc : ∀ c ∈ cache, c.Honest E) :
    ∀ (fs : List SrcFile) (G : Raw) (out : Cache), (∀ c ∈ out, c.Honest E) →
      ∀ c ∈ (fs.foldl (incrStep E cache) (G, out)).2, c.Honest E
  | [], _, _, ho => ho
  | f :: fs, G, out, ho => by
    rw [List.foldl_cons]
    refine incrRaw_honest hc fs _ _ ?_
    show ∀ c ∈ (incrStep E cache (G, out) f).2, ModCache.Honest E c
    unfold incrStep
    cases hfind : cache.find? (fun c => c.fresh f G) with
    | none =>
      intro c hcm
      unfold elabStep at hcm
      rcases List.mem_append.1 hcm with h | h
      · exact ho c h
      · rw [List.mem_singleton] at h
        exact ⟨G, by rw [h], by rw [h]⟩
    | some c0 =>
      simp only
      intro c hcm
      rcases List.mem_append.1 hcm with h | h
      · exact ho c h
      · rw [List.mem_singleton] at h
        exact h ▸ hc c0 (List.mem_of_find?_eq_some hfind)

end Mochi.Facts
