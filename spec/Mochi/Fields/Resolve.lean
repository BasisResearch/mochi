import Mochi.Impl.Agent.Cli

/-!
# C15c: the typed resolution of a landing's line conflicts

`docs/proof-plan-fields.md`, "Closing C15c", C15c-D1. The stored typed files
(`lean-toolchain`, `lake-manifest.json`) still merge as lines, so identical
bumps conflict as lines although the field merge is clean. The remaining work
resolves such a conflict with the field merge's text: server-side after C27
(b1), or client-side (b2). Both need the same two facts, stated and proved
here, in a new file, with nothing on the landing path changed:

* `resolvedText_spec`: the text written for a typed path, read back by the
  same reader the landing uses (`typedFields`), denotes exactly the serial
  specification of the two sides' field edits (`SpecDenotes` of `hist3`, F
  and W1). `resolvedText` is `mergedText` checked by reading it back (the
  `printFields` pattern: a printing bug can only make it decline, and then the
  line conflict stays for an agent).
* `resolution_paths`, `resolution_text`: the resolution writes exactly the
  conflicted paths, each with its checked text, and only when every conflicted
  path has one. Anything else (a field conflict, a typed file that does not
  parse, a conflict on another path) leaves the landing as it is today.

Brute force: `tools/fields_resolve_check.lean` (random manifests and
toolchains, three-way, as Lake writes them): every clean typed merge gets a
text, and identical bumps are clean.
-/

namespace Mochi.Fields.Resolve

open Mochi.Fields Mochi.Impl.Agent

/-- The bytes of a text. -/
def bytesOf (t : String) : List UInt8 := t.toUTF8.toList

/-- The keys either side of the check mentions. -/
def checkKeys (ops : List Op) (fs : Fs) : List Key := keysOf ops ++ fs.map (·.1)

/-- The text a resolution writes at typed path `p` for the field history
`ops`: only when the field merge is clean, and only if reading it back gives
the merged document at every key. -/
def resolvedText (p : List String) (ops : List Op) : Option String :=
  if cleanB ops then
    match mergedText p ops with
    | none => none
    | some t =>
      match typedFields p (bytesOf t) with
      | none => none
      | some fs => if (checkKeys ops fs).all (fun k => fs.lookup k == docOf ops k) then some t else none
  else none

theorem docOf_none {ops : List Op} {k : Key} (hk : k ∉ keysOf ops) : docOf ops k = none := by
  unfold docOf
  have : liveAt ops k = [] := by
    unfold liveAt
    rw [List.filter_eq_nil_iff]
    intro o ho hk'
    simp only [Bool.and_eq_true, beq_iff_eq] at hk'
    exact hk (mem_keysOf.2 ⟨o, ho, hk'.1⟩)
  rw [this]

theorem lookup_none {fs : Fs} {k : Key} (hk : k ∉ fs.map (·.1)) : fs.lookup k = none := by
  induction fs with
  | nil => rfl
  | cons e fs ih =>
    obtain ⟨k', v⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    have : (k == k') = false := by simp [Ne.symm (Ne.symm hk.1)]
    simp [List.lookup, this, ih hk.2]

/-- What `resolvedText` guarantees: the file as the landing reads it has the
merged document at every key, and the merge was clean. -/
theorem resolvedText_reads {p : List String} {ops : List Op} {t : String}
    (h : resolvedText p ops = some t) :
    cleanB ops = true ∧ ∃ fs, typedFields p (bytesOf t) = some fs ∧ dOf fs = docOf ops := by
  unfold resolvedText at h
  by_cases hc : cleanB ops = true
  · simp only [hc, ↓reduceIte] at h
    refine ⟨hc, ?_⟩
    cases hm : mergedText p ops with
    | none => rw [hm] at h; cases h
    | some t' =>
      rw [hm] at h
      simp only at h
      cases hr : typedFields p (bytesOf t') with
      | none => rw [hr] at h; cases h
      | some fs =>
        rw [hr] at h
        simp only at h
        by_cases ha : (checkKeys ops fs).all (fun k => fs.lookup k == docOf ops k) = true
        · simp only [ha, ↓reduceIte] at h
          cases h
          refine ⟨fs, hr, funext fun k => ?_⟩
          unfold dOf
          by_cases hk : k ∈ checkKeys ops fs
          · simpa using (List.all_eq_true.1 ha) k hk
          · simp only [checkKeys, List.mem_append, not_or] at hk
            rw [lookup_none hk.2, docOf_none hk.1]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- **The resolution is the field merge.** For a typed path whose two sides
changed fields `fh` and `fn` from the base `fb`, the written text, read back
the way the landing reads it, denotes the serial specification of both sides'
edits. -/
theorem resolvedText_spec {p : List String} {fb fh fn : Fs} {t : String}
    (h : resolvedText p (hist3 fb fh fn) = some t) :
    ∃ fs, typedFields p (bytesOf t) = some fs ∧ SpecDenotes (hist3 fb fh fn) (dOf fs) := by
  obtain ⟨hc, fs, hr, he⟩ := resolvedText_reads h
  exact ⟨fs, hr, he ▸ docOf_spec (hist3_hist fb fh fn) hc⟩

/-! ## The resolution of a landing -/

/-- The files a typed resolution writes: for each conflicted path its checked
text, and nothing when some conflicted path has none. `texts` is the
landing's checked texts, by path. -/
def resolution (conflicted : List (List String)) (texts : List (List String × String)) :
    Option (List (List String × List UInt8)) :=
  if !conflicted.isEmpty && conflicted.all (fun p => (texts.lookup p).isSome) then
    some (conflicted.filterMap fun p => (texts.lookup p).map fun t => (p, bytesOf t))
  else none

/-- It writes exactly the conflicted paths. -/
theorem resolution_paths {cs : List (List String)} {texts : List (List String × String)}
    {w : List (List String × List UInt8)} (h : resolution cs texts = some w) :
    w.map (·.1) = cs := by
  unfold resolution at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have : ∀ p ∈ cs, (texts.lookup p).isSome = true := hc.2
    clear hc
    induction cs with
    | nil => rfl
    | cons p cs ih =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (this p (by simp))
      simp only [List.filterMap_cons, ht, Option.map_some, List.map_cons]
      rw [ih (fun q hq => this q (by simp [hq]))]
  · cases h

/-- Each written file is that path's checked text. -/
theorem resolution_text {cs : List (List String)} {texts : List (List String × String)}
    {w : List (List String × List UInt8)} (h : resolution cs texts = some w)
    {p : List String} {b : List UInt8} (hm : (p, b) ∈ w) :
    ∃ t, texts.lookup p = some t ∧ b = bytesOf t := by
  unfold resolution at h
  split at h
  · cases h
    obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hm
    cases ht : texts.lookup q with
    | none => rw [ht] at hq; cases hq
    | some t =>
      rw [ht] at hq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨t, ht, rfl⟩
  · cases h

/-- It applies only when every conflicted path has a checked text. -/
theorem resolution_some_iff {cs : List (List String)} {texts : List (List String × String)} :
    (resolution cs texts).isSome ↔ cs ≠ [] ∧ ∀ p ∈ cs, (texts.lookup p).isSome := by
  unfold resolution
  split
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    refine ⟨fun _ => ⟨hc.1, hc.2⟩, fun _ => rfl⟩
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      not_and] at hc
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    exact fun h1 h2 => hc h1 h2

/-! ## Checks (the board's cases, `Fields/Three.lean`'s documents) -/

open Three

def manifestPath : List String := ["lake-manifest.json"]
def toolchainPath : List String := ["lean-toolchain"]

/-- A side's manifest fields as the landing reads them: `Three`'s documents
with the packages' `name` fields a manifest has, printed and read back. -/
def manifestFs (fs : Fs) : Option Fs :=
  let names : Fs := [(["packages", "batteries", "name"], "\"batteries\""),
    (["packages", "plausible", "name"], "\"plausible\"")]
  (Lake.printFields (fs ++ names)).bind fun cs => typedFields manifestPath (bytesOf (String.ofList cs))

-- identical bumps: clean, and the text reads back to the bump
#guard ((do
    let b ← manifestFs base; let h ← manifestFs headBat; let n ← manifestFs mineBatSame
    let t ← resolvedText manifestPath (hist3 b h n)
    let fs ← typedFields manifestPath (bytesOf t)
    pure (fs.lookup kBat)) == some (some "\"cccc\""))
-- different deps: both bumps
#guard ((do
    let b ← manifestFs base; let h ← manifestFs headBat; let n ← manifestFs minePls
    let t ← resolvedText manifestPath (hist3 b h n)
    let fs ← typedFields manifestPath (bytesOf t)
    pure (fs.lookup kBat, fs.lookup kPls)) == some (some "\"cccc\"", some "\"dddd\""))
-- the same dep to different revisions: no text (the field conflict stands)
#guard ((do
    let b ← manifestFs base; let h ← manifestFs headBat; let n ← manifestFs mineBat
    pure (resolvedText manifestPath (hist3 b h n))) == some none)
-- toolchains: identical bumps resolve, different ones do not
#guard resolvedText toolchainPath (hist3 tbase tHead tSame) == some "leanprover/lean4:v4.35.0\n"
#guard resolvedText toolchainPath (hist3 tbase tHead tMine) == none
-- a resolution needs a text for every conflicted path
#guard resolution [manifestPath] [(manifestPath, "x")] == some [(manifestPath, bytesOf "x")]
#guard resolution [manifestPath, ["README.md"]] [(manifestPath, "x")] == none
#guard resolution [] [(manifestPath, "x")] == none

end Mochi.Fields.Resolve
