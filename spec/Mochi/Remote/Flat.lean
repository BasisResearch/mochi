import Mochi.Remote.Rix

/-!
# Each live file's flattened lines (C27-R, the flattened-lines plan)

The files and conflicts reads flattened every live file's line graph on every request
(`FL.flatten`, 1.4 s on the Cove import; its longest-lived file has 1.72M line ops).
`Flat.of st` flattens each live file once: the live files, each one's lines (`docs`), and the
conflicted inodes with their paths. Then

* files reads each file's cleanliness from `docs` (`filesFl_eq`);
* conflicts is the list kept (`conflictsFl_eq`: it is `conflictsF`, so `Repo.conflicts`).

`readFl_eq`: for any request, `readFl now rt req S fl` is `renderB rt (planOn now req S).reply`
whenever `fl` is `Flat.of` the snapshot's state (`readFl_other` for the other requests).

The daemon keeps the one of the last snapshot a read used (`Mochid.lean`, `flatFor`, keyed as
`rixFor` is). The hot state is to keep it and update only the keys a landing writes (board
C27-R-flat); `docs` is the structure proposed for it.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

/-- A map from each key of `l` to `g` of it. -/
def mapOf (g : Nat → Option Lines.Doc) (l : List Nat) : Std.HashMap Nat (Option Lines.Doc) :=
  l.foldl (fun m k => m.insert k (g k)) {}

theorem foldl_insert_get (g : Nat → Option Lines.Doc) (k : Nat) : ∀ (l : List Nat)
    (m : Std.HashMap Nat (Option Lines.Doc)),
    (l.foldl (fun m k => m.insert k (g k)) m)[k]? = if k ∈ l then some (g k) else m[k]?
  | [], m => by simp
  | x :: l, m => by
    rw [List.foldl_cons, foldl_insert_get g k l, Std.HashMap.getElem?_insert]
    by_cases hk : k ∈ l
    · simp [hk]
    · by_cases hx : x = k
      · subst hx; simp [hk]
      · simp [hk, hx]
        intro h; exact absurd h.symm hx

theorem mapOf_get (g : Nat → Option Lines.Doc) (l : List Nat) {k : Nat} (h : k ∈ l) :
    (mapOf g l)[k]? = some (g k) := by
  unfold mapOf; rw [foldl_insert_get]; simp [h]

/-- Each live file's flattened lines, and what files and conflicts read from them. -/
structure Flat where
  /-- The sizes of the store order and the landing log it was built for (the daemon's key). -/
  n : Nat
  m : Nat
  fs : Option (List (Tree.Inode × List String))
  docs : Std.HashMap Nat (Option Lines.Doc)
  conflicts : List (Nat × Option (List String))

/-- `conflictsF`, each live file's lines read from `docs`. -/
def conflictsFl (st : FState) (fs : Option (List (Tree.Inode × List String)))
    (docs : Std.HashMap Nat (Option Lines.Doc)) : List Nat :=
  match fs with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    rangeFilter (fun f => live.contains f && (docs.getD f none).isNone) (nidC st) []
  | none => rangeFilter (fun f => ((srcH st).doc f).isNone) (nidC st) []

def Flat.of (st : FState) : Flat :=
  let src := srcH st
  let fs := Repo.files src
  let docs := mapOf src.doc ((fs.getD []).map (·.1))
  ⟨st.storeOrder.size, st.main.size, fs, docs,
    (conflictsFl st fs docs).map fun f => (f, fs.bind fun fs => fs.lookup f)⟩

def Flat.none : Flat := ⟨0, 0, .none, {}, []⟩

def Flat.fits (fl : Flat) (st : FState) : Bool := fl.n == st.storeOrder.size && fl.m == st.main.size

theorem docs_live (st : FState) {fs : List (Tree.Inode × List String)} (h : Repo.files (srcH st) = some fs)
    {f : Nat} (hf : f ∈ fs.map (·.1)) : (Flat.of st).docs.getD f none = (srcH st).doc f := by
  simp only [Flat.of, h, Option.getD_some, Std.HashMap.getD_eq_getD_getElem?, mapOf_get _ _ hf,
    Option.getD_some]

theorem conflictsFl_eq (st : FState) :
    conflictsFl st (Flat.of st).fs (Flat.of st).docs = conflictsF st := by
  unfold conflictsFl conflictsF
  cases h : Repo.files (srcH st) with
  | none => simp only [Flat.of, h]
  | some fs =>
    simp only [Flat.of, h]
    congr 1
    funext f
    by_cases hl : (Std.HashSet.ofList (fs.map (·.1))).contains f = true
    · rw [hl, Bool.true_and, Bool.true_and]
      have hf : f ∈ fs.map (·.1) := by
        rw [Std.HashSet.contains_ofList] at hl; simpa using hl
      have := docs_live st h hf
      simp only [Flat.of, h] at this
      rw [this]
    · simp only [Bool.not_eq_true] at hl
      rw [hl, Bool.false_and, Bool.false_and]

/-- The files answer from the flattened lines. -/
def filesFl (fl : Flat) : Answer :=
  .files (fl.fs.map fun fs => fs.map fun (f, p) => ⟨f, p, (fl.docs.getD f none).isSome⟩)

theorem filesFl_eq (st : FState) : filesFl (Flat.of st) = answer (srcH st) .files := by
  unfold filesFl answer
  cases h : Repo.files (srcH st) with
  | none => simp only [Flat.of, h, Option.map_none]
  | some fs =>
    have hfs : (Flat.of st).fs = some fs := by simp only [Flat.of, h]
    rw [hfs]
    simp only [Option.map_some, Answer.files.injEq, Option.some.injEq]
    apply List.map_congr_left
    intro x hx
    obtain ⟨f, p⟩ := x
    have hf : f ∈ fs.map (·.1) := List.mem_map.2 ⟨(f, p), hx, rfl⟩
    simp only [docs_live st h hf]

/-- The reply's bytes for a request, from the flattened lines for files and conflicts. -/
def readFl (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) : ByteArray :=
  match req, S.st with
  | .forge .files, .ok _ => sayB rt (encode (filesFl fl) ++ "\n").toUTF8
  | .forge .conflicts, .ok _ => sayB rt (encode (.conflicts fl.conflicts) ++ "\n").toUTF8
  | _, _ => renderB rt (planOn now req S).reply

/-! ## A main with no flattening has no answer to give, on the wire too

`mochi forge` fails instead of answering null or `[]` when main has no
flattening (`Forge.Fast.serveStE`, C27-R-forge-files-null), and production
serves the forge over HTTP, so the same has to hold there. Every reader here
answers from the flattened lines, and `fl.fs` is `Repo.files (srcH st)`
(`Flat.of`), so one test ahead of all of them covers all of them:
`noTreeReply` is the reply when there is no flattening and `none` when there is
(`noTreeReply_none`: nothing else changes), and what it replies renders as a
500 with the reason as its body (`Http.forgeResponse_err`).
-/

/-- The reply to a forge query read off main's flattened tree when main has no
flattening; `none` when main has one, or the query does not read it. -/
def noTreeReply (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) : Option ByteArray :=
  match req, S.st with
  | .forge q, .ok _ =>
    if Mochi.Forge.Fast.needsTree q && fl.fs.isNone then
      some (renderB rt (.acts [.err Mochi.Forge.Fast.noTreeMsg]))
    else none
  | _, _ => none

/-- **Nothing else changes.** A query that does not read main's tree, and any
query at all on a main that flattens, is left to the readers below. -/
theorem noTreeReply_none (rt : Http.Route) (q : Query) (S : Snap) (fl : Flat)
    (h : Mochi.Forge.Fast.needsTree q = false ∨ fl.fs.isSome = true) :
    noTreeReply rt (.forge q) S fl = none := by
  unfold noTreeReply
  cases hs : S.st with
  | error _ => simp [hs]
  | ok _ =>
    rcases h with hq | hf
    · simp [hs, hq]
    · cases hfs : fl.fs with
      | none => simp [hfs] at hf
      | some _ => simp [hs, hfs]

/-- And it leaves everything that is not a forge query alone. -/
theorem noTreeReply_not_forge (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat)
    (h : ∀ q, req ≠ .forge q) : noTreeReply rt req S fl = none := by
  cases req <;> simp_all [noTreeReply]

/-- And a query that does read it is refused when there is no flattening. -/
theorem noTreeReply_eq (rt : Http.Route) (q : Query) (S : Snap) (fl : Flat) (st : FState)
    (hst : S.st = .ok st) (hq : Mochi.Forge.Fast.needsTree q = true) (hf : fl.fs = none) :
    noTreeReply rt (.forge q) S fl =
      some (renderB rt (.acts [.err Mochi.Forge.Fast.noTreeMsg])) := by
  simp [noTreeReply, hst, hq, hf]

/-- The requests `readFl` answers from the flattened lines. -/
def usesFl : Req → Bool
  | .forge .files | .forge .conflicts => true
  | _ => false

/-- **`readFl` is the reply `planOn` gives, rendered by `renderB`**, for the flattened lines of
the snapshot's state. -/
theorem readFl_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) :
    readFl now rt req S fl = renderB rt (planOn now req S).reply := by
  unfold readFl
  split
  · rename_i st hst
    rw [h st hst, sayB_eq, filesFl_eq]
    simp only [planOn, forgeOn, hst, serveB, serveR, storeFree, ite_true, say]
  · rename_i st hst
    rw [h st hst, sayB_eq]
    have hc : (Flat.of st).conflicts = (conflictsF st).map fun f => (f, pathOf (srcH st) f) := by
      rw [← conflictsFl_eq]; rfl
    simp only [planOn, forgeOn, hst, serveB, say, hc]
  · rfl

theorem readFl_other (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat)
    (h : usesFl req = false) : readFl now rt req S fl = renderB rt (planOn now req S).reply := by
  unfold readFl
  split
  · simp [usesFl] at h
  · simp [usesFl] at h
  · rfl

end Mochi.Remote.Flat
