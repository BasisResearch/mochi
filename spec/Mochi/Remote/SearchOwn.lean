import Mochi.Remote.SearchFl

/-!
# Search owners without expanding the writers (C27-R)

`searchFl` built, for each file with a hit, that key's owners from its landed writers expanded whole
(`Thin.expandT` maps every edit of the change, for one key): a needle on most lines (Cove, `def`)
expanded the same large changes once per file, 6.2 s. `lopsC o p` reads a compact change's line
ops at `p` alone (`lopsC_eq`: they are `lopsAt (expandT o) p`), and `ownerAtC` keeps the compact
object, not its expansion (`ownerAtC_eq`). `searchC_eq`: the answer is `searchFl`'s; `readSrC_eq`:
the reply is `renderB` of `planOn`'s.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

/-- A compact change's line ops at `p`. -/
def lopsC (o : CObj) : Path → List Lines.Op
  | [] => []
  | k :: ks => o.edits.filterMap fun
    | .tree _ _ => none
    | .line k' ks' i r => if k' :: ks' = k :: ks then some ⟨i, r, []⟩ else none

theorem lopsC_eq (o : CObj) : ∀ p, lopsC o p = lopsAt (Thin.expandT o) p
  | [] => rfl
  | k :: ks => by
    unfold lopsC lopsAt Change.opsAt Thin.expandT
    simp only [List.filterMap_map]
    congr 1
    funext e
    cases e with
    | tree i r => simp [Thin.thinEdit]; rfl
    | line k' ks' i r =>
      by_cases h : k' :: ks' = k :: ks
      · cases h
        simp [Thin.thinEdit]; rfl
      · simp [Thin.thinEdit, h]; rfl

def ownStepC {α : Type} (v : α) (m : Std.HashMap Nat α) (o : Lines.Op) : Std.HashMap Nat α :=
  if Repo.isIns o && !m.contains o.id then m.insert o.id v else m

theorem ownStepC_get {α : Type} (v : α) (x : Nat) : ∀ (ops : List Lines.Op) (m : Std.HashMap Nat α),
    (ops.foldl (ownStepC v) m)[x]? =
      (m[x]?).or (if ops.any (fun o => o.id == x && Repo.isIns o) then some v else none)
  | [], m => by simp
  | o :: ops, m => by
    rw [List.foldl_cons, ownStepC_get v x ops, List.any_cons]
    unfold ownStepC
    by_cases hi : Repo.isIns o = true
    · by_cases hc : m.contains o.id = true
      · have hx : o.id = x → (m[x]?).isSome := fun h => by
          subst h; rw [Std.HashMap.contains_eq_isSome_getElem?] at hc; exact hc
        simp only [hi, hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
        by_cases ho : o.id = x
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hx ho)
          simp [hw]
        · simp [ho]
      · simp only [hi, hc, Bool.not_false, Bool.and_self, ite_true, Std.HashMap.getElem?_insert]
        by_cases ho : o.id = x
        · subst ho
          have : m[o.id]? = none := by
            simp only [Bool.not_eq_true] at hc
            exact Std.HashMap.getElem?_eq_none_of_contains_eq_false hc
          simp [this, hi]
        · simp [ho]
    · simp only [Bool.not_eq_true] at hi
      simp [hi]

/-- For each line id inserted at `p`, the first of `os` inserting it, kept compact. -/
def ownerAtC (os : List CObj) (p : Path) : Std.HashMap Nat CObj :=
  os.foldl (fun m o => (lopsC o p).foldl (ownStepC o) m) ∅

theorem ownerAtC_get (p : Path) (x : Nat) : ∀ (os : List CObj) (m : Std.HashMap Nat CObj),
    (os.foldl (fun m o => (lopsC o p).foldl (ownStepC o) m) m)[x]? =
      (m[x]?).or (os.find? fun o => Repo.insertsB (Thin.expandT o) p x)
  | [], m => by simp
  | o :: os, m => by
    rw [List.foldl_cons, ownerAtC_get p x os, ownStepC_get, List.find?_cons, lopsC_eq]
    unfold Repo.insertsB
    cases (lopsAt (Thin.expandT o) p).any (fun o => o.id == x && Repo.isIns o) <;> cases m[x]? <;> rfl

theorem ownerAtC_eq (os : List CObj) (p : Path) (x : Nat) :
    (ownerAtC os p)[x]?.map Thin.expandT = (ownerAt (os.map Thin.expandT) p)[x]? := by
  unfold ownerAtC ownerAt
  rw [ownerAtC_get, ownerAt_get]
  simp only [Std.HashMap.getElem?_empty, Option.none_or, List.find?_map]
  rfl

/-- A key's landed writers, compact. -/
def writersC (bx : Bix) (p : Path) : List CObj :=
  (bx.W.getD p []).filter fun o => bx.mainS.contains o.id

theorem writersC_map (bx : Bix) (p : Path) : (writersC bx p).map Thin.expandT = landedWritersB bx p := rfl

/-- The hits in one live file, owners kept compact. -/
def fileHitsC (st : FState) (fl : Flat) (bx : Bix) (n : String) (x : Nat × List String) : List Views.Hit :=
  match fl.docs.getD x.1 none with
  | none => []
  | some d =>
    let ms := d.filter fun l => occursF n (lineTextF st l)
    if ms.isEmpty then [] else
    let O := ownerAtC (writersC bx (fileKey x.1)) (fileKey x.1)
    ms.filterMap fun l => O[l]?.map fun o => ⟨x.1, x.2, l, o.id⟩

theorem fileHitsC_eq (st : FState) (fl : Flat) (bx : Bix) (n : String) (x : Nat × List String) :
    fileHitsC st fl bx n x = fileHitsFl st fl bx n x := by
  unfold fileHitsC fileHitsFl
  cases fl.docs.getD x.1 none with
  | none => rfl
  | some d =>
    simp only
    split
    · rfl
    · apply filterMap_congr' _
      intro l _
      rw [← writersC_map, ← ownerAtC_eq, Option.map_map]
      rfl

def searchC (st : FState) (fl : Flat) (bx : Bix) (n : String) : Answer :=
  .search n ((fl.fs.getD []).filter fun x => occursF n (Cli.pathStr x.2))
    (((fl.fs.getD []).flatMap (fileHitsC st fl bx n)).map (hitOut (srcH st)))

theorem searchC_eq (st : FState) (fl : Flat) (bx : Bix) (n : String) :
    searchC st fl bx n = searchFl st fl bx n := by
  have e : fileHitsC st fl bx n = fileHitsFl st fl bx n := funext (fileHitsC_eq st fl bx n)
  unfold searchC searchFl
  rw [e]

def readSrC (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bx : Bix) : ByteArray :=
  match req, S.st with
  | .forge (.search n), .ok st => sayB rt (encode (searchC st fl bx n) ++ "\n").toUTF8
  | _, _ => readSr now rt req S fl bx

/-- **`readSrC` is the reply `planOn` gives, rendered by `renderB`.** -/
theorem readSrC_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bx : Bix)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) (hb : ∀ st, S.st = .ok st → bx = Bix.of st) :
    readSrC now rt req S fl bx = renderB rt (planOn now req S).reply := by
  rw [← readSr_eq now rt req S fl bx h hb]
  unfold readSrC readSr
  split
  · rename_i hst
    rw [searchC_eq, hst]
  · rfl

end Mochi.Remote.Flat
