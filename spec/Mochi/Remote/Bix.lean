import Mochi.Remote.FlatReads
import Mochi.Remote.HeadCk

/-!
# Blame from a per-key writers index (C27-R)

`BlameF.landedWriters st p` scanned every edit of every stored change for the key `p` on each
blame (Cove: 3.8M line ops, 0.6 to 0.9 s a blame). `Bix.of st` groups the compact objects by the
keys they write, once per snapshot (`writersOf_get`: a key's entry is the objects writing it, in
store order), and keeps the set of landed ids; `landedWritersB_eq`: a key's landed writers read
from it are `landedWriters`. `readBl_eq`: the reply is `renderB` of `planOn`'s whenever the
flattened lines and the index are those of the snapshot's state.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

/-- The keys a compact change writes, each once. -/
def keysOf (o : CObj) : List Path := (o.edits.map cpath).eraseDups

def insW (o : CObj) (m : Std.HashMap Path (List CObj)) (k : Path) : Std.HashMap Path (List CObj) :=
  m.insert k (o :: m.getD k [])

theorem insW_keys (o : CObj) (p : Path) : ∀ (ks : List Path) (m : Std.HashMap Path (List CObj)),
    (ks.eraseDups.foldl (insW o) m).getD p [] = if p ∈ ks then o :: m.getD p [] else m.getD p []
  | [], m => by simp
  | k :: ks, m => by
    rw [List.eraseDups_cons, List.foldl_cons]
    have ih := insW_keys o p (ks.filter fun b => !b == k) (insW o m k)
    rw [ih]
    unfold insW
    rw [Std.HashMap.getD_insert]
    by_cases hk : k = p
    · subst hk
      simp
    · have hk' : (k == p) = false := by simpa using hk
      simp only [hk', Bool.false_eq_true, ite_false, List.mem_filter, List.mem_cons]
      by_cases hp : p ∈ ks
      · have : (!p == k) = true := by simpa using fun h => hk h.symm
        simp [hp, this]
      · simp [hp, Ne.symm hk]
termination_by ks => ks.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Every compact object under each key it writes, in store order. -/
def writersOf (os : List CObj) : Std.HashMap Path (List CObj) :=
  os.foldr (fun o m => (keysOf o).foldl (insW o) m) {}

theorem writersOf_get (p : Path) : ∀ os : List CObj,
    (writersOf os).getD p [] = os.filter fun o => o.edits.any fun e => cpath e == p
  | [] => by simp [writersOf]
  | o :: os => by
    unfold writersOf
    rw [List.foldr_cons, keysOf, insW_keys]
    have ih := writersOf_get p os
    unfold writersOf at ih
    rw [ih, List.filter_cons]
    have hiff : (p ∈ o.edits.map cpath) ↔ ((o.edits.any fun e => cpath e == p) = true) := by
      simp only [List.mem_map, List.any_eq_true, beq_iff_eq]
    by_cases hp : (o.edits.any fun e => cpath e == p) = true
    · simp [hiff.2 hp, hp]
    · have hn : p ∉ o.edits.map cpath := fun h => hp (hiff.1 h)
      simp [hn, hp]

/-- The writers index of a loaded state. -/
structure Bix where
  n : Nat
  m : Nat
  W : Std.HashMap Path (List CObj)
  mainS : Std.HashSet ChangeId

def Bix.of (st : FState) : Bix :=
  ⟨st.storeOrder.size, st.main.size, writersOf (objsOf st), Std.HashSet.ofList st.main.toList⟩

def Bix.none : Bix := ⟨0, 0, {}, {}⟩

def Bix.fits (bx : Bix) (st : FState) : Bool := bx.n == st.storeOrder.size && bx.m == st.main.size

def landedWritersB (bx : Bix) (p : Path) : List (Change R) :=
  ((bx.W.getD p []).filter fun o => bx.mainS.contains o.id).map Thin.expandT

theorem landedWritersB_eq (st : FState) (p : Path) : landedWritersB (Bix.of st) p = landedWriters st p := by
  unfold landedWritersB landedWriters Bix.of
  simp only [writersOf_get, List.filter_filter]

def blameB (st : FState) (bx : Bix) (f : Nat) : Option (List Repo.Hunk) :=
  Forge.Fast.blameIx (srcH st) ((landedWritersB bx (fileKey f)).foldl Forge.Fast.addOwner ∅) f

theorem blameB_eq (st : FState) (f : Nat) : blameB st (Bix.of st) f = blameF st f := by
  unfold blameB blameF; rw [landedWritersB_eq]

/-! ## The owner index of one key -/

def ownStep (c : Change R) (m : Std.HashMap Nat (Change R)) (o : Lines.Op) : Std.HashMap Nat (Change R) :=
  if Repo.isIns o && !m.contains o.id then m.insert o.id c else m

/-- For each line id inserted at `p`, the first of `ws` inserting it. -/
def ownerAt (ws : List (Change R)) (p : Path) : Std.HashMap Nat (Change R) :=
  ws.foldl (fun m c => (lopsAt c p).foldl (ownStep c) m) ∅

theorem ownStep_get (c : Change R) (x : Nat) : ∀ (ops : List Lines.Op) (m : Std.HashMap Nat (Change R)),
    (ops.foldl (ownStep c) m)[x]? =
      (m[x]?).or (if ops.any (fun o => o.id == x && Repo.isIns o) then some c else none)
  | [], m => by simp
  | o :: ops, m => by
    rw [List.foldl_cons, ownStep_get c x ops, List.any_cons]
    unfold ownStep
    by_cases hi : Repo.isIns o = true
    · by_cases hc : m.contains o.id = true
      · have hx : o.id = x → (m[x]?).isSome := fun h => by
          subst h; rw [Std.HashMap.contains_eq_isSome_getElem?] at hc; exact hc
        simp only [hi, hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
        by_cases ho : o.id = x
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hx ho)
          simp [hv]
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

theorem ownerAt_get (p : Path) (x : Nat) : ∀ (ws : List (Change R)) (m : Std.HashMap Nat (Change R)),
    (ws.foldl (fun m c => (lopsAt c p).foldl (ownStep c) m) m)[x]? =
      (m[x]?).or (ws.find? fun c => Repo.insertsB c p x)
  | [], m => by simp
  | c :: ws, m => by
    rw [List.foldl_cons, ownerAt_get p x ws, ownStep_get, List.find?_cons]
    unfold Repo.insertsB
    cases hc : (lopsAt c p).any (fun o => o.id == x && Repo.isIns o) <;> cases m[x]? <;> rfl

theorem ownerAt_eq (ws : List (Change R)) (p : Path) (x : Nat) :
    (ownerAt ws p)[x]? = (ws.foldl Forge.Fast.addOwner ∅)[(p, x)]? := by
  unfold ownerAt
  rw [ownerAt_get, Forge.Fast.fold_get]
  simp only [Std.HashMap.getElem?_empty, Option.none_or]
  congr 1
  funext c
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Forge.Fast.mem_insKeys]

/-- Blame of a live file: its lines kept, its key's owners from its writers' ops at the key. -/
def blameP (fl : Flat) (bx : Bix) (f : Nat) : Option (List Repo.Hunk) := do
  let d ← fl.docs.getD f none
  let O := ownerAt (landedWritersB bx (fileKey f)) (fileKey f)
  let owned ← d.mapM fun x => O[x]?.map (x, ·)
  pure (Repo.group owned)

theorem blameP_eq (st : FState) {q : String} {f : Nat} (h : resolve (srcH st) q = some f) :
    blameP (Flat.of st) (Bix.of st) f = blameB st (Bix.of st) f := by
  obtain ⟨fs, hfs, hf⟩ := resolve_live st h
  unfold blameP blameB Forge.Fast.blameIx
  rw [docs_live st hfs hf]
  cases (srcH st).doc f with
  | none => rfl
  | some d =>
    simp only [bind, Option.bind]
    rw [HeadCk.mapM_congr' d (fun x _ => by rw [ownerAt_eq])]

def usesBl : Req → Bool
  | .forge (.blame _) => true
  | _ => false

def readBl (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bx : Bix) : ByteArray :=
  match req, S.st with
  | .forge (.blame q), .ok st => sayB rt (encode (match resolveFl fl q with
      | none => .noFile q
      | some f => .blame q f ((blameP fl bx f).map (·.map (hunkOut (srcH st).text)))) ++ "\n").toUTF8
  | _, _ => readFl2 now rt req S fl

/-- **`readBl` is the reply `planOn` gives, rendered by `renderB`.** -/
theorem readBl_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bx : Bix)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) (hb : ∀ st, S.st = .ok st → bx = Bix.of st) :
    readBl now rt req S fl bx = renderB rt (planOn now req S).reply := by
  unfold readBl
  split
  · rename_i q st hst
    rw [h st hst, hb st hst, sayB_eq, resolveFl_eq]
    simp only [planOn, forgeOn, hst, serveB, say]
    congr 4
    cases hq : resolve (srcH st) q with
    | none => rfl
    | some f => simp only [blameP_eq st hq, blameB_eq]
  · exact readFl2_eq now rt _ S fl h

end Mochi.Remote.Flat
