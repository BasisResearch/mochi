import Mochi.Forge.SiteHunk
import Mochi.Remote.SearchG

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT expandT)

/-! ## The spec -/

/-- The placed lines of file `f` in change `c`'s own snapshot (its past and itself), as in
`diffOf`: each line with whether it is live. -/
def placedAt (S : List (Change R)) (c : Change R) (f : Nat) : Option (List (Nat × Bool)) :=
  let p := fileKey f
  let past := S.filter fun d => d.id == c.id || reachB (depPairs S) c.id d.id
  LinesS.placeRun (past.flatMap fun d => lopsAt d p) []

/-- **File `f` at change `c`**: the live lines of `c`'s own snapshot of it, in order. -/
def fileAt (S : List (Change R)) (c : Change R) (f : Nat) : Option (List Nat) :=
  (placedAt S c f).map fun st => st.filterMap fun (x, live) => if live then some x else none

theorem diffOf_placed (S : List (Change R)) (c : Change R) (f : Nat) :
    diffOf S c f = (placedAt S c f).map fun st =>
      st.filterMap fun (x, live) =>
        if (insSet c (fileKey f)).contains x then (if live then some (x, LineKind.added) else none)
        else if (delSet c (fileKey f)).contains x then some (x, .removed)
        else if live then some (x, .kept) else none := by
  unfold diffOf placedAt
  dsimp only
  cases LinesS.placeRun _ [] <;> rfl

/-- **The diff's new side is the file at the change**: the rows of `c`'s diff of `f` that are
not removed are the file's lines at `c`, but for a line `c` deletes and does not insert (on a
well-formed history such a line is dead in `c`'s snapshot, so there is none). With
`hunkS_sublist`, the viewer's hunks plus the file's lines between them are the whole diff. -/
theorem diffOf_new (S : List (Change R)) (c : Change R) (f : Nat) :
    (diffOf S c f).map (fun ls => (ls.filter fun r => r.2 != .removed).map (·.1)) =
      (fileAt S c f).map fun xs => xs.filter fun x =>
        (insSet c (fileKey f)).contains x || !(delSet c (fileKey f)).contains x := by
  rw [diffOf_placed]; unfold fileAt
  cases placedAt S c f with
  | none => rfl
  | some st =>
    simp only [Option.map_some]
    congr 1
    induction st with
    | nil => rfl
    | cons q st ih =>
      obtain ⟨x, live⟩ := q
      simp only [List.filterMap_cons]
      by_cases hi : (insSet c (fileKey f)).contains x <;>
      by_cases hd : (delSet c (fileKey f)).contains x <;>
      cases live <;> simp_all [LineKind.added, LineKind.removed]

/-! ## Fast: from the writers of the file's key -/

/-- The edges of the store, from its objects (`depPairsO_eq`). -/
def depPairsO (os : List CObj) : List (ChangeId × ChangeId) := os.flatMap fun o => o.deps.map (o.id, ·)

theorem depPairsO_eq (st : FState) : depPairsO (LogF.objsOf st) = depPairs (storeOfT st) := by
  rw [LogF.storeOfT_objs]
  unfold depPairsO depPairs
  simp only [List.flatMap_map]; rfl

/-- `placedAt` from the writers of `f`'s key with their line-op groups (`W`, as the daemon's
`BixG.W`), the past as a set of reachable ids. -/
def placedAtW (W : Std.HashMap Path (List (CObj × Mochi.Remote.Flat.Groups))) (inP : ChangeId → Bool)
    (cid : ChangeId) (f : Nat) : Option (List (Nat × Bool)) :=
  let p := fileKey f
  let ws := (W.getD p []).filter fun d => d.1.id == cid || inP d.1.id
  LinesS.placeRun (ws.flatMap fun d => d.2.getD p []) []

/-- A change that does not write `p` has no line ops there. -/
theorem lopsC_nil (o : CObj) (p : Path) (h : (o.edits.any fun e => LogF.cpath e == p) = false) :
    Mochi.Remote.Flat.lopsC o p = [] := by
  cases p with
  | nil => rfl
  | cons k ks =>
    unfold Mochi.Remote.Flat.lopsC
    rw [List.filterMap_eq_nil_iff]
    intro e he
    cases e with
    | tree _ _ => rfl
    | line k' ks' i r =>
      simp only [List.any_eq_false] at h
      have := h _ he
      simp only [LogF.cpath, beq_iff_eq] at this
      simp [this]

theorem writersOps (R : ChangeId → Bool) (cid : ChangeId) (p : Path) : ∀ os : List CObj,
    (((os.filter fun o => o.edits.any fun e => LogF.cpath e == p).map fun o =>
        (o, Mochi.Remote.Flat.groupC o)).filter fun d => d.1.id == cid || R d.1.id).flatMap
        (fun d => d.2.getD p []) =
      ((os.map expandT).filter fun d => d.id == cid || R d.id).flatMap fun d => lopsAt d p
  | [] => rfl
  | a :: os => by
    have ih := writersOps R cid p os
    have hid : (expandT a).id = a.id := rfl
    by_cases hw : (a.edits.any fun e => LogF.cpath e == p) = true
    · by_cases hp : (a.id == cid || R a.id) = true
      · simp only [List.filter_cons, hw, List.map_cons, hid, hp, if_pos,
          List.flatMap_cons, Mochi.Remote.Flat.groupC_get, Mochi.Remote.Flat.lopsC_eq, ih]
      · simp only [List.filter_cons, hw, List.map_cons, hid, hp, if_pos, Bool.false_eq_true]
        simp [hp, ih]
    · have hn := lopsC_nil a p (by simpa using hw)
      rw [Mochi.Remote.Flat.lopsC_eq] at hn
      by_cases hp : (a.id == cid || R a.id) = true
      · simp only [List.filter_cons, hw, Bool.false_eq_true, List.map_cons, hid, hp, if_pos, if_neg, not_false_eq_true,
          List.flatMap_cons, hn, List.nil_append, ih]
      · have hp' : (a.id == cid || R a.id) = false := by simpa using hp
        simp only [List.map_cons, List.filter_cons, hid, hp', Bool.false_eq_true, if_false]
        simpa [hw] using ih

theorem placedAtW_eq (st : FState) (n : Nat) (o : CObj) (f : Nat) :
    placedAtW (Mochi.Remote.Flat.writersOfG (LogF.objsOf st))
      (memQ (depPairsO (LogF.objsOf st)) o.id (pastF (adjOf (depPairsO (LogF.objsOf st))) n o.id)) o.id f =
    placedAt (storeOfT st) (expandT o) f := by
  rw [depPairsO_eq, memQ_eq]
  unfold placedAtW placedAt
  have hoid : (expandT o).id = o.id := rfl
  simp only [hoid]
  generalize reachB (depPairs (storeOfT st)) o.id = R
  rw [Mochi.Remote.Flat.writersOfG_get, LogF.storeOfT_objs, writersOps]

/-! ## The answer -/

/-- Lines `a` (default 0) up to `b` (default the end) of a list. -/
def slice {α : Type} (xs : List α) (a b : Option Nat) : List α :=
  let i := a.getD 0
  (xs.drop i).take (b.getD xs.length - i)

/-- The answer for change `cid`'s file `f`: `none` if there is no change `cid` or its snapshot of
`f` does not place; else the lines of `slice` with their texts, the number of lines and the first
line's index. -/
def fileAtJ (st : FState) (cid : ChangeId) (f : Nat) (a b : Option Nat) : Option J := do
  let o ← st.changes[cid]?
  let xs ← fileAt (storeOfT st) (expandT o) f
  pure (J.obj [("change", .num cid), ("inode", .num f), ("total", .num xs.length), ("from", .num (a.getD 0)),
    ("lines", .arr ((slice xs a b).map fun x => J.obj [("id", .num x), ("text", .str (lineTextOf st x))]))])

/-- `fileAtJ` from the daemon's grouped writers (`fileAtJF_eq`). -/
def fileAtJF (st : FState) (bg : Mochi.Remote.Flat.BixG) (cid : ChangeId) (f : Nat) (a b : Option Nat) : Option J := do
  let o ← st.changes[cid]?
  let es := depPairsO (LogF.objsOf st)
  let st' ← placedAtW bg.W (memQ es o.id (pastF (adjOf es) (es.length + 1) o.id)) o.id f
  let xs := st'.filterMap fun (x, live) => if live then some x else none
  pure (J.obj [("change", .num cid), ("inode", .num f), ("total", .num xs.length), ("from", .num (a.getD 0)),
    ("lines", .arr ((slice xs a b).map fun x => J.obj [("id", .num x), ("text", .str (lineTextOf st x))]))])

/-- **The daemon's answer is the spec's.** -/
theorem fileAtJF_eq (st : FState) (bg : Mochi.Remote.Flat.BixG) (h : bg = Mochi.Remote.Flat.BixG.of st)
    (cid : ChangeId) (f : Nat) (a b : Option Nat) :
    fileAtJF st bg cid f a b = fileAtJ st cid f a b := by
  subst h
  unfold fileAtJF fileAtJ
  cases st.changes[cid]? with
  | none => rfl
  | some o =>
    have := placedAtW_eq st ((depPairsO (LogF.objsOf st)).length + 1) o f
    simp only [Mochi.Remote.Flat.BixG.of, Option.bind_eq_bind, Option.bind_some] at this ⊢
    rw [this]; unfold fileAt
    cases placedAt (storeOfT st) (expandT o) f <;> rfl

end Mochi.Forge.Site
