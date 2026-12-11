import Mochi.Forge.FileAt
import Mochi.Disk.TextOwn
import Mochi.Hot.BootIx

/-!
# C16-R-disk S1: a change's diff from its files' writers

The site's diff of change `c` at file `f` (`diffOfP`) places the line ops at
`f`'s key of `c` and its past, in store order. Only the changes that write the
key have any, so the diff needs just those: their ids in store order (the
mapped key table's `writersM`, which is `writersIx`), one decode each (the
mapped index's `changeAtMS`, which is `st.changes`), and the past test (the
mapped dependency tables' `pastOf`, which is `reachB` when the store order
checks out). Nothing else of the store is read.

* `diffOfI`: the diff from the writer ids, a change lookup and the past.
* **`diffOfI_eq`**: with `writersIx`'s ids and `st.changes`, it is `diffOfP`.
* `rowTextI`: a line's text through its owner (`Disk.textOwn`); `rowText_eq`:
  it is `lineTextOf st` when the store's text ids increase (`Disk.texts_own`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT expandT)

/-- `diffOfP` from the ids of the writers of `f`'s key in store order, a lookup of changes,
and the past of the change. -/
def diffOfI (ws : List ChangeId) (get : ChangeId → Option CObj) (inP : ChangeId → Bool) (o : CObj)
    (f : Nat) : Option (List (Nat × LineKind)) := do
  let p := fileKey f
  let os := (ws.filter fun i => i == o.id || inP i).filterMap get
  let st ← LinesS.placeRun (os.flatMap fun d => (Mochi.Remote.Flat.groupC d).getD p []) []
  let ins := insSet (expandT o) p
  let dels := delSet (expandT o) p
  pure (st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none)

theorem writes_expandT (o : CObj) (p : Path) :
    decide (p ∈ (expandT o : Change R).writes) = (o.edits.any fun e => LogF.cpath e == p) := by
  have : (expandT o : Change R).writes = o.edits.map LogF.cpath := by
    simp only [Change.writes, expandT, List.map_map]
    congr 1; funext e; exact LogF.thinEdit_path e
  rw [this]
  cases h : o.edits.any fun e => LogF.cpath e == p
  · simp only [decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
    intro e he hp
    have := List.any_eq_false.1 h e he
    simp [hp] at this
  · simp only [decide_eq_true_eq, List.mem_map]
    obtain ⟨e, he, hp⟩ := List.any_eq_true.1 h
    exact ⟨e, he, by simpa using hp⟩

/-- The writers of `p` among the store order `L`, filtered by `R` and looked up, are the
store's objects that write `p`, filtered by `R` on their ids. -/
theorem writers_lookup (st : FState) (I : st.Inv) (p : Path) (R : ChangeId → Bool) :
    ∀ L : List ChangeId,
      ((L.filter (Mochi.Impl.Agent.wr st · p)).filter R).filterMap (fun i => st.changes[i]?) =
        ((L.filterMap fun c => st.changes[c]?).filter fun o => o.edits.any fun e => LogF.cpath e == p).filter
          fun o => R o.id
  | [] => rfl
  | c :: L => by
    have ih := writers_lookup st I p R L
    cases hc : st.changes[c]? with
    | none =>
      have hw : Mochi.Impl.Agent.wr st c p = false := by simp [Mochi.Impl.Agent.wr, hc]
      simp only [List.filter_cons, hw, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hc, ih]
    | some o =>
      have hid : o.id = c := I.chgId c o hc
      have hw : Mochi.Impl.Agent.wr st c p = (o.edits.any fun e => LogF.cpath e == p) := by
        simp only [Mochi.Impl.Agent.wr, hc]; exact writes_expandT o p
      rw [List.filterMap_cons, hc]
      simp only [List.filter_cons, hw]
      cases hwp : o.edits.any fun e => LogF.cpath e == p
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · cases hr : R c
        · simp only [↓reduceIte, List.filter_cons, hr, hid, Bool.false_eq_true, ih]
        · simp only [↓reduceIte, List.filter_cons, hr, hid, List.filterMap_cons, hc, ih]

/-- **The diff from the writers is the site's.** -/
theorem diffOfI_eq (st : FState) (I : st.Inv) (inP : ChangeId → Bool) (o : CObj) (f : Nat) :
    diffOfI ((writersIx st).getD (fileKey f) []) (fun i => st.changes[i]?) inP o f =
      diffOfP inP (storeOfT st) (expandT o) f := by
  unfold diffOfI diffOfP
  have hoid : (expandT o).id = o.id := rfl
  simp only [hoid]
  rw [writersIx_getD, writers_lookup st I (fileKey f) (fun i => i == o.id || inP i) st.storeOrder.toList]
  have hw := writersOps inP o.id (fileKey f) (LogF.objsOf st)
  rw [Mochi.Forge.LogF.storeOfT_objs]
  rw [← hw]
  unfold LogF.objsOf
  congr 2
  rw [List.filter_map, List.flatMap_map]
  rfl

/-! ## Texts -/

/-- A line's text as the site prints it, from a text lookup. -/
def rowTextI (tx : Nat → Option ByteArray) (x : Nat) : String :=
  Api.lineText (fun y => (tx y).map (·.toList)) x

theorem rowText_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (I : st.Inv)
    (hm : Mochi.Disk.TextMono (LogF.objsOf st)) :
    rowTextI (Mochi.Disk.textOwn (fun c => st.changes[c]?) (Mochi.Disk.ownRows (LogF.objsOf st))) =
      lineTextOf st := by
  funext x
  unfold rowTextI lineTextOf
  congr 1; funext y
  rw [Mochi.Disk.texts_own h I hm y]

end Mochi.Forge.Site
