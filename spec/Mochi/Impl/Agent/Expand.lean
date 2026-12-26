import Mochi.Forge.Api

/-!
# C13: expanding compact changes in linear time

`CObj.expandEdits` (the reference expansion of a compact change into a Level A
change) finds each edit's past by filtering every earlier edit of the change,
which is quadratic in the change's size: a base import of 40,000 lines spends
minutes there. `expandEditsF` keeps, per key, the base and the ids of the
earlier edits at that key, so each edit costs one map lookup plus the size of
its own past (which is the output). `expandEditsF_eq`: it is the reference
expansion. `storeOfF_eq`: the store it gives is the forge's (`Src.ofF`).
-/

namespace Mochi.Impl.Agent

open Std Mochi.Impl.Fast

abbrev Acc := TreeMap Path (List Nat × Array Nat) compare

def expandEditsF (base : Path → List Nat) : Acc → List CEdit → List (Edit repoRegistry)
  | _, [] => []
  | acc, e :: es =>
    -- `match`, not `getD`: the base is computed only for a key's first edit
    let x := match acc[e.key]? with
      | some x => x
      | none => (base e.key, #[])
    let past := x.1 ++ x.2.toList
    -- A tree op.s past is newest first, so one shared base per change instead of a copy
    -- per op (see `treeExp`); a line op.s is unchanged.
    let treePast := x.2.toList.reverse ++ x.1
    let ed : Edit repoRegistry := match e with
      | .tree i r => ⟨[], (⟨i, r, treePast⟩ : Tree.Op)⟩
      | .line k ks i r => ⟨k :: ks, (⟨i, r, past⟩ : Lines.Op)⟩
    ed :: expandEditsF base (acc.insert e.key (x.1, x.2.push e.id)) es

/-- `expandEditsF` as a loop (`expandEditsF_eq_TR`). -/
def expandEditsFTR (base : Path → List Nat) (acc : Acc) (es : List CEdit) : List (Edit repoRegistry) :=
  go acc es #[]
where
  go : Acc → List CEdit → Array (Edit repoRegistry) → List (Edit repoRegistry)
  | _, [], out => out.toList
  | acc, e :: es, out =>
    let x := match acc[e.key]? with
      | some x => x
      | none => (base e.key, #[])
    let past := x.1 ++ x.2.toList
    -- A tree op.s past is newest first, so one shared base per change instead of a copy
    -- per op (see `treeExp`); a line op.s is unchanged.
    let treePast := x.2.toList.reverse ++ x.1
    let ed : Edit repoRegistry := match e with
      | .tree i r => ⟨[], (⟨i, r, treePast⟩ : Tree.Op)⟩
      | .line k ks i r => ⟨k :: ks, (⟨i, r, past⟩ : Lines.Op)⟩
    go (acc.insert e.key (x.1, x.2.push e.id)) es (out.push ed)

theorem expandEditsFTR_go (base : Path → List Nat) : ∀ (acc : Acc) (es : List CEdit) (out : Array (Edit repoRegistry)),
    expandEditsFTR.go base acc es out = out.toList ++ expandEditsF base acc es
  | _, [], out => by simp [expandEditsFTR.go, expandEditsF]
  | acc, e :: es, out => by
    simp only [expandEditsFTR.go, expandEditsF, expandEditsFTR_go base _ es]
    simp

@[csimp] theorem expandEditsF_eq_TR : @expandEditsF = @expandEditsFTR := by
  funext base acc es; simp [expandEditsFTR, expandEditsFTR_go]

/-- The accumulator holds, per key, the base and the earlier edits' ids. -/
def AccOK (base : Path → List Nat) (acc : Acc) (done : List CEdit) : Prop :=
  ∀ k, (acc.getD k (base k, #[])).1 = base k ∧
    (acc.getD k (base k, #[])).2.toList = (done.filter (·.key == k)).map (·.id)

theorem getD_insert_acc (acc : Acc) (k q : Path) (v d : List Nat × Array Nat) :
    (acc.insert k v).getD q d = if k = q then v else acc.getD q d := by
  rw [TreeMap.getD_insert]; simp only [compare_eq_iff_eq]

theorem expandEditsF_eq (o : CObj) (base : Path → List Nat) :
    ∀ (es done : List CEdit) (acc : Acc), AccOK base acc done →
      expandEditsF base acc es = o.expandEdits base done es
  | [], _, _, _ => rfl
  | e :: es, done, acc, h => by
    unfold expandEditsF CObj.expandEdits
    have hm : (match acc[e.key]? with | some x => x | none => (base e.key, #[])) =
        acc.getD e.key (base e.key, #[]) := by
      rw [TreeMap.getD_eq_getD_getElem?]; cases acc[e.key]? <;> rfl
    simp only [hm]
    have hx := h e.key
    have hpast : (acc.getD e.key (base e.key, #[])).1 ++ (acc.getD e.key (base e.key, #[])).2.toList =
        base e.key ++ (done.filter (·.key == e.key)).map (·.id) := by rw [hx.1, hx.2]
    -- and the tree branch's, which takes the same two parts the other way round
    have htpast : (acc.getD e.key (base e.key, #[])).2.toList.reverse ++
        (acc.getD e.key (base e.key, #[])).1 =
        ((done.filter (·.key == e.key)).map (·.id)).reverse ++ base e.key := by rw [hx.1, hx.2]
    simp only [hpast, htpast]
    congr 1
    apply expandEditsF_eq o base es
    intro k
    rw [getD_insert_acc]
    by_cases hk : e.key = k
    · subst hk
      simp only [if_true, Array.toList_push, hx.2, hx.1, List.filter_append, List.map_append]
      simp
    · rw [if_neg hk, (h k).1, (h k).2]
      refine ⟨rfl, ?_⟩
      rw [List.filter_append, List.map_append]
      simp [hk]

/-- A compact change, expanded (as `FState.expandChange`). -/
def expandF (st : FState) (o : CObj) : Change repoRegistry :=
  ⟨o.id, o.deps, expandEditsF (st.base o.id) ∅ o.edits, o.reads, o.info⟩

theorem expandF_eq (st : FState) (o : CObj) : expandF st o = st.expandChange o := by
  unfold expandF FState.expandChange CObj.expand
  simp only
  rw [expandEditsF_eq o (st.base o.id) o.edits [] ∅ (fun k => by simp [TreeMap.getD_emptyc])]

/-- The changes of a fast state in store order, expanded. -/
def storeOfF (st : FState) : List (Change repoRegistry) :=
  st.storeOrder.toList.filterMap fun c => st.changes[c]?.map (expandF st)

theorem storeOfF_eq (st : FState) : storeOfF st = (Mochi.Forge.Api.Src.ofF st).store := by
  unfold storeOfF Mochi.Forge.Api.Src.ofF
  simp only
  congr 1
  funext c
  cases st.changes[c]? <;> simp [expandF_eq]

/-- `Src.ofF`, with the store expanded by `expandF` (the same `Src`). Built
field by field: a structure update of `Src.ofF` would compute its store. -/
def srcOfF (st : FState) : Mochi.Forge.Repo.Src :=
  ⟨storeOfF st, st.main.toList, fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines,
    (st.head.get treePath).treeOps.toList, fun x => st.texts[x]?.map (·.toList)⟩

/-- `srcOfF` with its store already expanded (`S = storeOfF st`), so a caller
that holds the store does not expand it again. -/
def srcWith (st : FState) (S : List (Change repoRegistry)) : Mochi.Forge.Repo.Src :=
  ⟨S, st.main.toList, fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines,
    (st.head.get treePath).treeOps.toList, fun x => st.texts[x]?.map (·.toList)⟩

theorem srcWith_eq (st : FState) : srcWith st (storeOfF st) = srcOfF st := rfl

theorem srcOfF_eq (st : FState) : srcOfF st = Mochi.Forge.Api.Src.ofF st := by
  have h := storeOfF_eq st
  unfold srcOfF
  rw [h]; rfl

end Mochi.Impl.Agent
