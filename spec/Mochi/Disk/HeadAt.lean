import Mochi.Impl.Fast.Store
import Mochi.Impl.Fast.Cli
import Mochi.Hot.KeyEnv

/-!
# C27-S3 r4: the head at one key, from that key's writers on main

The loaded state keeps the head of every key (`FState.head`); a landing applies
its own ops at each key it writes (`headApply`), or, on a linear history, takes
its snapshot, which is the previous head with the same ops applied. So the head
at `p` should be the empty value at `p` with the own ops of the changes on main
that write `p` applied in landing order (`headFold`). This file states it; the
check `mmapcheck headfold` compares the two at every key of Mochi and Cove before
the proof (`headFold_eq`, next) is written.
-/

namespace Mochi.Disk

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- The head at `p`: `p`'s writers on main, in landing order, their own ops applied. -/
def headFold (st : FState) (p : Path) : FRC :=
  st.main.foldl (fun h i => if p ∈ st.writesOf i then st.applyOwn i p h else h) (FRC.empty p)

/-! ## (a) The tree key

`applyTree` uses no environment, so at the tree key the head is, outright, the
tree's own ops of the changes on main applied in landing order (`headTree`),
and `headFold` at `[]` is that (`headFold_tree`). The invariant over replay:
`TInv`; `load_tree`. -/

/-- The head at the tree key: each change on main's tree ops, in landing order. -/
def headTree (st : FState) : FRC :=
  st.main.foldl (fun h i => FRC.applyTree (st.treeOps.getD i #[]) h) (FRC.empty [])

/-- Is a tree value. -/
def IsTree : FRC → Prop
  | .tree .. => True
  | .lines _ => False

theorem applyTree_isTree (l : Array Tree.Op) (r : FRC) : IsTree (FRC.applyTree l r) := by
  unfold FRC.applyTree; trivial

theorem applyTree_nil {r : FRC} (h : IsTree r) : FRC.applyTree #[] r = r := by
  cases r with
  | tree o hs => rfl
  | lines _ => cases h

theorem foldl_isTree (st : FState) : ∀ (l : List ChangeId) (r : FRC), IsTree r →
    IsTree (l.foldl (fun h i => FRC.applyTree (st.treeOps.getD i #[]) h) r)
  | [], _, h => h
  | i :: l, r, _ => by rw [List.foldl_cons]; exact foldl_isTree st l _ (applyTree_isTree _ _)

theorem headTree_isTree (st : FState) : IsTree (headTree st) := by
  unfold headTree; rw [← Array.foldl_toList]; exact foldl_isTree st _ _ trivial

theorem not_writes_tree {st : FState} {i : ChangeId} (h : ([] : Path) ∉ st.writesOf i) :
    st.treeOps.getD i #[] = #[] := by
  unfold FState.writesOf at h
  by_cases he : (st.treeOps.getD i #[]).isEmpty
  · exact Array.isEmpty_iff.1 he
  · simp [he] at h

/-- The step `headFold` takes at the tree key is `applyTree` of the change's tree ops. -/
theorem step_tree {st : FState} {i : ChangeId} {r : FRC} (hr : IsTree r) :
    (if ([] : Path) ∈ st.writesOf i then st.applyOwn i [] r else r) = FRC.applyTree (st.treeOps.getD i #[]) r := by
  split
  · rfl
  · rename_i h; rw [not_writes_tree h, applyTree_nil hr]

theorem headFold_tree (st : FState) : headFold st [] = headTree st := by
  unfold headFold headTree
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (l : List ChangeId) (r : FRC), IsTree r →
      l.foldl (fun h i => if ([] : Path) ∈ st.writesOf i then st.applyOwn i [] h else h) r =
      l.foldl (fun h i => FRC.applyTree (st.treeOps.getD i #[]) h) r from this _ _ trivial
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons i l ih =>
    intro r hr
    rw [List.foldl_cons, List.foldl_cons, step_tree hr]
    exact ih _ (applyTree_isTree _ _)

/-- `get` after inserting `f q` at each `q` of `L`. -/
theorem get_foldl_insert (f : Path → FRC) (p : Path) : ∀ (L : List Path) (m : PMapF),
    (L.foldl (fun m q => m.insert q (f q)) m).get p = if p ∈ L then f p else m.get p
  | [], m => by simp
  | q :: L, m => by
    rw [List.foldl_cons, get_foldl_insert f p L]
    unfold PMapF.get
    rw [Std.HashMap.getD_insert]
    by_cases hp : p ∈ L
    · simp [hp]
    · by_cases h : q = p
      · subst h; simp
      · have : (q == p) = false := by simp [h]
        simp [this, hp, Ne.symm h]

/-- The invariant: the head at `[]` is `headTree`, the linear head's snapshot
agrees with it there, and every change on main is stored. -/
structure TInv (st : FState) : Prop where
  head : st.head.get [] = headTree st
  lin : ∀ h, st.headIs = some h → st.snapAt h [] = st.head.get []
  reg : ∀ c ∈ st.main.toList, st.changes.contains c = true

theorem tinv_default (os : FObjs) : TInv { (default : FState) with objs := os } := by
  refine ⟨?_, ?_, ?_⟩
  · show ({} : PMapF).get [] = headTree _
    unfold headTree; simp [PMapF.get, FRC.empty]; rfl
  · intro h hh; cases hh
  · intro c hc
    have e : ({ (default : FState) with objs := os }).main.toList = [] := rfl
    rw [e] at hc; cases hc

theorem headTree_push (st : FState) (c : ChangeId) :
    headTree { st with main := st.main.push c } = FRC.applyTree (st.treeOps.getD c #[]) (headTree st) := by
  unfold headTree; simp

theorem submit_facts {st st' : FState} {o : CObj} (h : st.submit o = some st') :
    st.changes.contains o.id = false ∧ st'.head = st.head ∧ st'.main = st.main ∧ st'.snaps = st.snaps ∧
    st'.headIs = st.headIs ∧ (∃ t, st'.treeOps = st.treeOps.insert o.id t) ∧
    st'.changes = st.changes.insert o.id o := by
  unfold FState.submit at h
  split at h
  · cases h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hc, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩

/-- The state after landing `i` (change `o`). -/
def landed (st : FState) (i : ChangeId) (o : CObj) : FState :=
  { st with
    main := st.main.push i
    mainSet := st.mainSet.insert i
    snaps := st.snaps.insert i (st.landMap i o.deps)
    head := (st.landHead i o.deps (st.landMap i o.deps)).1
    headIs := (st.landHead i o.deps (st.landMap i o.deps)).2 }

theorem land_facts {st st' : FState} {i : ChangeId} (h : st.land i = some st') :
    ∃ o, st.changes[i]? = some o ∧ st' = landed st i o := by
  unfold FState.land at h
  cases ho : st.changes[i]? with
  | none => rw [ho] at h; cases h
  | some o =>
    rw [ho] at h
    simp only [Option.bind_some, bind, Option.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Option.some.injEq, pure] at h
        exact ⟨o, rfl, h.symm⟩

theorem foldl_tree_congr {st st' : FState} : ∀ (l : List ChangeId),
    (∀ i ∈ l, st'.treeOps.getD i #[] = st.treeOps.getD i #[]) → ∀ r : FRC,
    l.foldl (fun h i => FRC.applyTree (st'.treeOps.getD i #[]) h) r =
      l.foldl (fun h i => FRC.applyTree (st.treeOps.getD i #[]) h) r
  | [], _, _ => rfl
  | i :: l, ht, r => by
    rw [List.foldl_cons, List.foldl_cons, ht i List.mem_cons_self]
    exact foldl_tree_congr l (fun j hj => ht j (List.mem_cons_of_mem _ hj)) _

theorem headTree_congr {st st' : FState} (hm : st'.main = st.main)
    (ht : ∀ i ∈ st.main.toList, st'.treeOps.getD i #[] = st.treeOps.getD i #[]) : headTree st' = headTree st := by
  unfold headTree
  rw [hm, ← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_tree_congr _ ht _

theorem tinv_submit {st st' : FState} {o : CObj} (I : TInv st) (h : st.submit o = some st') : TInv st' := by
  obtain ⟨hc, hh, hm, hs, hi, ⟨t, ht⟩, hch⟩ := submit_facts h
  have hT : headTree st' = headTree st := headTree_congr hm (fun i hi' => by
    rw [ht, Std.HashMap.getD_insert]
    have hne : (o.id == i) = false := by
      have := I.reg i hi'
      simp only [beq_eq_false_iff_ne]; intro e; subst e; rw [hc] at this; cases this
    simp [hne])
  refine ⟨by rw [hh, hT, I.head], fun x hx => ?_, fun c hc' => ?_⟩
  · rw [hi] at hx
    unfold FState.snapAt; rw [hs, hh]; exact I.lin x hx
  · rw [hm] at hc'; rw [hch, Std.HashMap.contains_insert]; simp [I.reg c hc']

theorem headTree_landed (st : FState) (i : ChangeId) (o : CObj) :
    headTree (landed st i o) = FRC.applyTree (st.treeOps.getD i #[]) (headTree st) := by
  unfold headTree landed; simp

theorem headApply_tree {st : FState} {i : ChangeId} (I : TInv st) :
    (st.headApply i).get [] = FRC.applyTree (st.treeOps.getD i #[]) (headTree st) := by
  unfold FState.headApply
  have ht : IsTree (st.head.get []) := by rw [I.head]; exact headTree_isTree st
  rw [get_foldl_insert (fun p => st.applyOwn i p (st.head.get p)), step_tree ht, I.head]

theorem landMap1_tree {st : FState} {i d : ChangeId} (I : TInv st) (hd : st.headIs = some d) :
    (st.landMap i [d]).get [] = FRC.applyTree (st.treeOps.getD i #[]) (headTree st) := by
  have hl := I.lin d hd
  rw [I.head] at hl
  show ((st.writesOf i).foldl (fun (m : PMapF) (p : Path) => m.insert p (st.applyOwn i p (st.snapAt d p)))
    (st.snaps.getD d {})).get [] = _
  rw [get_foldl_insert (fun p => st.applyOwn i p (st.snapAt d p)),
    show (st.snaps.getD d {}).get [] = st.snapAt d [] from rfl, hl]
  exact step_tree (headTree_isTree st)

theorem landMap0_tree {st : FState} {i : ChangeId} (I : TInv st) (he : st.main.isEmpty = true) :
    (st.landMap i []).get [] = FRC.applyTree (st.treeOps.getD i #[]) (headTree st) := by
  have h0 : headTree st = FRC.empty [] := by
    unfold headTree; rw [Array.isEmpty_iff.1 he]; rfl
  show ((([] : List ChangeId).flatMap (fun d => (st.snaps.getD d {}).toList.map (·.1)) ++ st.writesOf i).eraseDups.foldl
      (fun (m : PMapF) (p : Path) => m.insert p (st.applyOwn i p (st.mergeSnaps p []))) {}).get [] = _
  rw [get_foldl_insert (fun p => st.applyOwn i p (st.mergeSnaps p [])), h0]
  have hmem : (([] : Path) ∈ (([] : List ChangeId).flatMap (fun d => (st.snaps.getD d {}).toList.map (·.1)) ++
      st.writesOf i).eraseDups) ↔ ([] : Path) ∈ st.writesOf i := by
    rw [List.mem_eraseDups]; simp
  have e : ({} : PMapF).get [] = FRC.empty [] := by simp [PMapF.get]
  have ht : IsTree (FRC.empty []) := trivial
  rw [e, ← step_tree (st := st) (i := i) ht]
  by_cases h : ([] : Path) ∈ st.writesOf i
  · rw [if_pos (hmem.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hmem.1 h')), if_neg h]

theorem tinv_land {st st' : FState} {i : ChangeId} (I : TInv st) (h : st.land i = some st') : TInv st' := by
  obtain ⟨o, ho, rfl⟩ := land_facts h
  have hreg : ∀ c ∈ (landed st i o).main.toList, (landed st i o).changes.contains c = true := by
    intro c hc
    simp only [landed, Array.toList_push, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact I.reg c hc
    · show st.changes.contains c = true
      rw [Std.HashMap.contains_eq_isSome_getElem?, ho]; rfl
  have hT := headTree_landed st i o
  -- the new head and headIs, by the cases of `landHead`
  have key : ((st.landHead i o.deps (st.landMap i o.deps)).1.get [] =
        FRC.applyTree (st.treeOps.getD i #[]) (headTree st)) ∧
      (∀ x, (st.landHead i o.deps (st.landMap i o.deps)).2 = some x →
        x = i ∧ (st.landHead i o.deps (st.landMap i o.deps)).1 = st.landMap i o.deps) := by
    unfold FState.landHead
    split
    next _ _ d0 d1 hdeps hhd =>
      split
      next heq =>
        have : d0 = d1 := by simpa using heq
        subst this
        rw [hdeps]
        exact ⟨landMap1_tree I hhd, fun x hx => ⟨by cases hx; rfl, rfl⟩⟩
      next => exact ⟨headApply_tree I, fun x hx => by cases hx⟩
    next _ _ hdeps hhd =>
      split
      next he =>
        rw [hdeps]
        exact ⟨landMap0_tree I he, fun x hx => ⟨by cases hx; rfl, rfl⟩⟩
      next => exact ⟨headApply_tree I, fun x hx => by cases hx⟩
    · exact ⟨headApply_tree I, fun x hx => by cases hx⟩
  refine ⟨?_, ?_, hreg⟩
  · show (st.landHead i o.deps (st.landMap i o.deps)).1.get [] = headTree (landed st i o)
    rw [hT, key.1]
  · intro x hx
    obtain ⟨rfl, hm⟩ := key.2 x hx
    show ((st.snaps.insert x (st.landMap x o.deps)).getD x {}).get [] = (st.landHead x o.deps (st.landMap x o.deps)).1.get []
    rw [hm, Std.HashMap.getD_insert_self]

theorem tinv_log {st : FState} (I : TInv st) (lg : List (Record Cli.Hash)) : TInv { st with log := lg } :=
  ⟨I.head, I.lin, I.reg⟩

theorem tinv_replay {st st' : FState} {r : Record Cli.Hash} (I : TInv st) (hr : FState.replay st r = .ok st') :
    TInv st' := by
  cases r with
  | submit hh =>
    unfold FState.replay at hr
    cases hg : FObjs.getObj cobjC st.objs hh with
    | none => simp [hg] at hr
    | some o =>
      simp only [hg] at hr
      cases hs : FState.submit o st with
      | none => simp [hs] at hr
      | some s1 => simp only [hs] at hr; cases hr; exact tinv_log (tinv_submit I hs) _
  | land c =>
    simp only [FState.replay] at hr
    cases hl : FState.land c st with
    | none => simp [hl] at hr
    | some s1 => simp only [hl] at hr; cases hr; exact tinv_log (tinv_land I hl) _

theorem tinv_replays : ∀ (rs : List (Record Cli.Hash)) {st st' : FState}, TInv st →
    rs.foldlM FState.replay st = .ok st' → TInv st'
  | [], _, _, h, hr => by cases hr; exact h
  | r :: rs, st, st', h, hr => by
    simp only [List.foldlM_cons] at hr
    cases h1 : FState.replay st r with
    | error e => rw [h1] at hr; cases hr
    | ok s => rw [h1] at hr; exact tinv_replays rs (tinv_replay h h1) hr

/-- **(a) On a loaded state, the head at the tree key is `headFold`**: its
changes on main, their tree ops applied in landing order. -/
theorem load_tree {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) :
    st.head.get [] = headFold st [] := by
  obtain ⟨os, rs, -, -, -, hf⟩ := load_ok h
  rw [headFold_tree]
  exact (tinv_replays rs (tinv_default os) hf).head

end Mochi.Disk
