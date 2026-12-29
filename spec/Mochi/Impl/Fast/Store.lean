import Mochi.Impl.Fast.Lines
import Mochi.Impl.Fast.Diff
import Mochi.Impl.Store
import Mochi.Impl.Encode
import Mochi.Impl.Cli
import Mochi.Impl.ByteArr

/-!
# Fast store: compact changes, indexed snapshots

**Compact change objects.** A change stores each op without its past. The
`k`-th op at a key has past `sortIds (ids of the ops at that key in the
change's strict ancestors) ++ (ids of its earlier ops at that key)`, exactly
what `snapshot` builds on a view that is the change's causal past. On disk a
change is linear in its size, not quadratic, and independent of the history.

**Fast store.** `FState` mirrors `EStore`: the same landing (merge the
dependencies' snapshots, apply the change, merge into the head), with line
snapshots as `FL` and hash maps for every lookup. To be proved:
`FState.abs` (expand every change, `FL` to `LSnap`) is the reference
`EStore` reached by the same steps (`Fast/StoreProof.lean`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

/-! ## Compact changes -/

inductive CEdit where
  | tree (id : Nat) (raw : Tree.Raw)
  | line (k : String) (ks : List String) (id : Nat) (raw : Lines.Raw)
  deriving Inhabited

def CEdit.key : CEdit → Path
  | .tree .. => []
  | .line k ks .. => k :: ks

def CEdit.id : CEdit → Nat
  | .tree i _ => i
  | .line _ _ i _ => i

structure CObj where
  id : ChangeId
  deps : List ChangeId
  reads : List Path
  info : Meta
  edits : List CEdit
  /-- the texts of the lines it inserts -/
  texts : List (Nat × ByteArray)

instance : Inhabited CObj := ⟨⟨0, [], [], ⟨"", ""⟩, [], []⟩⟩

/-- The reference change object, given each key's base (the sorted ids of the
ops there in the change's strict ancestors). -/
def CObj.expandEdits (o : CObj) (base : Path → List Nat) : List CEdit → List CEdit → List (Edit repoRegistry)
  | _, [] => []
  | done, e :: es =>
    let past := base e.key ++ (done.filter (·.key == e.key)).map (·.id)
    -- A TREE op's past is newest first, so the ops of one change share one `base` instead
    -- of each holding a copy of it (see `treeExp`); a line op's is unchanged, and
    -- `editsAt_expand_tree`/`editsAt_expand_lines` say so of each.
    let treePast := ((done.filter (·.key == e.key)).map (·.id)).reverse ++ base e.key
    let ed : Edit repoRegistry := match e with
      | .tree i r => ⟨[], (⟨i, r, treePast⟩ : Tree.Op)⟩
      | .line k ks i r => ⟨k :: ks, (⟨i, r, past⟩ : Lines.Op)⟩
    ed :: o.expandEdits base (done ++ [e]) es

def CObj.expand (o : CObj) (base : Path → List Nat) : ChangeObj :=
  ⟨⟨o.id, o.deps, o.expandEdits base [] o.edits, o.reads, o.info⟩, o.texts.map BA.entL⟩

open Codec in
def cedit : Codec CEdit where
  enc
    | .tree i r => 0 :: (encNat i ++ trawC.enc r)
    | .line k ks i r => 1 :: (string.enc k ++ (list string).enc ks ++ encNat i ++ lrawC.enc r)
  dec
    | 0 :: b => do
      let (i, b) ← decNat b
      let (r, b) ← trawC.dec b
      pure (.tree i r, b)
    | 1 :: b => do
      let (k, b) ← string.dec b
      let (ks, b) ← (list string).dec b
      let (i, b) ← decNat b
      let (r, b) ← lrawC.dec b
      pure (.line k ks i r, b)
    | _ => none
  dec_enc e rest := by
    cases e <;> simp [List.append_assoc, decNat_encNat, trawC.dec_enc, lrawC.dec_enc, string.dec_enc,
      (list string).dec_enc]

open Codec in
def cobjC : Codec CObj :=
  iso (prod nat (prod (list nat) (prod (list pathC) (prod metaC
      (prod (list cedit) (list (prod nat barr)))))))
    (fun (i, d, r, m, e, t) => ⟨i, d, r, m, e, t⟩)
    (fun o => (o.id, o.deps, o.reads, o.info, o.edits, o.texts)) fun _ => rfl

/-! ## Fast snapshots per key -/

/-- A concrete snapshot at one key: the tree (expanded ops, few) or lines. -/
inductive FRC where
  | tree (ops : Array Tree.Op) (has : Std.HashSet Nat)
  | lines (s : FL)
  deriving Inhabited

namespace FRC

def empty : Path → FRC
  | [] => .tree #[] {}
  | _ :: _ => .lines FL.empty

def treeOps : FRC → Array Tree.Op
  | .tree ops _ => ops
  | .lines _ => #[]

def asLines : FRC → FL
  | .lines s => s
  | .tree .. => FL.empty

def applyTree (l : Array Tree.Op) (r : FRC) : FRC :=
  let (ops, has) := match r with
    | .tree ops has => (ops, has)
    | .lines _ => (#[], {})
  let (o, h) := l.foldl (fun (o, h) x => if h.contains x.id then (o, h)
    else (o.push x, h.insert x.id)) (ops, has)
  .tree o h

def ids : FRC → Array Nat
  | .tree ops _ => ops.map (·.id)
  | .lines s => s.ops.toArray

/-- Merge `b` into `a` at key `p`. -/
def join (E : Env) (p : Path) (a b : FRC) : FRC :=
  match p with
  | [] => applyTree b.treeOps a
  | _ :: _ => .lines (FL.join E a.asLines b.asLines)

end FRC

abbrev PMapF := Std.HashMap Path FRC

def PMapF.get (m : PMapF) (p : Path) : FRC := m.getD p (FRC.empty p)

/-! ## The fast object store

`ObjStore` with each object as a `ByteArray`. `view` is the reference store it
stands for; `put`, `get` and `getObj` commute with it (`put_view`,
`get_view`, `getObj_view`), so every `ObjStore` fact transfers. -/

structure FObjs where
  objs : List (Cli.Hash × ByteArray) := []
  deriving Inhabited

namespace FObjs

def view (s : FObjs) : ObjStore Cli.Hash := ⟨s.objs.map fun p => (p.1, p.2.toList)⟩

/-- Lookup with `ObjStore`'s equality (from `DecidableEq`). -/
def get (s : FObjs) (h : Cli.Hash) : Option ByteArray := @List.lookup _ _ instBEqOfDecidableEq h s.objs

/-- Store `b` under its hash; `none` on a collision with different bytes. -/
def put (b : Bytes) (s : FObjs) : Option (Cli.Hash × FObjs) :=
  match s.get (objHash b) with
  | some b' => if b'.toList = b then some (objHash b, s) else none
  | none => some (objHash b, ⟨(objHash b, b.toByteArray) :: s.objs⟩)

def putObj {α} (c : Codec α) (a : α) (s : FObjs) : Option (Cli.Hash × FObjs) := put (c.enc a) s

def getObj {α} (c : Codec α) (s : FObjs) (h : Cli.Hash) : Option α :=
  (s.get h).bind fun b => c.decode b.toList

theorem lookup_view (l : List (Cli.Hash × ByteArray)) (h : Cli.Hash) :
    @List.lookup _ _ instBEqOfDecidableEq h (l.map fun p => (p.1, p.2.toList)) =
      (@List.lookup _ _ instBEqOfDecidableEq h l).map (·.toList) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, b⟩ := p
    by_cases hk : h = k
    · subst hk; simp [List.lookup]
    · have : (@BEq.beq _ instBEqOfDecidableEq h k) = false := by simp [hk]
      simp only [List.map_cons, List.lookup, this, ih]

theorem get_view (s : FObjs) (h : Cli.Hash) : s.view.get h = (s.get h).map (·.toList) :=
  lookup_view s.objs h

theorem put_view (b : Bytes) (s : FObjs) :
    (s.put b).map (fun p => (p.1, p.2.view)) = ObjStore.put objHash b s.view := by
  unfold put ObjStore.put
  rw [get_view]
  cases hg : s.get (objHash b) with
  | none => simp [view, BA.toList_toByteArray]
  | some b' =>
    by_cases he : b'.toList = b
    · simp [he]
    · simp [he]

theorem putObj_view {α} (c : Codec α) (a : α) (s : FObjs) :
    (s.putObj c a).map (fun p => (p.1, p.2.view)) = ObjStore.putObj objHash c a s.view :=
  put_view _ s

theorem getObj_view {α} (c : Codec α) (s : FObjs) (h : Cli.Hash) :
    s.getObj c h = ObjStore.getObj c s.view h := by
  unfold getObj ObjStore.getObj
  rw [get_view]
  cases s.get h <;> rfl

/-- `put` through the view: success and the new store's view. -/
theorem put_some {b : Bytes} {s s' : FObjs} {h : Cli.Hash} (hp : s.put b = some (h, s')) :
    ObjStore.put objHash b s.view = some (h, s'.view) := by
  rw [← put_view, hp]; rfl

theorem put_none {b : Bytes} {s : FObjs} (hp : s.put b = none) : ObjStore.put objHash b s.view = none := by
  rw [← put_view, hp]; rfl

theorem putObj_some {α} {c : Codec α} {a : α} {s s' : FObjs} {h : Cli.Hash} (hp : s.putObj c a = some (h, s')) :
    ObjStore.putObj objHash c a s.view = some (h, s'.view) := put_some hp

theorem getObj_putObj {α} (c : Codec α) {a : α} {s s' : FObjs} {h : Cli.Hash}
    (hp : s.putObj c a = some (h, s')) : s'.getObj c h = some a := by
  rw [getObj_view]; exact ObjStore.getObj_putObj objHash c (putObj_some hp)

theorem view_keys (s : FObjs) : s.view.objs.map (·.1) = s.objs.map (·.1) := by
  simp [view, List.map_map, Function.comp_def]

/-- One `put` in a fold over frames. -/
def putF (s : FObjs) (b : Bytes) : Option FObjs := (s.put b).map (·.2)

/-- Every object of `X` is in `Y`. -/
def Ext (X Y : FObjs) : Prop := ∀ k x, X.get k = some x → Y.get k = some x

theorem get_mono {b : Bytes} {s s' : FObjs} {h k : Cli.Hash} {x : ByteArray}
    (hp : s.put b = some (h, s')) (hg : s.get k = some x) : s'.get k = some x := by
  unfold put at hp
  generalize objHash b = H at hp
  cases hq : s.get H with
  | some b' =>
    rw [hq] at hp
    by_cases he : b'.toList = b
    · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp; exact hg
    · simp [he] at hp
  | none =>
    rw [hq] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    by_cases hk : k = H
    · subst hk; rw [hq] at hg; cases hg
    · have : (@BEq.beq _ instBEqOfDecidableEq k H) = false := by simp [hk]
      simp only [get, List.lookup, this] at hg ⊢
      exact hg

end FObjs

/-! ## The fast state -/

structure FState where
  objs : FObjs := {}
  log : List (Record Cli.Hash) := []
  env : Env := {}
  changes : Std.HashMap ChangeId CObj := {}
  /-- tree ops of each change, expanded -/
  treeOps : Std.HashMap ChangeId (Array Tree.Op) := {}
  /-- tree op ids of each change -/
  treeIds : Std.HashMap ChangeId (List Nat) := {}
  /-- line ops of each change at each key, as op ids -/
  lineOps : Std.HashMap ChangeId (List (Path × List Nat)) := {}
  storeOrder : Array ChangeId := #[]
  main : Array ChangeId := #[]
  mainSet : Std.HashSet ChangeId := {}
  snaps : Std.HashMap ChangeId PMapF := {}
  head : PMapF := {}
  /-- `some d`: the head is exactly change `d`'s snapshot (a linear history),
  so landing a change on `d` alone gives the head its new snapshot. -/
  headIs : Option ChangeId := none
  texts : Std.HashMap Nat ByteArray := {}
  nextId : Nat := 1
  nextChange : ChangeId := 1
  deriving Inhabited

namespace FState

def snapAt (st : FState) (i : ChangeId) (p : Path) : FRC := (st.snaps.getD i {}).get p

def mergeSnaps (st : FState) (p : Path) : List ChangeId → FRC
  | [] => FRC.empty p
  | [d] => st.snapAt d p
  | d :: ds => FRC.join st.env p (st.snapAt d p) (mergeSnaps st p ds)

/-- Every id a compact change uses (for `nextId`). -/
def idsOf (o : CObj) : List Nat :=
  o.edits.flatMap fun e => match e with
    | .tree i r => [i] ++ (match r with
      | .mk p _ _ => match p with | .inode d => [d] | .root => []
      | .mv f p _ => f :: (match p with | .inode d => [d] | .root => [])
      | .rm f => [f]
      | .chmod f p _ _ => f :: (match p with | .inode d => [d] | .root => []))
    | .line _ _ i _ => [i]

/-- Submit a compact change: register its ancestors, its line ops, and its
tree ops with their pasts (derived from its ancestors). -/
def submit (o : CObj) (st : FState) : Option FState :=
  if st.changes.contains o.id then none else
  let env := st.env.addChange o.id o.deps
  -- only changes with tree ops pay for their ancestors' tree op ids
  let ancTree := if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then
    sortIds ((env.anc.getD o.id {}).toList.flatMap (st.treeIds.getD · [])) else []
  -- `acc.2 ++ ancTree`, not `ancTree ++ acc.2`: the big list is the TAIL, so every op of
  -- the change shares one `ancTree` instead of holding its own copy (see `treeExp`). The
  -- ids accumulate newest first for the same reason, and are turned back for `treeIds`.
  let (tops, rtids) := o.edits.foldl (fun (acc : Array Tree.Op × List Nat) ed => match ed with
    | .tree i r => (acc.1.push ⟨i, r, acc.2 ++ ancTree⟩, i :: acc.2)
    | .line .. => acc) (#[], [])
  let tids := rtids.reverse
  -- line ops per key, in order of first appearance
  let keys := (o.edits.filterMap fun ed => match ed with
    | .line k ks _ _ => some (k :: ks)
    | .tree .. => none).eraseDups
  let (env, lops) := keys.foldl (fun (env, acc) p =>
    let ops := o.edits.filterMap fun ed => match ed with
      | .line k ks i r => if k :: ks == p then some (i, r) else none
      | .tree .. => none
    let (env, ids) := env.addOps o.id ops
    (env, acc ++ [(p, ids)])) (env, [])
  some { st with
    env := env
    changes := st.changes.insert o.id o
    treeOps := st.treeOps.insert o.id tops
    treeIds := st.treeIds.insert o.id tids
    lineOps := st.lineOps.insert o.id lops
    storeOrder := st.storeOrder.push o.id
    texts := o.texts.foldr (fun (i, b) m => m.insert i b) st.texts
    nextId := ((idsOf o).foldl max (st.nextId - 1)) + 1
    nextChange := max st.nextChange (o.id + 1) }

/-! ### `submit` without scanning the change once per key

`submit` finds each key's line ops by filtering every edit of the change, and
the keys by `eraseDups` over every edit: keys × edits either way (a base
import of 75,000 edits over 300 files spends seconds there on every load).
`submitF` dedups with a set and buckets the line ops by key in one pass;
`submit_eq_submitF` (`@[csimp]`): it is `submit`. -/

/-- `eraseDups`, with a set of the elements seen. -/
def dedupT : List Path → Std.TreeSet Path compare → List Path
  | [], _ => []
  | x :: l, s => if s.contains x then dedupT l s else x :: dedupT l (s.insert x)

theorem dedupT_eq : ∀ (l : List Path) (s : Std.TreeSet Path compare),
    dedupT l s = (l.filter fun x => !s.contains x).eraseDups
  | [], _ => rfl
  | x :: l, s => by
    unfold dedupT
    split
    · next h => rw [dedupT_eq l s, List.filter_cons, h]; rfl
    · next h =>
      rw [dedupT_eq l _, List.filter_cons]
      simp only [h, Bool.not_false, ite_true, List.eraseDups_cons, List.filter_filter]
      congr 3
      funext y
      rw [Std.TreeSet.contains_insert]
      by_cases hy : y = x
      · subst hy; simp
      · have h1 : (compare x y == Ordering.eq) = false :=
          beq_eq_false_iff_ne.2 fun e => hy (Std.compare_eq_iff_eq.1 e).symm
        have h2 : (y == x) = false := beq_eq_false_iff_ne.2 hy
        rw [h1, h2]; simp

/-- The line ops of a change's edits at key `p`, in order. -/
def lineOpsAt (es : List CEdit) (p : Path) : List (Nat × Lines.Raw) :=
  es.filterMap fun ed => match ed with
    | .line k ks i r => if k :: ks == p then some (i, r) else none
    | .tree .. => none

/-- The line ops of a change's edits, by key. -/
def groupLines (es : List CEdit) : Std.TreeMap Path (List (Nat × Lines.Raw)) compare :=
  es.foldr (fun ed g => match ed with
    | .line k ks i r => g.insert (k :: ks) ((i, r) :: g.getD (k :: ks) [])
    | .tree .. => g) ∅

theorem groupLines_getD : ∀ (es : List CEdit) (p : Path), (groupLines es).getD p [] = lineOpsAt es p
  | [], p => by simp [groupLines, lineOpsAt, Std.TreeMap.getD_emptyc]
  | ed :: es, p => by
    have ih := groupLines_getD es p
    unfold groupLines lineOpsAt at ih ⊢
    rw [List.foldr_cons, List.filterMap_cons]
    cases ed with
    | tree i r => exact ih
    | line k ks i r =>
      simp only
      rw [Std.TreeMap.getD_insert]
      by_cases h : k :: ks = p
      · subst h; simp [ih]
      · have : compare (k :: ks) p ≠ .eq := fun e => h (Std.compare_eq_iff_eq.1 e)
        simp [this, h, ih]

def submitF (o : CObj) (st : FState) : Option FState :=
  if st.changes.contains o.id then none else
  let env := st.env.addChange o.id o.deps
  let ancTree := if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then
    sortIds ((env.anc.getD o.id {}).toList.flatMap (st.treeIds.getD · [])) else []
  -- `acc.2 ++ ancTree`, not `ancTree ++ acc.2`: the big list is the TAIL, so every op of
  -- the change shares one `ancTree` instead of holding its own copy (see `treeExp`). The
  -- ids accumulate newest first for the same reason, and are turned back for `treeIds`.
  let (tops, rtids) := o.edits.foldl (fun (acc : Array Tree.Op × List Nat) ed => match ed with
    | .tree i r => (acc.1.push ⟨i, r, acc.2 ++ ancTree⟩, i :: acc.2)
    | .line .. => acc) (#[], [])
  let tids := rtids.reverse
  let keys := dedupT (o.edits.filterMap fun ed => match ed with
    | .line k ks _ _ => some (k :: ks)
    | .tree .. => none) ∅
  let grp := groupLines o.edits
  let (env, lops) := keys.foldl (fun (env, acc) p =>
    let ops := grp.getD p []
    let (env, ids) := env.addOps o.id ops
    (env, acc ++ [(p, ids)])) (env, [])
  some { st with
    env := env
    changes := st.changes.insert o.id o
    treeOps := st.treeOps.insert o.id tops
    treeIds := st.treeIds.insert o.id tids
    lineOps := st.lineOps.insert o.id lops
    storeOrder := st.storeOrder.push o.id
    texts := o.texts.foldr (fun (i, b) m => m.insert i b) st.texts
    nextId := ((idsOf o).foldl max (st.nextId - 1)) + 1
    nextChange := max st.nextChange (o.id + 1) }

@[csimp] theorem submit_eq_submitF : @submit = @submitF := by
  funext o st
  have hk : ∀ l : List Path, dedupT l ∅ = l.eraseDups := fun l => by
    rw [dedupT_eq]; simp only [Std.TreeSet.contains_emptyc, Bool.not_false]; rw [List.filter_eq_self.2 (by simp)]
  have hg : ∀ p, (groupLines o.edits).getD p [] = lineOpsAt o.edits p := groupLines_getD o.edits
  unfold submit submitF
  simp only [hk, hg]
  rfl

/-- The change's own snapshot at `p`, applied on `base`. -/
def applyOwn (st : FState) (i : ChangeId) (p : Path) (base : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (st.treeOps.getD i #[]) base
  | _ :: _ => .lines (FL.apply st.env (((st.lineOps.getD i []).lookup p).getD []) base.asLines)

/-- The keys a change writes. -/
def writesOf (st : FState) (i : ChangeId) : List Path :=
  (if (st.treeOps.getD i #[]).isEmpty then [] else [[]]) ++ (st.lineOps.getD i []).map (·.1)

/-- The snapshot map of change `i` landing on `deps`. -/
def landMap (st : FState) (i : ChangeId) : List ChangeId → PMapF
  | [d] => (st.writesOf i).foldl (fun m p => m.insert p (st.applyOwn i p (st.snapAt d p))) (st.snaps.getD d {})
  | deps =>
    let K := (deps.flatMap (fun d => (st.snaps.getD d {}).toList.map (·.1)) ++ st.writesOf i).eraseDups
    K.foldl (fun m p => m.insert p (st.applyOwn i p (st.mergeSnaps p deps))) {}

/-- Preserve first key occurrence while deduplicating merged dependency keys
with a set. The list implementation scans the growing prefix quadratically. -/
def landMapD (st : FState) (i : ChangeId) : List ChangeId → PMapF
  | [d] => (st.writesOf i).foldl (fun m p => m.insert p (st.applyOwn i p (st.snapAt d p))) (st.snaps.getD d {})
  | deps =>
    let K := dedupT (deps.flatMap (fun d => (st.snaps.getD d {}).toList.map (·.1)) ++ st.writesOf i) ∅
    K.foldl (fun m p => m.insert p (st.applyOwn i p (st.mergeSnaps p deps))) {}

theorem landMapD_eq (st : FState) (i : ChangeId) (deps : List ChangeId) :
    landMapD st i deps = landMap st i deps := by
  have hk (l : List Path) : dedupT l ∅ = l.eraseDups := by
    rw [dedupT_eq]
    simp only [Std.TreeSet.contains_emptyc, Bool.not_false]
    rw [List.filter_eq_self.2 (by simp)]
  cases deps with
  | nil => simp only [landMapD, landMap, hk]
  | cons d ds => cases ds <;> simp only [landMapD, landMap, hk]

@[csimp] theorem landMap_eq_D : @landMap = @landMapD := by
  funext st i deps
  exact (landMapD_eq st i deps).symm

/-- The head with change `i`'s own ops applied. -/
def headApply (st : FState) (i : ChangeId) : PMapF :=
  (st.writesOf i).foldl (fun hd p => hd.insert p (st.applyOwn i p (st.head.get p))) st.head

/-- The new head and `headIs` after landing `i` (snapshot map `m`) on `deps`. -/
def landHead (st : FState) (i : ChangeId) (deps : List ChangeId) (m : PMapF) : PMapF × Option ChangeId :=
  match deps, st.headIs with
  | [d], some h => if d == h then (m, some i) else (st.headApply i, none)
  | [], none => if st.main.isEmpty then (m, some i) else (st.headApply i, none)
  | _, _ => (st.headApply i, none)

/-- Land a submitted change. Its snapshot is its dependencies' merged plus its
own ops (sharing the parent's when it has one dependency); the head gets its
ops applied directly, which is the reference's merge into the head
(`EStore.landC_head`). -/
def land (i : ChangeId) (st : FState) : Option FState := do
  let o ← st.changes[i]?
  if st.mainSet.contains i then none
  if !(o.deps.all st.mainSet.contains) then none
  let m := st.landMap i o.deps
  let hh := st.landHead i o.deps m
  some { st with
    main := st.main.push i
    mainSet := st.mainSet.insert i
    snaps := st.snaps.insert i m
    head := hh.1
    headIs := hh.2 }

/-- Landed changes no landed change depends on. -/
def frontier (st : FState) : List ChangeId :=
  let depd : Std.HashSet ChangeId := st.main.foldl (fun s i =>
    ((st.changes[i]?.map (·.deps)).getD []).foldl (fun s d => s.insert d) s) {}
  st.main.toList.filter (!depd.contains ·)

/-- Main's newest change, as the parents of a change that continues it (`Cli.State.newest`). -/
def newest (st : FState) : List ChangeId := st.main.back?.toList

end FState
end Mochi.Impl.Fast
