import Mochi.Impl.Fast.Lines
import Mochi.Impl.Fast.Diff
import Mochi.Impl.Store
import Mochi.Impl.Encode
import Mochi.Impl.Cli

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
  texts : List (Nat × Bytes)

instance : Inhabited CObj := ⟨⟨0, [], [], ⟨"", ""⟩, [], []⟩⟩

/-- The reference change object, given each key's base (the sorted ids of the
ops there in the change's strict ancestors). -/
def CObj.expandEdits (o : CObj) (base : Path → List Nat) : List CEdit → List CEdit → List (Edit repoRegistry)
  | _, [] => []
  | done, e :: es =>
    let past := base e.key ++ (done.filter (·.key == e.key)).map (·.id)
    let ed : Edit repoRegistry := match e with
      | .tree i r => ⟨[], (⟨i, r, past⟩ : Tree.Op)⟩
      | .line k ks i r => ⟨k :: ks, (⟨i, r, past⟩ : Lines.Op)⟩
    ed :: o.expandEdits base (done ++ [e]) es

def CObj.expand (o : CObj) (base : Path → List Nat) : ChangeObj :=
  ⟨⟨o.id, o.deps, o.expandEdits base [] o.edits, o.reads, o.info⟩, o.texts⟩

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
      (prod (list cedit) (list (prod nat bytes)))))))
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

/-! ## The fast state -/

structure FState where
  objs : ObjStore Cli.Hash := ObjStore.empty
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
  texts : Std.HashMap Nat Bytes := {}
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
      | .rm f => [f])
    | .line _ _ i _ => [i]

/-- Submit a compact change: register its ancestors, its line ops, and its
tree ops with their pasts (derived from its ancestors). -/
def submit (o : CObj) (st : FState) : Option FState :=
  if st.changes.contains o.id then none else
  let env := st.env.addChange o.id o.deps
  -- only changes with tree ops pay for their ancestors' tree op ids
  let ancTree := if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then
    sortIds ((env.anc.getD o.id {}).toList.flatMap (st.treeIds.getD · [])) else []
  let (tops, tids) := o.edits.foldl (fun (acc : Array Tree.Op × List Nat) ed => match ed with
    | .tree i r => (acc.1.push ⟨i, r, ancTree ++ acc.2⟩, acc.2 ++ [i])
    | .line .. => acc) (#[], [])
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

end FState
end Mochi.Impl.Fast
