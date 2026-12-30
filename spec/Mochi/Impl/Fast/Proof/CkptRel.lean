import Mochi.Impl.Fast.Ckpt
import Mochi.Impl.Fast.CliRefine

/-!
# The checkpoint relation

`CkRel A B`: a state `A` loaded from a checkpoint stands for the state `B`
loaded by full replay. They agree on everything the head commands read:

* the submit bookkeeping (`env`, `treeOps`, `treeIds`, `lineOps`,
  `storeOrder`, the counters) exactly, and the changes up to their line texts;
* `texts` lookups, `main`, `mainSet` membership, `headIs`;
* the head, and `headIs`'s snapshot, up to `FRC.Eqv` (same tree ops, same
  tree index membership, same line snapshot);
* the object store has the same hashes in the same order; where `A` keeps no
  bytes, `B`'s bytes are an already submitted change.

The `log` and the other snapshots are unconstrained. Every step a head
command takes keeps the relation (`submit_rel`, `land_rel`, `replay_rel`,
`putObj_rel`) and gives the same output.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-! ## Observational equality of snapshots -/

namespace FRC

def hasC : FRC → Nat → Bool
  | .tree _ h => h.contains
  | .lines _ => fun _ => false

def Eqv (a b : FRC) : Prop := a.treeOps = b.treeOps ∧ a.hasC = b.hasC ∧ a.asLines = b.asLines

theorem Eqv.refl (a : FRC) : Eqv a a := ⟨rfl, rfl, rfl⟩

theorem Eqv.symm {a b : FRC} (h : Eqv a b) : Eqv b a := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Eqv.trans {a b c : FRC} (h : Eqv a b) (h' : Eqv b c) : Eqv a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem Eqv.ids {a b : FRC} (h : Eqv a b) : a.ids = b.ids := by
  obtain ⟨h1, _, h3⟩ := h
  cases a <;> cases b <;> simp only [treeOps, asLines] at h1 h3 <;> simp only [FRC.ids]
  · rw [h1]
  · subst h1; rw [← h3]; simp [FL.ops, FL.empty]
  · subst h1; rw [h3]; simp [FL.ops, FL.empty]
  · rw [h3]

/-- One step of `applyTree`'s fold. -/
def tstep : Array Tree.Op × Std.HashSet Nat → Tree.Op → Array Tree.Op × Std.HashSet Nat :=
  fun x x_1 => match x with
    | (o, h) => if h.contains x_1.id = true then (o, h) else (o.push x_1, h.insert x_1.id)

theorem tfold_congr : ∀ (l : List Tree.Op) (o : Array Tree.Op) (h h' : Std.HashSet Nat),
    (∀ i, h.contains i = h'.contains i) →
    (l.foldl tstep (o, h)).1 = (l.foldl tstep (o, h')).1 ∧
      ∀ i, (l.foldl tstep (o, h)).2.contains i = (l.foldl tstep (o, h')).2.contains i
  | [], o, h, h', hh => ⟨rfl, hh⟩
  | x :: l, o, h, h', hh => by
    simp only [List.foldl_cons, tstep]
    rw [hh x.id]
    split
    · exact tfold_congr l o h h' hh
    · exact tfold_congr l _ _ _ fun i => by
        rw [Std.HashSet.contains_insert, Std.HashSet.contains_insert, hh i]

def tinit : FRC → Array Tree.Op × Std.HashSet Nat
  | .tree ops has => (ops, has)
  | .lines _ => (#[], {})

theorem applyTree_eq_fold (l : Array Tree.Op) (r : FRC) :
    applyTree l r = FRC.tree (l.toList.foldl tstep (tinit r)).1 (l.toList.foldl tstep (tinit r)).2 := by
  unfold applyTree
  cases r <;> dsimp only [tinit] <;> rw [← Array.foldl_toList] <;> rfl

theorem applyTree_eqv (l : Array Tree.Op) {a b : FRC} (h : Eqv a b) :
    Eqv (applyTree l a) (applyTree l b) := by
  obtain ⟨h1, h2, _⟩ := h
  rw [applyTree_eq_fold, applyTree_eq_fold]
  have key : ∀ (o : Array Tree.Op) (x y : Std.HashSet Nat), (∀ i, x.contains i = y.contains i) →
      Eqv (FRC.tree (l.toList.foldl tstep (o, x)).1 (l.toList.foldl tstep (o, x)).2)
        (FRC.tree (l.toList.foldl tstep (o, y)).1 (l.toList.foldl tstep (o, y)).2) := by
    intro o x y hxy
    obtain ⟨e1, e2⟩ := tfold_congr l.toList o x y hxy
    exact ⟨e1, funext e2, rfl⟩
  cases a <;> cases b <;> simp only [treeOps, hasC, tinit] at h1 h2 ⊢
  · subst h1; exact key _ _ _ fun i => congrFun h2 i
  · subst h1; exact key _ _ _ fun i => by rw [congrFun h2 i]; simp
  · subst h1; exact key _ _ _ fun i => by rw [← congrFun h2 i]; simp
  · exact key _ _ _ fun _ => rfl

theorem join_eqv (E : Env) (p : Path) {a a' b b' : FRC} (ha : Eqv a a') (hb : Eqv b b') :
    Eqv (join E p a b) (join E p a' b') := by
  cases p with
  | nil => unfold join; rw [hb.1]; exact applyTree_eqv _ ha
  | cons _ _ => unfold join; rw [ha.2.2, hb.2.2]; exact Eqv.refl _

end FRC

/-! ## Object stores -/

/-- Bytes that decode to a change `C` holds. -/
def QC (C : ChangeId → Bool) (y : Bytes) : Prop := ∃ o, cobjC.decode y = some o ∧ C o.id = true

/-- Two object stores with the same hashes, where the first may have dropped
bytes satisfying `Q`. -/
inductive ORel (Q : Bytes → Prop) : List (Cli.Hash × Bytes) → List (Cli.Hash × Bytes) → Prop
  | nil : ORel Q [] []
  | cons {a b : Cli.Hash × Bytes} {la lb} : a.1 = b.1 → (a.2 = b.2 ∨ (a.2 = [] ∧ Q b.2)) →
      ORel Q la lb → ORel Q (a :: la) (b :: lb)

theorem ORel.refl (Q : Bytes → Prop) : ∀ l, ORel Q l l
  | [] => .nil
  | _ :: l => .cons rfl (.inl rfl) (ORel.refl Q l)

theorem ORel.imp {Q Q' : Bytes → Prop} (hq : ∀ y, Q y → Q' y) : ∀ {la lb}, ORel Q la lb → ORel Q' la lb
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 r => .cons h1 (h2.imp_right fun h => ⟨h.1, hq _ h.2⟩) (r.imp hq)

theorem ORel.keys {Q : Bytes → Prop} : ∀ {la lb}, ORel Q la lb → la.map (·.1) = lb.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons h1 _ r => by simp [h1, r.keys]

/-- Lookups in related stores. -/
theorem ORel.lookup {Q : Bytes → Prop} (k : Cli.Hash) : ∀ {la lb}, ORel Q la lb →
    (ObjStore.get ⟨la⟩ k = none ∧ ObjStore.get ⟨lb⟩ k = none) ∨
      ∃ x y, ObjStore.get ⟨la⟩ k = some x ∧ ObjStore.get ⟨lb⟩ k = some y ∧ (x = y ∨ (x = [] ∧ Q y))
  | _, _, .nil => .inl ⟨rfl, rfl⟩
  | a :: la, b :: lb, .cons h1 h2 r => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at h1 h2
    subst h1
    dsimp only [ObjStore.get, List.lookup]
    split
    · exact .inr ⟨_, _, rfl, rfl, h2⟩
    · exact ORel.lookup k r

def OptRel (Q : Bytes → Prop) : Option (Cli.Hash × ObjStore Cli.Hash) → Option (Cli.Hash × ObjStore Cli.Hash) → Prop
  | none, none => True
  | some (h, x), some (h', y) => h = h' ∧ ORel Q x.objs y.objs
  | _, _ => False

/-- `put` on related stores, of bytes no dropped entry holds. -/
theorem put_rel {Q : Bytes → Prop} {la lb : List (Cli.Hash × Bytes)} (r : ORel Q la lb) (b : Bytes)
    (hb : b ≠ []) (hq : ∀ y, Q y → y ≠ b) :
    OptRel Q (ObjStore.put objHash b ⟨la⟩) (ObjStore.put objHash b ⟨lb⟩) := by
  unfold ObjStore.put
  rcases r.lookup (objHash b) with ⟨h1, h2⟩ | ⟨x, y, h1, h2, h3⟩
  · rw [h1, h2]; exact ⟨rfl, .cons rfl (.inl rfl) r⟩
  · rw [h1, h2]
    rcases h3 with rfl | ⟨rfl, hy⟩
    · dsimp only
      split
      · exact ⟨rfl, r⟩
      · trivial
    · have hy' := hq y hy
      dsimp only
      rw [if_neg (Ne.symm hb), if_neg hy']
      trivial

/-- `put` on fast stores whose views are related. -/
theorem fput_rel {Q : Bytes → Prop} {a b : FObjs} (r : ORel Q a.view.objs b.view.objs) (p : Bytes)
    (hb : p ≠ []) (hq : ∀ y, Q y → y ≠ p) :
    OptRel Q ((a.put p).map fun x => (x.1, x.2.view)) ((b.put p).map fun x => (x.1, x.2.view)) := by
  rw [FObjs.put_view, FObjs.put_view]; exact put_rel r p hb hq

theorem cobj_decode_nil : cobjC.decode [] = none := by
  rfl

theorem cobj_enc_ne (o : CObj) : cobjC.enc o ≠ [] := by
  intro h
  have := cobjC.decode_encode o
  rw [h, cobj_decode_nil] at this
  cases this

/-! ## The relation -/

namespace FState

structure CkRel (A B : FState) : Prop where
  env : A.env = B.env
  treeOps : A.treeOps = B.treeOps
  treeIds : A.treeIds = B.treeIds
  lineOps : A.lineOps = B.lineOps
  storeOrder : A.storeOrder = B.storeOrder
  nextId : A.nextId = B.nextId
  nextChange : A.nextChange = B.nextChange
  changes : ∀ c : ChangeId, (A.changes[c]?).map CObj.strip = (B.changes[c]?).map CObj.strip
  texts : ∀ x : Nat, A.texts[x]? = B.texts[x]?
  main : A.main = B.main
  mainSet : ∀ c : ChangeId, A.mainSet.contains c = B.mainSet.contains c
  headIs : A.headIs = B.headIs
  head : ∀ p, FRC.Eqv (A.head.get p) (B.head.get p)
  snap : ∀ h, B.headIs = some h → ∀ p, FRC.Eqv (A.snapAt h p) (B.snapAt h p)
  objs : ORel (QC fun c : ChangeId => B.changes.contains c) A.objs.view.objs B.objs.view.objs

theorem CkRel.refl (B : FState) : CkRel B B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl,
    fun _ => FRC.Eqv.refl _, fun _ _ _ => FRC.Eqv.refl _, ORel.refl _ _⟩

theorem CkRel.contains {A B : FState} (R : CkRel A B) (c : ChangeId) :
    A.changes.contains c = B.changes.contains c := by
  have := congrArg Option.isSome (R.changes c)
  simp only [Option.isSome_map] at this
  rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, this]

theorem CkRel.deps {A B : FState} (R : CkRel A B) (c : ChangeId) :
    (A.changes[c]?).map (·.deps) = (B.changes[c]?).map (·.deps) := by
  have := congrArg (Option.map (·.deps)) (R.changes c)
  simp only [Option.map_map] at this
  exact this

theorem CkRel.with_log {A B : FState} (R : CkRel A B) (l l' : List (Record Cli.Hash)) :
    CkRel { A with log := l } { B with log := l' } :=
  ⟨R.env, R.treeOps, R.treeIds, R.lineOps, R.storeOrder, R.nextId, R.nextChange, R.changes, R.texts,
    R.main, R.mainSet, R.headIs, R.head, R.snap, R.objs⟩

theorem CkRel.with_objs {A B : FState} (R : CkRel A B) (X Y : FObjs)
    (h : ORel (QC fun c => B.changes.contains c) X.view.objs Y.view.objs) :
    CkRel { A with objs := X } { B with objs := Y } :=
  ⟨R.env, R.treeOps, R.treeIds, R.lineOps, R.storeOrder, R.nextId, R.nextChange, R.changes, R.texts,
    R.main, R.mainSet, R.headIs, R.head, R.snap, h⟩

/-! ### Reading -/

theorem CkRel.frontier {A B : FState} (R : CkRel A B) : A.frontier = B.frontier := by
  unfold FState.frontier
  have : ∀ i : ChangeId, (A.changes[i]?.map (·.deps)) = (B.changes[i]?.map (·.deps)) := R.deps
  simp only [R.main, this]

theorem CkRel.showLog {A B : FState} (R : CkRel A B) : A.showLog = B.showLog := by
  unfold FState.showLog
  rw [R.main]
  congr 1
  funext i
  have := congrArg (Option.map fun c : CObj =>
    say s!"change {c.id} deps {c.deps} by {c.info.agent} {c.info.intent} ({c.edits.length} edits)\n")
    (R.changes i)
  simp only [Option.map_map] at this
  exact this

end FState

/-! ### Views -/

/-- Views that agree on what is read. -/
structure VEq (v w : FView) : Prop where
  env : v.env = w.env
  tops : ∀ p, (v.get p).treeOps = (w.get p).treeOps
  lines : ∀ p, (v.get p).asLines = (w.get p).asLines
  texts : ∀ x : Nat, v.texts[x]? = w.texts[x]?

theorem VEq.fileLines {v w : FView} (h : VEq v w) : v.fileLines = w.fileLines := by
  funext f
  unfold FView.fileLines
  rw [h.env, h.lines]
  simp only [h.texts]

theorem lineOps_view (b : BuildF) (v w : FView) : b.lineOps v = b.lineOps w := rfl

theorem make_view (b : BuildF) (v w : FView) : b.make v = b.make w := rfl

theorem VEq.snapshot {v w : FView} (h : VEq v w) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) :
    v.snapshot W cid deps info next rd = w.snapshot W cid deps info next rd := by
  unfold FView.snapshot
  simp only [h.tops, h.fileLines, lineOps_view _ v w, make_view _ v w]

/-- `VEq.snapshot` for the folded snapshot (C31-R-modes-fold): the mode fold depends only on
the builder the content left behind. -/
theorem VEq.snapshotM {v w : FView} (h : VEq v w) (W : Workspace) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    v.snapshotM W cid deps info next rd ms = w.snapshotM W cid deps info next rd ms := by
  unfold FView.snapshotM
  simp only [h.tops, h.fileLines, lineOps_view _ v w, make_view _ v w]

theorem VEq.showView {v w : FView} (h : VEq v w) (p : Option String) :
    FState.showView v p = FState.showView w p := by
  unfold FState.showView
  simp only [h.tops, h.fileLines]

theorem FState.CkRel.headView {A B : FState} (R : FState.CkRel A B) : VEq A.headView B.headView :=
  ⟨R.env, fun p => (R.head p).1, fun p => (R.head p).2.2, R.texts⟩

end Mochi.Impl.Fast
