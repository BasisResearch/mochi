import Mochi.Foot.Iface
import Mochi.Foot.Build
import Mochi.Foot.DerivedSnap
import Mochi.Impl.Fast.Proof.CliIOF
import Mochi.Impl.Fast.Proof.CkptInv

/-!
# Functional reads while a landing extends the store

A request updates op and ancestor reads without allocating the global maps.
Every functional operation is compared with the original `Env` operation.
-/
namespace Mochi.Foot.LandState
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Lines

abbrev OpRead := Nat → Option COp
abbrev AncRead := Nat → Option NSet

/-- The existing ancestry test, with a functional ancestor lookup. -/
def hb (anc : AncRead) (a b : COp) : Bool :=
  (a.chg == b.chg && a.pos < b.pos) || ((anc b.chg).getD {}).contains a.chg

theorem hb_eq (E : Env) (a b : COp) : hb (fun x => E.anc[x]?) a b = E.hb a b := by
  simp only [hb, Env.hb, Std.HashMap.getD_eq_getD_getElem?]

def kill (op : OpRead) (anc : AncRead) (o : COp) (s : FL) (e : FEdge) : FL :=
  match e.2.1 with
  | .atom y => if (s.dels.getD y []).any (fun q => match op q with
      | some q => hb anc o q
      | none => false) then { s with dead := s.dead.insert (eKey e) } else s
  | _ => s

theorem kill_eq (E : Env) (o : COp) (s : FL) (e : FEdge) :
    kill (fun x => E.ops[x]?) (fun x => E.anc[x]?) o s e = FL.killIns E o s e := by
  unfold kill FL.killIns
  simp only [hb_eq]
  cases e.2.1 <;> rfl

def step (op : OpRead) (anc : AncRead) (o : COp) (s : FL) : FL :=
  let s := { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id }
  match o.raw with
  | .ins u v =>
    let e₁ : FEdge := (u, .atom o.id, o.id, false)
    let e₂ : FEdge := (.atom o.id, v, o.id, true)
    let s := FL.addEdge (FL.addEdge { s with verts := s.verts.insert o.id } e₁) e₂
    kill op anc o (kill op anc o s e₁) e₂
  | .del x =>
    let s := { s with dels := s.dels.insert x (o.id :: s.dels.getD x []) }
    let ks := (s.inc.getD x []).filter fun e => match op e.creator with
      | some c => hb anc c o
      | none => false
    { s with dead := ks.foldl (fun d e => d.insert (eKey e)) s.dead }

theorem step_eq (E : Env) (o : COp) (s : FL) :
    step (fun x => E.ops[x]?) (fun x => E.anc[x]?) o s = FL.step E o s := by
  unfold step FL.step
  simp only [kill_eq, hb_eq]
  cases o.raw <;> rfl

def apply (op : OpRead) (anc : AncRead) (ids : List Nat) (s : FL) : FL :=
  ids.foldl (fun s i => if s.has.contains i then s else match op i with
    | some o => step op anc o s
    | none => s) s

theorem apply_eq (E : Env) (ids : List Nat) (s : FL) :
    apply (fun x => E.ops[x]?) (fun x => E.anc[x]?) ids s = FL.apply E ids s := by
  unfold apply FL.apply
  simp only [step_eq]
  congr 1

def join (op : OpRead) (anc : AncRead) : Path → FRC → FRC → FRC
  | [], a, b => FRC.applyTree b.treeOps a
  | _ :: _, a, b => .lines (if b.asLines.opsRev.isEmpty then a.asLines
      else apply op anc b.asLines.ops a.asLines)

theorem join_eq (E : Env) (p : Path) (a b : FRC) :
    join (fun x => E.ops[x]?) (fun x => E.anc[x]?) p a b = FRC.join E p a b := by
  cases p <;> simp only [join, FRC.join, FL.join, apply_eq]

/-- Register line ops as functional overrides, in their key-local order. -/
def register (cid : ChangeId) : List (Nat × Raw) → Nat → OpRead → OpRead
  | [], _, f => f
  | (i, raw) :: ops, pos, f =>
    register cid ops (pos + 1) (fun x => if i == x then some ⟨i, raw, cid, pos⟩ else f x)

theorem register_eq (cid : ChangeId) : ∀ (ops : List (Nat × Raw)) (pos : Nat)
    (m : Std.HashMap Nat COp) (f : OpRead), (∀ x, f x = m[x]?) → ∀ x,
    register cid ops pos f x =
      (ops.foldl (fun (m, j) (i, raw) =>
        (m.insert i (⟨i, raw, cid, j⟩ : COp), j + 1)) (m, pos)).1[x]?
  | [], _, _, _, h, x => h x
  | (i, raw) :: ops, pos, m, f, h, x => by
    simp only [register, List.foldl_cons]
    apply register_eq cid ops (pos + 1) (m.insert i ⟨i, raw, cid, pos⟩) _ _ x
    intro y
    simp only [Std.HashMap.getElem?_insert]
    split <;> simp_all

/-- `Env.addOps`, without constructing its map. -/
theorem register_addOps (E : Env) (cid : ChangeId) (ops : List (Nat × Raw)) (x : Nat) :
    register cid ops 0 (fun x => E.ops[x]?) x = (E.addOps cid ops).1.ops[x]? :=
  register_eq cid ops 0 E.ops _ (fun _ => rfl) x


/-- Dependency closure with only the parents' ancestor reads. -/
def ancOf (anc : AncRead) (deps : List Nat) : NSet :=
  match deps with
  | [d] => ((anc d).getD {}).insert d
  | _ => deps.foldl (fun s d => (((anc d).getD {}).foldl (fun s x => s.insert x) s).insert d) {}

theorem ancOf_eq (E : Env) (deps : List Nat) :
    ancOf (fun x => E.anc[x]?) deps = E.ancOf deps := by
  unfold ancOf Env.ancOf
  simp only [Std.HashMap.getD_eq_getD_getElem?]
  cases deps with
  | nil => rfl
  | cons d ds => cases ds <;> rfl

def ancAfter (anc : AncRead) (cid : Nat) (deps : List Nat) : AncRead :=
  let a := ancOf anc deps
  fun x => if cid == x then some a else anc x

theorem ancAfter_eq (E : Env) (cid : Nat) (deps : List Nat) (x : Nat) :
    ancAfter (fun x => E.anc[x]?) cid deps x = (E.addChange cid deps).anc[x]? := by
  unfold ancAfter Env.addChange
  simp only [ancOf_eq, Std.HashMap.getElem?_insert]

/-- Register every non-tree key of a compact object. -/
def opsAfter (op : OpRead) (o : CObj) : OpRead :=
  (keysOf o).foldl (fun f p => register o.id (lopsOf o p) 0 f) op

theorem keys_register_eq (o : CObj) : ∀ (keys : List Path) (E : Env)
    (acc : List (Path × List Nat)) (f : OpRead), (∀ x, f x = E.ops[x]?) → ∀ x,
    (keys.foldl (fun f p => register o.id (lopsOf o p) 0 f) f) x =
      (keys.foldl (fun (E, acc) p =>
        let r := E.addOps o.id (lopsOf o p)
        (r.1, acc ++ [(p, r.2)])) (E, acc)).1.ops[x]?
  | [], E, acc, f, h, x => h x
  | p :: keys, E, acc, f, h, x => by
    simp only [List.foldl_cons]
    apply keys_register_eq o keys (E.addOps o.id (lopsOf o p)).1 _ _ _ x
    intro y
    exact (register_eq o.id (lopsOf o p) 0 E.ops f h y)

/-- Functional op reads after submit, without the global op map. No
uniqueness or freshness of op ids is assumed: overrides have the same order. -/
theorem opsAfter_submit_eq {s t : FState} {o : CObj} (hs : s.submit o = some t)
    (f : OpRead) (hf : ∀ x, f x = s.env.ops[x]?) (x : Nat) :
    opsAfter f o x = t.env.ops[x]? := by
  unfold FState.submit at hs
  split at hs
  · cases hs
  · cases hs
    exact keys_register_eq o (keysOf o) (s.env.addChange o.id o.deps) [] f hf x


/-- New registrations override the old read precisely at their own ids. -/
theorem register_overlay (cid : ChangeId) : ∀ (ops : List (Nat × Raw)) (pos : Nat) (f : OpRead) (x : Nat),
    register cid ops pos f x =
      match register cid ops pos (fun _ => none) x with
      | some o => some o
      | none => f x
  | [], _, _, _ => rfl
  | (i, raw) :: ops, pos, f, x => by
    simp only [register]
    rw [register_overlay cid ops (pos + 1) (fun y => if i == y then some ⟨i, raw, cid, pos⟩ else f y) x,
      register_overlay cid ops (pos + 1) (fun y => if i == y then some ⟨i, raw, cid, pos⟩ else none) x]
    cases register cid ops (pos + 1) (fun _ => none) x with
    | some o => rfl
    | none => cases i == x <;> rfl

/-- Cache just the new ops; the old read stays a callback. -/
def registerFast (cid : ChangeId) (ops : List (Nat × Raw)) (pos : Nat) (f : OpRead) : OpRead :=
  let own := (ops.foldl (fun (m, j) (i, raw) =>
    (m.insert i (⟨i, raw, cid, j⟩ : COp), j + 1)) (({} : Std.HashMap Nat COp), pos)).1
  fun x => match own[x]? with | some o => some o | none => f x

/-- The compiled registration uses one finite map of new ops rather than
scanning the new object's edits for every lookup. -/
@[csimp] theorem register_eq_fast : @register = @registerFast := by
  funext cid ops pos f x
  rw [register_overlay]
  have he := register_eq cid ops pos ({} : Std.HashMap Nat COp) (fun _ => none)
    (fun _ => Std.HashMap.getElem?_empty.symm) x
  rw [he]
  rfl


theorem ancAfter_submit_eq {s t : FState} {o : CObj} (hs : s.submit o = some t)
    (anc : AncRead) (ha : ∀ x, anc x = s.env.anc[x]?) (x : Nat) :
    ancAfter anc o.id o.deps x = t.env.anc[x]? := by
  have he : anc = fun x => s.env.anc[x]? := funext ha
  rw [he, ancAfter_eq, (submit_facts hs).anc]

def objAfter (obj : Nat → Option CObj) (o : CObj) : Nat → Option CObj :=
  fun x => if o.id == x then some o else obj x

theorem objAfter_submit_eq {s t : FState} {o : CObj} (hs : s.submit o = some t)
    (obj : Nat → Option CObj) (ho : ∀ x, obj x = s.changes[x]?) (x : Nat) :
    objAfter obj o x = t.changes[x]? := by
  rw [(submit_facts hs).changes]
  simp only [objAfter, Std.HashMap.getElem?_insert, ho]

def textAfter (text : Nat → Option ByteArray) (o : CObj) : Nat → Option ByteArray :=
  o.texts.foldr (fun (i, b) f => fun x => if i == x then some b else f x) text

theorem texts_fold_eq : ∀ (texts : List (Nat × ByteArray))
    (m : Std.HashMap Nat ByteArray) (f : Nat → Option ByteArray), (∀ x, f x = m[x]?) → ∀ x,
    (texts.foldr (fun (i, b) f => fun x => if i == x then some b else f x) f) x =
      (texts.foldr (fun (i, b) m => m.insert i b) m)[x]?
  | [], m, f, hf, x => hf x
  | (i, b) :: texts, m, f, hf, x => by
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact texts_fold_eq texts m f hf x

theorem textAfter_submit_eq {s t : FState} {o : CObj} (hs : s.submit o = some t)
    (text : Nat → Option ByteArray) (ht : ∀ x, text x = s.texts[x]?) (x : Nat) :
    textAfter text o x = t.texts[x]? := by
  rw [(submit_facts hs).texts]
  exact texts_fold_eq o.texts s.texts text ht x

/-- Applying a graph after submit uses the new reads, including both old and
new op ids and every old or new ancestor query, without building those maps. -/
theorem apply_after_submit_eq {s t : FState} {o : CObj} (hs : s.submit o = some t)
    (op : OpRead) (hop : ∀ x, op x = s.env.ops[x]?)
    (anc : AncRead) (ha : ∀ x, anc x = s.env.anc[x]?) (ids : List Nat) (fl : FL) :
    apply (opsAfter op o) (ancAfter anc o.id o.deps) ids fl = FL.apply t.env ids fl := by
  have ho : opsAfter op o = fun x => t.env.ops[x]? := funext (opsAfter_submit_eq hs op hop)
  have hac : ancAfter anc o.id o.deps = fun x => t.env.anc[x]? :=
    funext (ancAfter_submit_eq hs anc ha)
  rw [ho, hac, apply_eq]


/-- Ancestor tree ids of a new change, from the old reads. -/
def pastTree (R : Rd) (o : CObj) : List Nat :=
  sortIds ((ancOf R.anc o.deps).toList.flatMap fun i => (treeIdsRd R i).getD [])

theorem pastTree_eq {ob lb : ByteArray} {s : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s) (o : CObj) :
    pastTree R o = ancTreeOf s o := by
  have ha : R.anc = fun x => s.env.anc[x]? := funext hR.anc
  have ht : (fun i => (treeIdsRd R i).getD []) = fun i => s.treeIds.getD i [] := by
    funext i
    rw [treeIdsRd_eq hl hR, Std.HashMap.getD_eq_getD_getElem?]
  have hn : (s.env.addChange o.id o.deps).anc.getD o.id {} = s.env.ancOf o.deps := by
    simp [Env.addChange]
  unfold pastTree ancTreeOf
  rw [ha, ancOf_eq, hn, ht]

/-- Expand a new change's tree edits only when it contains tree edits. -/
def treeOps (R : Rd) (o : CObj) : Array Tree.Op :=
  let past := if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false)
    then pastTree R o else []
  (treeExp past (atKey o.edits [])).toArray

theorem treeOps_submit_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) : treeOps R o = t.treeOps.getD o.id #[] := by
  rw [(submit_facts hs).treeOps, Std.HashMap.getD_insert_self]
  unfold treeOps
  split
  · rw [pastTree_eq hl hR]
  · next hn =>
    have he : atKey o.edits [] = [] := by
      unfold atKey
      apply List.filter_eq_nil_iff.2
      intro e he
      have hb := List.any_eq_false.1 (Bool.eq_false_iff.2 hn) e he
      cases e <;> simp_all [CEdit.key]
    rw [he]
    rfl

/-- Apply the new change at one key, using functional post-submit reads. -/
def own (R : Rd) (o : CObj) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (treeOps R o) X
  | _ :: _ => .lines (apply (opsAfter R.op o) (ancAfter R.anc o.id o.deps)
      ((atKey o.edits p).map (·.id)) X.asLines)

/-- Do not build a new change's ancestor set at an untouched line key. -/
def ownFast (R : Rd) (o : CObj) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (treeOps R o) X
  | _ :: _ =>
    let ids := (atKey o.edits p).map (·.id)
    if ids.isEmpty then .lines X.asLines
    else .lines (apply (opsAfter R.op o) (ancAfter R.anc o.id o.deps) ids X.asLines)

theorem ownFast_eq (R : Rd) (o : CObj) (p : Path) (X : FRC) : ownFast R o p X = own R o p X := by
  cases p with
  | nil => rfl
  | cons k ks =>
    unfold ownFast own
    cases he : (atKey o.edits (k :: ks)).map (·.id) with
    | nil => rfl
    | cons x xs => rfl


@[csimp] theorem own_eq_fast : @own = @ownFast := by
  funext R o p X
  exact (ownFast_eq R o p X).symm

theorem own_submit_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) (p : Path) (X : FRC) :
    own R o p X = t.applyOwn o.id p X := by
  cases p with
  | nil =>
    unfold own FState.applyOwn
    rw [treeOps_submit_eq hl hR hs]
  | cons k ks =>
    unfold own
    rw [apply_after_submit_eq hs R.op hR.op R.anc hR.anc]
    change FRC.lines _ = FRC.lines (FL.apply t.env (t.lineIds o.id (k :: ks)) X.asLines)
    rw [(submit_facts hs).lineIds_new]


/-- Object-store replacement does not change the new change's graph work. -/
theorem own_submit_objs_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    (objs : FObjs) {o : CObj} (hs : ({ s with objs } : FState).submit o = some t)
    (p : Path) (X : FRC) : own R o p X = t.applyOwn o.id p X := by
  rw [FState.submit_objs] at hs
  cases ho : s.submit o with
  | none => simp [ho] at hs
  | some u =>
    simp only [ho, Option.map_some, Option.some.injEq] at hs
    subst t
    rw [FState.applyOwn_objs]
    exact own_submit_eq hl hR ho p X

/-- Shapes are preserved by replay independently of the store invariant. -/
theorem shape_replay {s t : FState} (h : s.Shape) {r : Record Cli.Hash}
    (hr : s.replay r = .ok t) : t.Shape := by
  cases r with
  | submit k =>
    unfold FState.replay at hr
    cases ho : s.objs.getObj cobjC k with
    | none => simp [ho] at hr
    | some o =>
      simp only [ho, bind, Option.bind] at hr
      cases hs : s.submit o with
      | none => simp [hs] at hr
      | some u =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at hr
        subst t
        exact (h.submit hs).with_ol _ _
  | land i =>
    unfold FState.replay at hr
    cases hs : s.land i with
    | none => simp [hs] at hr
    | some u =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at hr
      subst t
      exact (h.land hs).with_ol _ _

theorem shape_replays : ∀ (rs : List (Record Cli.Hash)) {s t : FState}, s.Shape →
    rs.foldlM FState.replay s = .ok t → t.Shape
  | [], s, t, h, hr => by cases hr; exact h
  | r :: rs, s, t, h, hr => by
    simp only [List.foldlM_cons, bind, Except.bind] at hr
    cases hs : s.replay r with
    | error e => rw [hs] at hr; cases hr
    | ok u => rw [hs] at hr; exact shape_replays rs (shape_replay h hs) hr

theorem load_shape {ob lb : ByteArray} {s : FState}
    (hl : FState.loadB ob lb = .ok s) : s.Shape := by
  rw [loadB_eq] at hl
  obtain ⟨_, rs, _, _, _, hr⟩ := FState.load_ok hl
  apply shape_replays rs _ hr
  constructor
  · intro p
    change FState.ShapeOK p (({} : PMapF).get p)
    rw [FState.empty_get]
    exact FState.shapeOK_empty p
  · intro i p
    change FState.ShapeOK p ((({} : Std.HashMap Nat PMapF).getD i {}).get p)
    rw [Std.HashMap.getD_empty, FState.empty_get]
    exact FState.shapeOK_empty p

def merge (op : OpRead) (anc : AncRead) (p : Path) (get : Nat → FRC) : List Nat → FRC
  | [] => FRC.empty p
  | [d] => get d
  | d :: e :: ds => join op anc p (get d) (merge op anc p get (e :: ds))

theorem merge_congr (op : OpRead) (anc : AncRead) (p : Path) (f g : Nat → FRC) :
    ∀ ds, (∀ d ∈ ds, f d = g d) → merge op anc p f ds = merge op anc p g ds
  | [], _ => rfl
  | [d], h => h d (by simp)
  | d :: e :: ds, h => by
    simp only [merge]
    rw [h d (by simp), merge_congr op anc p f g (e :: ds) (fun j hj => h j (by simp [hj]))]

theorem merge_eq (s : FState) (p : Path) : ∀ ds,
    merge (fun x => s.env.ops[x]?) (fun x => s.env.anc[x]?) p (fun d => s.snapAt d p) ds =
      s.mergeSnaps p ds
  | [] => rfl
  | [d] => rfl
  | d :: e :: ds => by
    simp only [merge, FState.mergeSnaps]
    rw [join_eq, merge_eq s p (e :: ds)]

def snapshot (R : Rd) (o : CObj) (p : Path) : FRC :=
  own R o p (merge (opsAfter R.op o) (ancAfter R.anc o.id o.deps) p
    (fun d => R.snap d p) o.deps)

/-- The newly landed snapshot at one key, computed through the old reads. -/
theorem snapshot_submit_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) (hd : ∀ d ∈ o.deps, d ∈ s.main.toList) (p : Path) :
    snapshot R o p = (t.landMap o.id o.deps).get p := by
  rw [Mochi.Foot.landMap_at t ((load_shape hl).submit hs)]
  unfold snapshot
  rw [own_submit_eq hl hR hs]
  congr 1
  have ho : opsAfter R.op o = fun x => t.env.ops[x]? := funext (opsAfter_submit_eq hs R.op hR.op)
  have ha : ancAfter R.anc o.id o.deps = fun x => t.env.anc[x]? :=
    funext (ancAfter_submit_eq hs R.anc hR.anc)
  rw [ho, ha]
  apply Eq.trans (merge_congr _ _ p (fun d => R.snap d p) (fun d => t.snapAt d p) o.deps ?_)
    (merge_eq t p o.deps)
  intro d hdm
  have he := hR.snap d (hd d hdm) p
  unfold FState.snapAt
  rw [(submit_facts hs).snaps]
  exact he


/-- Keys written by the new compact change, with exact loader ordering. -/
def writes (R : Rd) (o : CObj) : List Path :=
  (if (treeOps R o).isEmpty then [] else [[]]) ++ keysOf o

theorem writes_submit_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) : writes R o = t.writesOf o.id := by
  unfold writes FState.writesOf
  rw [treeOps_submit_eq hl hR hs, (submit_facts hs).lineOps]
  simp only [Std.HashMap.getD_insert_self, List.map_map, Function.comp_def]
  exact (congrArg (fun ps : List Path =>
    (if (t.treeOps.getD o.id #[]).isEmpty then [] else [[]]) ++ ps) (List.map_id (keysOf o))).symm

def headApply (R : Rd) (o : CObj) (p : Path) : FRC :=
  if p ∈ writes R o then own R o p (R.head p) else R.head p

theorem headApply_submit_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) (p : Path) :
    headApply R o p = (t.headApply o.id).get p := by
  have hh : R.head p = t.head.get p := by
    rw [(submit_facts hs).head]
    exact hR.head p
  rw [FState.headApply_get, ← writes_submit_eq hl hR hs]
  unfold headApply
  split
  · rw [own_submit_eq hl hR hs, hh]
  · exact hh

def useSnapshot (R : Rd) (o : CObj) : Bool :=
  match o.deps, R.headIs with
  | [d], some h => d == h
  | [], none => R.main.isEmpty
  | _, _ => false

theorem useSnapshot_eq (R : Rd) (t : FState) (hm : R.main = t.main) (hh : R.headIs = t.headIs)
    (o : CObj) (m : PMapF) : useSnapshot R o = (t.landHead o.id o.deps m).2.isSome := by
  unfold useSnapshot FState.landHead
  rw [hm, hh]
  cases o.deps with
  | nil =>
    cases t.headIs with
    | none => cases t.main.isEmpty <;> rfl
    | some h => rfl
  | cons d ds =>
    cases ds with
    | nil =>
      cases t.headIs with
      | none => rfl
      | some h =>
        dsimp only
        cases he : d == h <;> rfl
    | cons e ds => rfl

theorem landHead_get_eq (t : FState) (i : Nat) (ds : List Nat) (m : PMapF) (p : Path) :
    (t.landHead i ds m).1.get p =
      if (t.landHead i ds m).2.isSome then m.get p else (t.headApply i).get p := by
  rcases FState.landHead_cases t i ds m with ⟨he, _⟩ | he <;> rw [he] <;> rfl

theorem landHead_tag_eq (t : FState) (i : Nat) (ds : List Nat) (m : PMapF) :
    (t.landHead i ds m).2 = if (t.landHead i ds m).2.isSome then some i else none := by
  rcases FState.landHead_cases t i ds m with ⟨he, _⟩ | he <;> rw [he] <;> rfl

def head (R : Rd) (o : CObj) (p : Path) : FRC :=
  if useSnapshot R o then snapshot R o p else headApply R o p

def headIs (R : Rd) (o : CObj) : Option Nat :=
  if useSnapshot R o then some o.id else none

theorem head_submit_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) (hd : ∀ d ∈ o.deps, d ∈ s.main.toList) (p : Path) :
    head R o p = (t.landHead o.id o.deps (t.landMap o.id o.deps)).1.get p := by
  have hm := hR.main.trans (submit_facts hs).main.symm
  have hh := hR.headIs.trans (submit_facts hs).headIs.symm
  unfold head
  rw [snapshot_submit_eq hl hR hs hd, headApply_submit_eq hl hR hs,
    useSnapshot_eq R t hm hh]
  exact (landHead_get_eq t o.id o.deps (t.landMap o.id o.deps) p).symm

theorem headIs_submit_eq {s t : FState} {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) :
    headIs R o = (t.landHead o.id o.deps (t.landMap o.id o.deps)).2 := by
  have hm := hR.main.trans (submit_facts hs).main.symm
  have hh := hR.headIs.trans (submit_facts hs).headIs.symm
  unfold headIs
  rw [useSnapshot_eq R t hm hh]
  exact (landHead_tag_eq t o.id o.deps (t.landMap o.id o.deps)).symm

/-- The new object's byte-store insertion changes no graph observation. -/
theorem snapshot_submit_objs_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    (objs : FObjs) {o : CObj} (hs : ({ s with objs } : FState).submit o = some t)
    (hd : ∀ d ∈ o.deps, d ∈ s.main.toList) (p : Path) :
    snapshot R o p = (t.landMap o.id o.deps).get p := by
  rw [FState.submit_objs] at hs
  cases ho : s.submit o with
  | none => simp [ho] at hs
  | some u =>
    simp only [ho, Option.map_some, Option.some.injEq] at hs
    subst t
    rw [FState.landMap_objs]
    exact snapshot_submit_eq hl hR ho hd p

theorem head_submit_objs_eq {ob lb : ByteArray} {s t : FState}
    (hl : FState.loadB ob lb = .ok s) {R : Rd} (hR : R.Agrees s)
    (objs : FObjs) {o : CObj} (hs : ({ s with objs } : FState).submit o = some t)
    (hd : ∀ d ∈ o.deps, d ∈ s.main.toList) (p : Path) :
    head R o p = (t.landHead o.id o.deps (t.landMap o.id o.deps)).1.get p := by
  rw [FState.submit_objs] at hs
  cases ho : s.submit o with
  | none => simp [ho] at hs
  | some u =>
    simp only [ho, Option.map_some, Option.some.injEq] at hs
    subst t
    rw [FState.landMap_objs, FState.landHead_objs]
    exact head_submit_eq hl hR ho hd p

theorem headIs_submit_objs_eq {s t : FState} {R : Rd} (hR : R.Agrees s)
    (objs : FObjs) {o : CObj} (hs : ({ s with objs } : FState).submit o = some t) :
    headIs R o = (t.landHead o.id o.deps (t.landMap o.id o.deps)).2 := by
  rw [FState.submit_objs] at hs
  cases ho : s.submit o with
  | none => simp [ho] at hs
  | some u =>
    simp only [ho, Option.map_some, Option.some.injEq] at hs
    subst t
    rw [FState.landMap_objs, FState.landHead_objs]
    exact headIs_submit_eq hR ho


/-- Finite maps contain only this new change; the older store remains a callback. -/
def fromOpMap (m : Std.HashMap Nat COp) (old : OpRead) : OpRead :=
  fun x => match m[x]? with | some o => some o | none => old x

def addOpMap (cid : Nat) (ops : List (Nat × Raw)) (pos : Nat) (m : Std.HashMap Nat COp) : Std.HashMap Nat COp :=
  (ops.foldl (fun (m,j) (i,r) => (m.insert i (⟨i,r,cid,j⟩ : COp), j+1)) (m,pos)).1

theorem addOpMap_eq (cid : Nat) : ∀ (ops : List (Nat × Raw)) (pos : Nat)
    (m : Std.HashMap Nat COp) (old : OpRead) (x : Nat),
    fromOpMap (addOpMap cid ops pos m) old x = register cid ops pos (fromOpMap m old) x
  | [], _, _, _, _ => rfl
  | (i,r)::ops, pos, m, old, x => by
    simp only [addOpMap, List.foldl_cons, register]
    have hf : fromOpMap (m.insert i (⟨i,r,cid,pos⟩ : COp)) old =
        (fun y => if i == y then some ⟨i,r,cid,pos⟩ else fromOpMap m old y) := by
      funext y
      simp only [fromOpMap, Std.HashMap.getElem?_insert]
      cases hb : i == y <;> simp [hb]
    exact (addOpMap_eq cid ops (pos+1) (m.insert i ⟨i,r,cid,pos⟩) old x).trans (congrArg
      (fun f => register cid ops (pos+1) f x) hf)

def newOpMap (o : CObj) : Std.HashMap Nat COp :=
  (keysOf o).foldl (fun m p => addOpMap o.id (lopsOf o p) 0 m) {}

theorem keysOpMap_eq (o : CObj) : ∀ (keys : List Path) (m : Std.HashMap Nat COp) (old : OpRead) (x : Nat),
    fromOpMap (keys.foldl (fun m p => addOpMap o.id (lopsOf o p) 0 m) m) old x =
      (keys.foldl (fun f p => register o.id (lopsOf o p) 0 f) (fromOpMap m old)) x
  | [], _, _, _ => rfl
  | p::ps, m, old, x => by
    simp only [List.foldl_cons]
    rw [keysOpMap_eq]
    have hf : fromOpMap (addOpMap o.id (lopsOf o p) 0 m) old =
        register o.id (lopsOf o p) 0 (fromOpMap m old) := funext (addOpMap_eq o.id _ _ m old)
    rw [hf]

theorem newOpMap_eq (o : CObj) (old : OpRead) (x : Nat) :
    fromOpMap (newOpMap o) old x = opsAfter old o x := by
  unfold newOpMap opsAfter
  rw [keysOpMap_eq]
  have hf : fromOpMap ({} : Std.HashMap Nat COp) old = old := by
    funext x
    simp [fromOpMap]
  rw [hf]

def fromTextMap (m : Std.HashMap Nat ByteArray) (old : Nat → Option ByteArray) : Nat → Option ByteArray :=
  fun x => match m[x]? with | some b => some b | none => old x

def newTextMap (texts : List (Nat × ByteArray)) : Std.HashMap Nat ByteArray :=
  texts.foldr (fun (i,b) m => m.insert i b) {}

theorem newTextMap_eq : ∀ (ts : List (Nat × ByteArray)) (old : Nat → Option ByteArray) (x : Nat),
    fromTextMap (newTextMap ts) old x = (ts.foldr (fun (i,b) f => fun y => if i == y then some b else f y) old) x
  | [], _, _ => by simp [fromTextMap, newTextMap]
  | (i,b)::ts, old, x => by
    simp only [newTextMap, List.foldr_cons, fromTextMap, Std.HashMap.getElem?_insert]
    cases hb : i == x with
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false]
      exact newTextMap_eq ts old x
    | true => simp only [hb, ite_true]
end Mochi.Foot.LandState
