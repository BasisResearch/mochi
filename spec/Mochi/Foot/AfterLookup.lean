import Mochi.Foot.PreviewKeys
import Mochi.Foot.NativePlan
import Mochi.Foot.LandAfter
import Mochi.Foot.DeltaMaps

/-! The generic appended reader keeps only this change's finite lookups.
The old functional overrides and expanded writer keys remain the specification. -/
namespace Mochi.Foot.AfterLookup
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Foot
set_option maxHeartbeats 2000000

theorem register_eq (c : Nat) : ∀ (xs : List (Nat × Lines.Raw)) (pos : Nat) (g : Nat → Option COp),
    addOpsG c pos g xs = LandState.register c xs pos g
  | [],_,_ => rfl
  | (i,r)::xs,pos,g => by
    simp only [addOpsG,LandState.register]
    have he : (fun y => if i = y then some (⟨i,r,c,pos⟩ : COp) else g y) =
        (fun y => if i == y then some (⟨i,r,c,pos⟩ : COp) else g y) := by
      funext y
      by_cases hi : i = y <;> simp [hi]
    rw [he]
    exact register_eq c xs (pos+1) _

theorem ops_eq (o : CObj) (g : Nat → Option COp) : opsAfter o g = LandState.opsAfter g o := by
  unfold opsAfter LandState.opsAfter
  simp only [register_eq]

theorem mapped_ops_eq (o : CObj) (g : Nat → Option COp) :
    LandState.fromOpMap (LandState.newOpMap o) g = opsAfter o g := by
  funext x
  exact (LandState.newOpMap_eq o g x).trans (congrFun (ops_eq o g).symm x)

theorem writes_eq (o : CObj) : (Mochi.Forge.Thin.expandT o).writes = o.edits.map CEdit.key := by
  simp only [Mochi.Forge.Thin.expandT,Change.writes,List.map_map]
  congr 1
  funext e
  cases e <;> rfl

/-- Most line IDs predate a new change. Compute an actual lower bound
rather than assuming that all submitted IDs are fresh or sorted. -/
def lower (ts : List (Nat × ByteArray)) (n : Nat) : Nat :=
  ts.foldl (fun a p => min a p.1) n

theorem lower_le (ts : List (Nat × ByteArray)) (n : Nat) : lower ts n ≤ n := by
  induction ts generalizing n with
  | nil => exact Nat.le_refl _
  | cons t ts ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem before_lower (ts : List (Nat × ByteArray)) (n x : Nat) (hx : x < lower ts n) :
    ts.lookup x = none := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,b⟩ := t
    change x < lower ts (min n i) at hx
    have h : x < i := Nat.lt_of_lt_of_le hx (Nat.le_trans (lower_le _ _) (Nat.min_le_right _ _))
    simp [List.lookup_cons, show (x == i) = false from beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h), ih _ hx]

theorem textMap_eq (ts : List (Nat × ByteArray)) (x : Nat) :
    (LandState.newTextMap ts)[x]? = ts.lookup x := by
  induction ts with
  | nil => simp [LandState.newTextMap]
  | cons t ts ih =>
    obtain ⟨i,b⟩ := t
    simp only [LandState.newTextMap,List.foldr_cons,Std.HashMap.getElem?_insert,List.lookup_cons] at *
    by_cases h : x = i
    · subst i; simp
    · simp [show (x == i) = false from beq_eq_false_iff_ne.mpr h, Ne.symm h, ih]

/-- A submitted change has one lower bound and a strict first-hit index.
Keep the index as a value so native code shares it across line lookups. -/
structure TextIndex where
  lo : Nat
  table : Thunk (Std.HashMap Nat ByteArray)

@[noinline] def textIndex (ts : List (Nat × ByteArray)) (n : Nat) : Option TextIndex :=
  if ts.isEmpty then none else
  some ⟨lower ts n, Thunk.pure (LandState.newTextMap ts)⟩

@[inline] def textRoute {α : Type} (ix : Option TextIndex)
    (old : Nat → α) (probe : Std.HashMap Nat ByteArray → Nat → α) (x : Nat) : α :=
  match ix with
  | none => old x
  | some i => if x < i.lo then old x else probe i.table.get x

@[noinline] def textReader (ix : Option TextIndex) (old : Nat → Option ByteArray)
    (x : Nat) : Option ByteArray :=
  textRoute ix old (fun m => LandState.fromTextMap m old) x

theorem textReader_eq (ts : List (Nat × ByteArray)) (n : Nat)
    (old : Nat → Option ByteArray) :
    textReader (textIndex ts n) old = fun x => match ts.lookup x with | some b => some b | none => old x := by
  unfold textIndex
  split
  · next h => rw [List.isEmpty_iff.mp h]; rfl
  · funext x
    dsimp only [textReader,textRoute]
    by_cases hx : x < lower ts n
    · simp only [ite_eq_left hx, before_lower ts n x hx]
    · simp only [ite_eq_right hx]
      change LandState.fromTextMap (LandState.newTextMap ts) old x = _
      rw [LandState.fromTextMap, textMap_eq]
      cases ts.lookup x <;> rfl

/-- Count probes of this change's table, excluding older readers. -/
def probes (ts : List (Nat × ByteArray)) (n : Nat) (xs : List Nat) : Nat :=
  xs.countP (textRoute (textIndex ts n) (fun _ => false) (fun _ _ => true))

theorem probes_bound (ts n xs) : probes ts n xs ≤ xs.length := by
  exact List.countP_le_length

theorem probes_old (ts n xs) (h : ∀ x ∈ xs, x < lower ts n) : probes ts n xs = 0 := by
  apply List.countP_eq_zero.mpr
  intro x hx
  unfold textIndex
  split <;> simp [textRoute,h x hx]

#print axioms textReader_eq
#print axioms probes_bound
#print axioms probes_old


@[noinline] def submitted (R : Rd2) (hh : Cli.Hash) (o : CObj) : Rd2 :=
  let om := LandState.newOpMap o
  let written := Std.HashSet.ofList (o.edits.map CEdit.key)
  let writePaths := (if (topsNew R o).isEmpty then [] else [[]]) ++ keysOf o
  {R with
    storeOrder := R.storeOrder.push o.id
    nextId := ((FState.idsOf o).foldl max (R.nextId - 1)) + 1
    nextChange := max R.nextChange (o.id+1)
    log := R.log ++ [.submit hh]
    obj := fun i => if o.id = i then some o else R.obj i
    writers := fun p => R.writers p ++ if written.contains p then [o.id] else []
    op := fun x => match om[x]? with | some co => some co | none => R.op x
    anc := fun x => if o.id = x then some (ancOfR R.toRd o.deps) else R.anc x
    text := textReader (textIndex o.texts R.nextId) R.text
    tops := fun i => if o.id = i then topsNew R o else R.tops i
    tids := fun i => if o.id = i then (atKey o.edits []).map CEdit.id else R.tids i
    lids := fun i p => if o.id = i then (atKey o.edits p).map CEdit.id else R.lids i p
    wrt := fun i => if o.id = i then writePaths else R.wrt i}

theorem submitted_eq (R : Rd2) (hh : Cli.Hash) (o : CObj) : submitted R hh o = R.submitted hh o := by
  have hop := mapped_ops_eq o R.op
  unfold LandState.fromOpMap at hop
  simp only [submitted, textReader_eq, Rd2.submitted]
  congr 2
  · funext p
    simp only [writes_eq,Std.HashSet.contains_ofList,List.mem_eraseDups]
    by_cases hp : p ∈ o.edits.map CEdit.key <;> simp [hp]

def submit (g : Cli.Hash → Option ByteArray) (R : Rd2) (hh : Cli.Hash) : Except String Rd2 := do
  let some o := (g hh).bind (decB cobjB) | throw "missing or undecodable object"
  if (R.obj o.id).isSome then throw s!"duplicate change {o.id}"
  pure (submitted R hh o)

theorem submit_eq (g : Cli.Hash → Option ByteArray) (R : Rd2) (hh : Cli.Hash) : submit g R hh = rsubmit g R hh := by
  simp only [submit,rsubmit,submitted_eq]
  rfl

def step (g : Cli.Hash → Option ByteArray) (R : Rd2) : Record Cli.Hash → Except String Rd2
  | .submit h => submit g R h
  | .land c => rland R c

theorem step_eq (g : Cli.Hash → Option ByteArray) : step g = rafterStep g := by
  funext R r
  cases r <;> simp only [step,rafterStep,submit_eq]

def after2 (R : Rd2) (X : RdX) (xs ys : List Bytes) : Except String Rd2 := do
  let some g := putsF X.objAt xs | throw "hash collision in .mochi/objects"
  let some rs := ys.mapM (Record.codec Codec.bytes).decode | throw "undecodable record in .mochi/log"
  rs.foldlM (step g) {R with hasObj := fun k => (g k).isSome}

theorem after2_eq (R : Rd2) (X : RdX) (xs ys : List Bytes) : after2 R X xs ys = R.after X xs ys := by
  simp only [after2,Rd2.after,step_eq]
  rfl

-- The boot cache remains valid on append. A miss (a change after
-- boot) still consults the complete object on this exact reader.
def indexed (cache : KeyCache) (D : StoreRd) (xs ys : List Bytes) : Except String StoreRd := do
  let base := { Rd2.ofRd D.reads with tids := PreviewKeys.ids cache D.reads }
  let R ← after2 base ⟨D.objects⟩ xs ys
  let some g := putsF D.objects xs | throw "hash collision in .mochi/objects"
  pure ⟨R.toRd,g⟩

theorem indexed_eq (cache : KeyCache) (D : StoreRd) (hc : cache.Valid D.reads) (xs ys : List Bytes) :
    indexed cache D xs ys = D.after xs ys := by
  have ht : PreviewKeys.ids cache D.reads = tidsOf D.reads := by
    rw [PreviewKeys.ids_eq cache D.reads hc]
    funext i
    simp only [treeIdsRd,tidsOf]
    cases D.reads.obj i <;> rfl
  simp only [indexed,ht,StoreRd.after,after2_eq]
  rfl

def after := indexed ⟨{}⟩

theorem after_eq (D : StoreRd) (xs ys : List Bytes) : after D xs ys = D.after xs ys := by
  exact indexed_eq _ D (by intro i m h; simp at h) xs ys

def ops (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : Remote.RdMachine.FOps :=
  {Remote.RdMachine.opsNative prov rows objects log D with after := fun R b => after R b.objs b.recs}

theorem ops_eq_native (prov rows objects log D) :
    ops prov rows objects log D = Remote.RdMachine.opsNative prov rows objects log D := by
  simp only [ops,after_eq]
  rfl

#print axioms register_eq
#print axioms ops_eq
#print axioms mapped_ops_eq
#print axioms writes_eq
#print axioms submitted_eq
#print axioms submit_eq
#print axioms step_eq
#print axioms after2_eq
#print axioms after_eq
#print axioms ops_eq_native
end Mochi.Foot.AfterLookup
