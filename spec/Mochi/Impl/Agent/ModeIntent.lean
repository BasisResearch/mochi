import Mochi.Impl.Agent.Cli

/-! Intent and the object appended by a landing's mode step. -/
namespace Mochi.Impl.Agent.ModeIntent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

abbrev tops (s : FState) := (s.headView.get treePath).treeOps.toList
abbrev snap (s : FState) (i : ChangeId) := (s.snapAt i treePath).treeOps.toList
abbrev files (s : FState) :=
  (liveFiles (tops s) (lenientTree (tops s))).filter fun x => !x.2.contains ".mochi"
abbrev candidates (s : FState) (ms : List (List String × Tree.Kind)) :=
  modeOpsFor (tops s) (lenientTree (tops s)) (files s) ms

/-- The numbered base and submitted snapshot are both on main. -/
structure Context (s : FState) (inp : Input) (n c : ChangeId) : Prop where
  base : Base.parse inp.base = some (.change n)
  last : s.main.back? = some c
  hasBase : s.main.contains n = true
  hasLast : s.main.contains c = true

variable {st s result : FState} {inp : Input} {n c : ChangeId}
  {ms : List (List String × Tree.Kind)} {acts out : List Action} {ag it : String}

abbrev previous (s : FState) (inp : Input) (n : ChangeId) (f : Tree.Inode) : Tree.Kind :=
  ((modePrior (tops s) inp.modes (modeOpsForInput (tops s) inp.modes)).lookup f).getD
    ((TreeK.modeOf (snap s n) f).getD .file)

theorem selected (h : Context s inp n c) (walk : inp.modes = some ms) (op : ModeOp) :
    op ∈ landingModes s inp ↔ op ∈ candidates s ms ∧
      previous s inp n op.1 ≠ op.2.2.2 ∧
      (lenientTree (snap s c)).lookup op.1 = some (op.2.1, op.2.2.1) := by
  simp only [landingModes, walk]
  rw [mem_editedModes h.base h.last h.hasBase h.hasLast]
  simp [previous, walk, modeOpsForInput, modeEdit, candidates, snap, tops, files]

/-- Even if the head differs, an unchanged effective mode or an absent submitted
location cannot by itself cause any mode actions. -/
theorem modeStep_empty (after : afterOnW st acts = some (.ok s))
    (h : Context s inp n c) (walk : inp.modes = some ms)
    (skip : ∀ op ∈ candidates s ms,
      previous s inp n op.1 = op.2.2.2 ∨
      (lenientTree (snap s c)).lookup op.1 ≠ some (op.2.1, op.2.2.1)) :
    modeStep st acts inp ag it = [] := by
  have empty : landingModes s inp = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun op hop => ?_
    obtain ⟨candidate, changed, live⟩ := (selected h walk op).mp hop
    exact (skip op candidate).elim changed (fun absent => absent live)
  simp [modeStep, after, empty, modeChange]

/-- The object in the append, including the edit IDs assigned by doChmods. -/
def object (s : FState) (ops : List ModeOp) (ag it : String) : CObj :=
  ⟨s.nextChange, s.frontier, [], ⟨ag, it⟩, ops.zipIdx.map fun ((f,p,k,m), j) =>
    .tree (s.nextId + j) (.chmod f p k m), []⟩

theorem append_eq {ops : List ModeOp}
    (ok : s.doChmods ops ag it = .ok (result, out)) :
    ∃ hash : Cli.Hash, out = [
      .append objFile (frame (cobjC.enc (object s ops ag it))),
      .append logFile (writeRecords Codec.bytes [.submit hash, .land s.nextChange]),
      say s!"change {s.nextChange} landed\n"] := by
  unfold FState.doChmods at ok
  dsimp only at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok; exact ⟨_, rfl⟩
      · cases ok
    · cases ok
  · cases ok

theorem object_iff (s : FState) (ops : List ModeOp) (ag it : String) (op : ModeOp) :
    (∃ id, CEdit.tree id (.chmod op.1 op.2.1 op.2.2.1 op.2.2.2) ∈
      (object s ops ag it).edits) ↔ op ∈ ops := by
  rcases op with ⟨f, p, k, m⟩
  constructor
  · rintro ⟨id, hm⟩
    obtain ⟨⟨⟨a,b,d,e⟩,j⟩, hj, eq⟩ := List.mem_map.mp hm
    simp only [CEdit.tree.injEq, Tree.Raw.chmod.injEq] at eq
    rcases eq with ⟨_, rfl, rfl, rfl, rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨j, List.mem_zipIdx_iff_getElem?.mp hj⟩
  · intro hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨s.nextId + j, List.mem_map.mpr
      ⟨((f,p,k,m), j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩⟩

/-- The complete appended batch. The equivalence also rules out an unrelated
chmod in a batch that has a legitimate edit on some other file. -/
def Emitted (batch : List Action) (s : FState) (inp : Input) (n c : ChangeId)
    (ms : List (List String × Tree.Kind)) (op : ModeOp) : Prop :=
  ∃ (o : CObj) (hash : Cli.Hash),
    batch = [.append objFile (frame (cobjC.enc o)),
      .append logFile (writeRecords Codec.bytes [.submit hash, .land s.nextChange]),
      say s!"change {s.nextChange} landed\n"] ∧
    (∃ id, CEdit.tree id (.chmod op.1 op.2.1 op.2.2.1 op.2.2.2) ∈ o.edits) ∧
    ∀ q : ModeOp, (∃ id, CEdit.tree id (.chmod q.1 q.2.1 q.2.2.1 q.2.2.2) ∈ o.edits) ↔
      q ∈ candidates s ms ∧ previous s inp n q.1 ≠ q.2.2.2 ∧
      (lenientTree (snap s c)).lookup q.1 = some (q.2.1, q.2.2.1)

variable {f : Tree.Inode} {p : List String} {loc : Tree.Loc} {kind : Tree.Kind}

/-- From the workspace walk and the live file to the chmod in the actual
object append. The submitted snapshot must still place the inode here. -/
theorem modeStep_emits (after : afterOnW st acts = some (.ok s))
    (h : Context s inp n c) (walk : inp.modes = some ms)
    (file : (f, p) ∈ files s) (place : (lenientTree (tops s)).lookup f = some loc)
    (live : (lenientTree (snap s c)).lookup f = some loc)
    (want : (ms.lookup p).getD .file = kind)
    (diff : (TreeK.modeOf (tops s) f).getD .file ≠ kind)
    (edit : previous s inp n f ≠ kind)
    (ok : s.doChmods (landingModes s inp) ag s!"{it} (file modes)" = .ok (result, out)) :
    modeStep st acts inp ag it = out ∧
    Emitted (modeStep st acts inp ag it) s inp n c ms (f, loc.1, loc.2, kind) := by
  have candidate : (f, loc.1, loc.2, kind) ∈ candidates s ms := by
    refine List.mem_filterMap.mpr ⟨(f,p), file, ?_⟩
    simp [want, Ne.symm diff, place]
  have member : (f, loc.1, loc.2, kind) ∈ landingModes s inp :=
    (selected h walk _).mpr ⟨candidate, edit, live⟩
  have nonempty : (landingModes s inp).isEmpty = false := by
    cases e : landingModes s inp with
    | nil => rw [e] at member; cases member
    | cons => rfl
  have step : modeStep st acts inp ag it = out := by
    simp only [modeStep, after, modeChange, nonempty, Bool.false_eq_true, ite_false, ok]
  obtain ⟨hash, eq⟩ := append_eq ok
  exact ⟨step, object s (landingModes s inp) ag s!"{it} (file modes)", hash,
    step.trans eq, (object_iff _ _ _ _ _).mpr member,
    fun q => (object_iff _ _ _ _ q).trans (selected h walk q)⟩

/-- A new executable or link, including a rename to a fresh inode. -/
theorem modeStep_new (after : afterOnW st acts = some (.ok s))
    (h : Context s inp n c) (walk : inp.modes = some ms)
    (file : (f, p) ∈ files s) (place : (lenientTree (tops s)).lookup f = some loc)
    (live : (lenientTree (snap s c)).lookup f = some loc)
    (reported : ms.lookup p = some kind) (special : kind = .exe ∨ kind = .link)
    (plain : (TreeK.modeOf (tops s) f).getD .file = .file)
    (fresh : previous s inp n f = .file)
    (ok : s.doChmods (landingModes s inp) ag s!"{it} (file modes)" = .ok (result, out)) :
    Emitted (modeStep st acts inp ag it) s inp n c ms (f, loc.1, loc.2, kind) := by
  have ne : Tree.Kind.file ≠ kind := by rcases special with rfl | rfl <;> decide
  exact (modeStep_emits (kind := kind) after h walk file place live (by simp [reported])
    (by rw [plain]; exact ne) (by rw [fresh]; exact ne) ok).2

/-- A deliberate drop is represented by absence from the non-plain walk. -/
theorem modeStep_drop (after : afterOnW st acts = some (.ok s))
    (h : Context s inp n c) (walk : inp.modes = some ms)
    (file : (f, p) ∈ files s) (place : (lenientTree (tops s)).lookup f = some loc)
    (live : (lenientTree (snap s c)).lookup f = some loc)
    (plain : ms.lookup p = none)
    (head : TreeK.modeOf (tops s) f = some .exe)
    (was : previous s inp n f = .exe)
    (ok : s.doChmods (landingModes s inp) ag s!"{it} (file modes)" = .ok (result, out)) :
    Emitted (modeStep st acts inp ag it) s inp n c ms (f, loc.1, loc.2, .file) := by
  exact (modeStep_emits (kind := .file) after h walk file place live (by simp [plain])
    (by simp [head]) (by simp [was]) ok).2

/-- A recorded executable mode makes a plain walk a deliberate drop,
regardless of which agent submits it. -/
theorem modeStep_undo_exe (after : afterOnW st acts = some (.ok s))
    (h : Context s inp n c) (walk : inp.modes = some ms)
    (file : (f, p) ∈ files s) (place : (lenientTree (tops s)).lookup f = some loc)
    (live : (lenientTree (snap s c)).lookup f = some loc)
    (plain : ms.lookup p = none) (head : TreeK.modeOf (tops s) f = some .exe)
    (prior : (modePrior (tops s) inp.modes (modeOpsForInput (tops s) inp.modes)).lookup f =
      some .exe)
    (ok : s.doChmods (landingModes s inp) ag s!"{it} (file modes)" = .ok (result, out)) :
    Emitted (modeStep st acts inp ag it) s inp n c ms (f, loc.1, loc.2, .file) := by
  exact modeStep_drop after h walk file place live plain head (by simp [previous, prior]) ok

#print axioms modeStep_undo_exe

#print axioms selected
#print axioms modeStep_empty
#print axioms append_eq
#print axioms object_iff
#print axioms modeStep_emits
#print axioms modeStep_new
#print axioms modeStep_drop
end Mochi.Impl.Agent.ModeIntent
