import Mochi.Impl.Fast.LinesClassBatch
import Mochi.Impl.Fast.LinesSharedEq

namespace Mochi.Impl.Fast.FL

def graphEq (a b : FL) : Bool :=
  sharedSetEq a.verts b.verts &&
    @sharedMapEq (List FEdge) (sharedListDecEq (α := FEdge)) a.inc b.inc &&
      sharedSetEq a.dead b.dead

theorem graphEq_fields (a b : FL) : graphEq a b = true ↔
    (a.verts = b.verts ∧ a.inc = b.inc) ∧ a.dead = b.dead := by
  simp only [graphEq, Bool.and_eq_true, sharedMapEq_true, sharedSetEq_true]

theorem classTransfer {a b : FL} {m : ClassMemo} (h : m.OK a)
    (hv : a.verts = b.verts) (hi : a.inc = b.inc) (hd : a.dead = b.dead) : m.OK b := by
  cases a
  cases b
  cases hv
  cases hi
  cases hd
  exact ⟨h.live, h.bad, h.covers⟩

structure GraphMemo where
  snap : FL
  classes : ClassMemo

def GraphMemo.OK (m : GraphMemo) : Prop := m.classes.OK m.snap

def GraphMemoOK (old : Option GraphMemo) : Prop :=
  ∀ m, old = some m → m.OK

def checkGraph (s : FL) (result : FL × ClassMemo) : Option GraphMemo :=
  if graphEq result.1 s then some ⟨s, result.2⟩ else none

theorem checkGraph_ok (s : FL) (result : FL × ClassMemo)
    (h : result.2.OK result.1) : GraphMemoOK (checkGraph s result) := by
  intro g hg
  unfold checkGraph at hg
  split at hg
  · next he =>
    cases hg
    obtain ⟨⟨hv, hi⟩, hd⟩ := (graphEq_fields _ _).1 he
    exact classTransfer h hv hi hd
  · cases hg

def graphFresh (E : Env) (s : FL) : Option GraphMemo :=
  checkGraph s (classApplyBatch E s.opsRev.reverse empty {})

theorem graphFresh_ok (E : Env) (s : FL) : GraphMemoOK (graphFresh E s) :=
  checkGraph_ok s _ (classApplyBatch_ok E _ class_empty_ok)

def graphCached (E : Env) (s : FL) (old : Option GraphMemo) : Option GraphMemo :=
  match old with
  | none => graphFresh E s
  | some m => match appended m.snap.opsRev s.opsRev with
    | none => graphFresh E s
    | some delta => checkGraph s (classApplyBatch E delta m.snap m.classes)

theorem graphCached_ok (E : Env) (s : FL) (old : Option GraphMemo)
    (h : GraphMemoOK old) : GraphMemoOK (graphCached E s old) := by
  cases old with
  | none => exact graphFresh_ok E s
  | some m =>
    simp only [graphCached]
    cases appended m.snap.opsRev s.opsRev with
    | none => exact graphFresh_ok E s
    | some delta => exact checkGraph_ok s _ (classApplyBatch_ok E delta (h m rfl))


theorem checkGraph_snap {s : FL} {result : FL × ClassMemo} {g : GraphMemo}
    (h : checkGraph s result = some g) : g.snap = s := by
  unfold checkGraph at h
  split at h
  · cases h; rfl
  · cases h

theorem graphCached_snap (E : Env) (s : FL) (old : Option GraphMemo) {g : GraphMemo}
    (h : graphCached E s old = some g) : g.snap = s := by
  cases old with
  | none => exact checkGraph_snap h
  | some m =>
    unfold graphCached at h
    cases hd : appended m.snap.opsRev s.opsRev <;> simp only [hd] at h
    · exact checkGraph_snap h
    · exact checkGraph_snap h

def cleanClass (s : FL) (ord : Option (Array Nat)) (m : ClassMemo) : Bool :=
  if classZombie m then false else
  match ord with
  | none => false
  | some ord =>
    let rank := rankList ord.toList 1 {}
    let live := classLive m ord
    rankedOK s rank ord.size && (s.verts.toList.all fun x => rank.contains x) && chainF s ord live

theorem cleanClass_eq {s : FL} {m : ClassMemo} (h : m.OK s)
    (ord : Option (Array Nat)) : cleanClass s ord m = cleanFromOrder s ord := by
  simp only [cleanClass, cleanFromOrder, classZombie_eq h, classLive_eq h]
  rfl

def graphClean (E : Env) (s : FL) (ord : Option (Array Nat)) (old : Option GraphMemo) :
    Bool × Option GraphMemo :=
  let out := graphCached E s old
  (match out with
    | none => cleanFromOrder s ord
    | some g => cleanClass s ord g.classes, out)

theorem graphClean_eq (E : Env) (s : FL) (ord : Option (Array Nat))
    (old : Option GraphMemo) (h : GraphMemoOK old) :
    (graphClean E s ord old).1 = cleanFromOrder s ord := by
  have good := graphCached_ok E s old h
  unfold graphClean
  cases hg : graphCached E s old with
  | none => rfl
  | some g =>
    have hm : g.classes.OK s := by
      rw [← graphCached_snap E s old hg]
      exact good g hg
    exact cleanClass_eq hm ord


def cleanCached2 (E : Env) (s : FL) (order : Option OrdMemo) (graph : Option GraphMemo) :
    Bool × Option OrdMemo × Option GraphMemo :=
  let ord := ordCached E s.opsRev order
  let result := graphClean E s (orderFromState ord.1) graph
  (result.1, ord.2, result.2)

theorem cleanCached2_eq (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (h : GraphMemoOK graph) :
    ((cleanCached2 E s order graph).1, (cleanCached2 E s order graph).2.1) =
      cleanCached E s order := by
  simp only [cleanCached2, cleanCached, graphClean_eq E s _ graph h]

theorem cleanCached2_graph_ok (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (h : GraphMemoOK graph) :
    GraphMemoOK (cleanCached2 E s order graph).2.2 := graphCached_ok E s graph h

#print axioms graphEq_fields
#print axioms classTransfer
#print axioms graphCached_ok
#print axioms cleanClass_eq
#print axioms graphClean_eq
#print axioms cleanCached2_eq
#print axioms cleanCached2_graph_ok
end Mochi.Impl.Fast.FL
