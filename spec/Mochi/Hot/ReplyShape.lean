import Mochi.Hot.OwnSparse

/-! Ownership and report labels observe paths, tree operations and metadata,
not the payload of historical line operations. Keep one shared line marker. -/
namespace Mochi.Impl.Agent.ReplyShape
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def blank : Lines.Op := ⟨0, .del 0, []⟩

def edit : Edit R → Edit R
  | ⟨[], o⟩ => ⟨[], o⟩
  | ⟨k :: ks, _⟩ => ⟨k :: ks, blank⟩

def shape (c : Change R) : Change R := {c with edits := c.edits.map edit}

@[simp] theorem id (c : Change R) : (shape c).id = c.id := rfl
@[simp] theorem info (c : Change R) : (shape c).info = c.info := rfl

@[simp] theorem writes (c : Change R) : (shape c).writes = c.writes := by
  simp only [shape, Change.writes, List.map_map]
  congr 1
  funext e
  obtain ⟨p,o⟩ := e
  cases p <;> rfl

@[simp] theorem tree (c : Change R) : (shape c).opsAt treePath = c.opsAt treePath := by
  simp only [shape, Change.opsAt, List.filterMap_map]
  congr 1
  funext e
  obtain ⟨p,o⟩ := e
  cases p <;> rfl

@[simp] theorem removes (c : Change R) (f : Nat) : removesB (shape c) f = removesB c f := by
  simp only [removesB, tree]

@[simp] theorem resolved (c : Change R) : resolvedIds (shape c) = resolvedIds c := rfl

@[simp] theorem deps (S : List (Change R)) : depPairs (S.map shape) = depPairs S := by
  simp only [depPairs, List.flatMap_map, shape]

/-- The source's documents and tree remain the actual ones. -/
def source (s : Repo.Src) : Repo.Src := {s with store := s.store.map shape}

@[simp] theorem landed (s : Repo.Src) : landedF (source s) = (landedF s).map shape := by
  simp only [landedF, source, List.filter_map, Function.comp_def, id]

@[simp] theorem written (s : Repo.Src) (q : Nat → Bool) :
    writtenInodesF (source s) q = writtenInodesF s q := by
  simp only [writtenInodesF, landed, List.flatMap_map, writes]

@[simp] theorem settles (s : Repo.Src) (f : Nat) (c r : Change R) :
    settlesH (source s) f (shape c) (shape r) = settlesH s f c r := by
  simp only [settlesH, source, removes, resolved, deps, id]

@[simp] theorem droppedBy (s : Repo.Src) (f : Nat) : droppedByF (source s) f = droppedByF s f := by
  simp only [droppedByF, landed, List.filter_map, List.any_map, settles, writes,
    List.map_map, Function.comp_def, id]

@[simp] theorem droppedOn (s : Repo.Src) (q : Nat → Bool) :
    droppedOnF (source s) q = droppedOnF s q := by
  have hg : gone (source s) = gone s := rfl
  simp only [droppedOnF, written, droppedBy, hg]

@[simp] theorem own (s : Repo.Src) (c : Change R) :
    ResolveOwn.ownCheap (source s) c = ResolveOwn.ownCheap s c := by
  simp only [ResolveOwn.ownCheap, ResolveOwn.own_eq, droppedOwn_eq_S,
    droppedOwnS, droppedOn]

def compactEdit : CEdit → Edit R
  | .tree i r => ⟨[], (⟨i,r,[]⟩ : Tree.Op)⟩
  | .line k ks _ _ => ⟨k :: ks, blank⟩

def compact (o : CObj) : Change R := ⟨o.id,o.deps,o.edits.map compactEdit,o.reads,o.info⟩

theorem compact_eq (o : CObj) : compact o = shape (Thin.expandT o) := by
  simp only [compact, shape, Thin.expandT, List.map_map]
  congr 1
  congr 1
  funext e
  cases e <;> rfl

def store (st : FState) : List (Change R) :=
  st.storeOrder.toList.filterMap fun i => st.changes[i]?.map compact

theorem store_eq (st : FState) : store st = (Thin.storeOfT st).map shape := by
  simp only [store, Thin.storeOfT, List.map_filterMap, Option.map_map]
  congr 1
  funext i
  cases st.changes[i]? <;> simp only [Option.map_none, Option.map_some, compact_eq, Function.comp_def]

@[simp] theorem labels (S : List (Change R)) (i : ChangeId) :
    agentOf (S.map shape) i = agentOf S i := by
  simp only [agentOf, List.find?_map, Function.comp_def, id, Option.map_map]
  rfl

@[simp] theorem changeLabel_eq (S : List (Change R)) (i : ChangeId) :
    changeLabel (S.map shape) i = changeLabel S i := by
  simp only [changeLabel, List.find?_map, Function.comp_def, id]
  cases S.find? (·.id == i) <;> rfl

@[simp] theorem source_with (st : FState) (S : List (Change R)) :
    srcWith st (S.map shape) = source (srcWith st S) := rfl

@[simp] theorem showKey_eq (s : Repo.Src) : showKey (source s) = showKey s := rfl
@[simp] theorem pathOrInode_eq (s : Repo.Src) : pathOrInode (source s) = pathOrInode s := rfl

@[simp] theorem reportJ_eq (s : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    reportJ (source s) (S.map shape) c r = reportJ s S c r := by
  simp only [reportJ, staleJ, labels, showKey_eq]

@[simp] theorem reportLines_eq (s : Repo.Src) (S : List (Change R)) (r : Report) :
    reportLines (source s) (S.map shape) r = reportLines s S r := by
  simp only [reportLines, changeLabel_eq, showKey_eq]

@[simp] theorem events_eq (n : Nat) (w : String) (s : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    landEvents n w (source s) (S.map shape) c r = landEvents n w s S c r := by
  simp only [landEvents, reportJ_eq, staleJ, labels, showKey_eq]

end Mochi.Impl.Agent.ReplyShape
