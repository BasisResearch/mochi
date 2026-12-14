import Mochi.Remote.ReplanPrepared
import Mochi.Remote.TreeGuardMemo
import Mochi.Hot.BaseScanIndexed

/-! Exact directory analyses are request-local and independent of line texts.
A main update that leaves a directory graph unchanged reuses every projection. -/
namespace Mochi.Remote.TreeScene
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

abbrev Pairs := List (Tree.Inode × List String)
abbrev BaseData := Pairs × Pairs
structure Data where
  live : Option Pairs
  base : Option BaseData

def liveCompute (a : Array Tree.Op) : Option Pairs :=
  (TreeK.flatten ⟨a.toList⟩).map (liveFiles a.toList)

def baseCompute (a : Array Tree.Op) : BaseData :=
  let ops := a.toList
  let info := BaseScan.tree ops
  ((liveFiles ops info.1).filter fun x => !x.2.contains ".mochi",
   info.2.eraseDups.map fun f => (f, (lastPath ops (ops.length + 1) f).getD []))

def compute (a : Array Tree.Op) (needBase : Bool) : Data :=
  ⟨liveCompute a, if needBase then some (baseCompute a) else none⟩

structure Entry where
  ops : Array Tree.Op
  data : Data
abbrev Memo := List Entry
def Valid (a : Array Tree.Op) (d : Data) : Prop :=
  d.live = liveCompute a ∧ ∀ b, d.base = some b → b = baseCompute a
def Sound (m : Memo) : Prop := ∀ e ∈ m, Valid e.ops e.data

theorem empty_sound : Sound [] := by simp [Sound]

theorem compute_valid (a : Array Tree.Op) (b : Bool) : Valid a (compute a b) := by
  cases b <;> simp [Valid, compute]

def accepts (a : Array Tree.Op) (needBase : Bool) (e : Entry) : Bool :=
  TreeGuardMemo.same e.ops a && (!needBase || e.data.base.isSome)

def get (m : Memo) (a : Array Tree.Op) (needBase : Bool) : Data × Memo :=
  match m.find? (accepts a needBase) with
  | some e => (e.data, m)
  | none => let d := compute a needBase; (d, (⟨a, d⟩ :: m).take 4)

theorem accepted_eq {a : Array Tree.Op} {b : Bool} {e : Entry} (h : accepts a b e = true) : e.ops = a := by
  have hp : TreeGuardMemo.same e.ops a = true ∧ (!b || e.data.base.isSome) = true := by
    simpa only [accepts, Bool.and_eq_true] using h
  exact TreeGuardMemo.same_eq hp.1

theorem get_valid {m : Memo} (h : Sound m) (a : Array Tree.Op) (b : Bool) : Valid a (get m a b).1 := by
  unfold get
  split
  · next e he =>
    have hk : e.ops = a := accepted_eq (List.find?_some (p := accepts a b) he)
    rw [← hk]
    exact h e (List.mem_of_find?_eq_some he)
  · exact compute_valid a b

theorem get_base {m : Memo} (h : Sound m) (a : Array Tree.Op) :
    (get m a true).1.base = some (baseCompute a) := by
  unfold get
  split
  · next e he =>
    have hp := List.find?_some (p := accepts a true) he
    have hk : e.ops = a := accepted_eq hp
    have hv := h e (List.mem_of_find?_eq_some he)
    cases hb : e.data.base with
    | none => simp [accepts, hb] at hp
    | some b =>
      have hd := hv.2 b hb
      rw [hd, hk]
  · rfl

theorem get_sound {m : Memo} (h : Sound m) (a : Array Tree.Op) (b : Bool) : Sound (get m a b).2 := by
  unfold get
  split
  · exact h
  · intro e he
    have he := List.mem_of_mem_take he
    rcases List.mem_cons.1 he with rfl | he
    · exact compute_valid a b
    · exact h e he

def data (m : Memo) (v : FView) (needBase : Bool) : Data := (get m (v.get treePath).treeOps needBase).1

theorem live_eq {m : Memo} (h : Sound m) (v : FView) : (data m v false).live = viewLive v := by
  exact (get_valid h (v.get treePath).treeOps false).1

def cache (m : Memo) (v : FView) : FileCache :=
  let fs := Thunk.mk fun _ => ((data m v false).live).getD []
  ⟨fs, FileCacheMemo.contents fs (fun f => (v.fileLines f).map (·.map (·.2)))⟩

theorem cache_eq {m : Memo} (h : Sound m) (v : FView) : cache m v = fileCache v := by
  rw [← FileCacheMemo.cache_eq]
  unfold cache FileCacheMemo.cache
  have he : (Thunk.mk fun _ => ((data m v false).live).getD []) =
      (Thunk.mk fun _ => let tops := (v.get treePath).treeOps.toList
        match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t) := by
    rw [live_eq h]
    congr 1
    funext u
    unfold viewLive
    cases ht : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ <;> simp [ht]
  rw [he]
  rfl

def fieldStatus (m : Memo) (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  let bv := match on with | some n => st.changeView n | none => st.headView
  let hv := st.headView
  let bc := cache m bv
  let hc := cache m hv
  -- the board only when both sides changed it: what could conflict (and it is large)
  let both := fun (p : List String) =>
    let bb := cacheBytes bc p
    (files.lookup p).map ByteArray.toList != bb && cacheBytes hc p != bb
  let ps := (ReadyPrepare.typedPathsC hv files hc).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match cacheFields bc p, cacheFields hc p,
        (match (files.lookup p).map ByteArray.toList with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (cacheBytes bc p)) (txt (cacheBytes hc p)) (txt ((files.lookup p).map ByteArray.toList))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)

theorem fieldStatus_eq {m : Memo} (h : Sound m) (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
    fieldStatus m st on files = fieldStatusB st on files := by
  rw [fieldStatusB_eq_M]
  unfold fieldStatus fieldStatusBM
  simp only [cache_eq h, ReadyPrepare.typedPathsC_eq]
  rfl



def undecided (m : Memo) (st : FState) (on : Option ChangeId) (named : List String) : List (Nat × List String) :=
  match on with
  | none => []
  | some n =>
    let v := st.changeView n
    let d := (data m v true).base.getD ([], [])
    (d.1.filter fun (f, _) => !Presence.file v f && !named.contains s!"F{f}") ++
      (d.2.filter fun (f, _) => !named.contains s!"F{f}")

theorem undecided_eq {m : Memo} (h : Sound m) (st : FState) (on : Option ChangeId) (named : List String) :
    undecided m st on named = Agent.undecided st on named := by
  rw [← BaseScan.undecided_eq]
  unfold undecided BaseScan.undecided
  cases on with
  | none => rfl
  | some n =>
    simp only [data, get_base h, Option.getD_some, baseCompute]
    congr 1
    simp only [List.filter_map]
    rfl

def p4 (m : Memo) (st : FState) (W : WorkspaceB) (on : Option ChangeId) : WorkspaceB × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then
      let bv := st.changeView b
      let rs := W.map (P4Shared.step st on (data m bv false).live (data m st.headView false).live)
      (rs.map (·.1), rs.flatMap (·.2))
    else (W, [])
  | none => (W, [])

theorem p4_eq {m : Memo} (h : Sound m) (st : FState) (W : WorkspaceB) (on : Option ChangeId) :
    p4 m st W on = p4OnB st W on := by
  rw [← P4Shared.run_eq]
  unfold p4 P4Shared.run P4Shared.rebase P4Shared.baseView
  cases on <;> simp only [live_eq h]


def readers (m : Memo) : ReplanPrepared.Readers := ⟨fieldStatus m, undecided m, p4 m⟩

theorem readers_good {m : Memo} (h : Sound m) : ReplanPrepared.Good (readers m) :=
  ⟨fieldStatus_eq h, undecided_eq h, p4_eq h⟩

abbrev Pair := Tree.Inode × List String
def pairCodec : Codec Pair := Codec.prod Codec.nat (Codec.list Codec.string)
def dataCodec : Codec Data :=
  Codec.iso (Codec.prod (Codec.option (Codec.list pairCodec))
    (Codec.option (Codec.prod (Codec.list pairCodec) (Codec.list pairCodec))))
    (fun (a, b) => ⟨a, b⟩) (fun d => (d.live, d.base)) (fun _ => rfl)

/-- Input keys stay in the parent. Only small directory analyses cross the child boundary. -/
def answers (m : Memo) (ctx : List (Array Tree.Op)) : List (Option Data) :=
  ctx.map fun a => (m.find? fun e => TreeGuardMemo.same e.ops a).map (·.data)

def restore : List (Array Tree.Op) → List (Option Data) → Memo
  | a :: as, d :: ds => match d with
    | some d => ⟨a, d⟩ :: restore as ds
    | none => restore as ds
  | _, _ => []

theorem restore_answers_sound {m : Memo} (h : Sound m) (ctx : List (Array Tree.Op)) :
    Sound (restore ctx (answers m ctx)) := by
  induction ctx with
  | nil => exact empty_sound
  | cons a as ih =>
    unfold answers
    simp only [List.map_cons]
    cases hf : m.find? (fun e => TreeGuardMemo.same e.ops a) with
    | none => exact ih
    | some e =>
      have he : e.ops = a := TreeGuardMemo.same_eq (List.find?_some (p := fun q : Entry => TreeGuardMemo.same q.ops a) hf)
      have hd : Valid a e.data := by rw [← he]; exact h e (List.mem_of_find?_eq_some hf)
      intro q hq
      simp only [Option.map_some, restore, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hd
      · exact ih q hq

theorem take_sound {m : Memo} (h : Sound m) (n : Nat) : Sound (m.take n) :=
  fun e he => h e (List.mem_of_mem_take he)

#print axioms readers_good
#print axioms restore_answers_sound
end Mochi.Remote.TreeScene
