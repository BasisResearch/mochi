import Mochi.Foot.Iface

/-! Functional workspace reads for C27-S4-P4: the existing placement,
flattening and byte-array rendering, with op/text/snapshot functions. -/

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Serial placement with individual op reads instead of a loaded Env. -/
def ordStepR (op : Nat → Option COp) (st : FL.OrdSt) (i : Nat) : Option FL.OrdSt :=
  match op i with
  | none => none
  | some o =>
    match o.raw with
    | .ins u v =>
      if st.present.contains o.id then none else
      if !(FL.okUp st.present u && FL.okDown st.present v) then none else
      let n := st.next.getD (aKey u) (aKey .stop)
      some ⟨(st.next.insert (aKey u) (o.id + 2)).insert (o.id + 2) n, st.present.insert o.id, st.size + 1⟩
    | .del x => if st.present.contains x then some st else none

theorem ordStepR_eq (E : Env) (s : FL.OrdSt) (i : Nat) :
    ordStepR (fun x => E.ops[x]?) s i = FL.ordStep E s i := rfl

def orderR (op : Nat → Option COp) (s : FL) : Option (Array Nat) :=
  match s.ops.foldlM (ordStepR op) {} with
  | none => none
  | some st => some (FL.walk st.next (st.size + 1) (st.next.getD (aKey .start) (aKey .stop)) #[])

theorem orderR_eq (E : Env) (s : FL) :
    orderR (fun x => E.ops[x]?) s = FL.order E s := rfl

def flattenR (op : Nat → Option COp) (s : FL) : Option Mochi.Lines.Doc :=
  if FL.zombie s then none else
  match orderR op s with
  | none => none
  | some ord =>
    let rank := FL.rankList ord.toList 1 {}
    let live := FL.liveOf s ord
    if FL.rankedOK s rank ord.size && (s.verts.toList.all fun x => rank.contains x) && FL.chainF s ord live
    then some (live.map (·.1)).toList else none

theorem flattenR_eq (E : Env) (s : FL) :
    flattenR (fun x => E.ops[x]?) s = FL.flatten E s := rfl

def fileLinesR (op : Nat → Option COp) (text : Nat → Option ByteArray)
    (get : Path → FRC) (f : Tree.Inode) : Option (List (Nat × ByteArray)) := do
  let d ← flattenR op (get (fileKey f)).asLines
  d.mapM fun x => (text x).map fun b => (x, b)

theorem fileLinesR_eq (v : FView) (f : Tree.Inode) :
    fileLinesR (fun x => v.env.ops[x]?) (fun x => v.texts[x]?) v.get f = v.fileLinesA f := rfl

/-- Render a workspace through individual snapshot, op and text reads. -/
def viewFilesR (op : Nat → Option COp) (text : Nat → Option ByteArray)
    (get : Path → FRC) : Option WorkspaceB :=
  let tops := (get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Tree.Inode × List String) =>
      (fileLinesR op text get x.1).map fun (ls : List (Nat × ByteArray)) => (x.2, joinBA (ls.map (·.2)))).map
        mkWorkspaceB

theorem viewFilesR_eq (v : FView) :
    viewFilesR (fun x => v.env.ops[x]?) (fun x => v.texts[x]?) v.get = viewFilesB v := by
  change viewFilesBA v = viewFilesB v
  exact viewFilesBA_eq v

theorem Rd.viewFiles_head_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    viewFilesR R.op R.text R.head = viewFilesB st.headView := by
  have ho : R.op = fun x => st.env.ops[x]? := funext hR.op
  have ht : R.text = fun x => st.texts[x]? := funext hR.text
  have hg : R.head = st.head.get := funext hR.head
  rw [ho, ht, hg]
  exact viewFilesR_eq st.headView

theorem Rd.viewFiles_snap_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    {i : ChangeId} (hi : i ∈ st.main.toList) :
    viewFilesR R.op R.text (R.snap i) = viewFilesB (st.changeView i) := by
  have ho : R.op = fun x => st.env.ops[x]? := funext hR.op
  have ht : R.text = fun x => st.texts[x]? := funext hR.text
  have hg : R.snap i = st.snapAt i := funext (hR.snap i hi)
  rw [ho, ht, hg]
  exact viewFilesR_eq (st.changeView i)
end Mochi.Foot
