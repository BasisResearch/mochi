import Mochi.Foot.LandRead
import Mochi.Hot.TabI
import Mochi.Foot.Reads

/-!
# The status basis from mapped reads

The compact status route answers a workspace status by diffing the client's
files against the base change's files — the *basis* — instead of replanning
over the whole workspace. In loaded mode the shell takes that basis from the
pinned state (`viewFilesBA (st.changeView n)`); mapped mode had no source for
it, so the route refused and every mapped status fell back to the full
planner. These read the same basis from an `Rd`, so one plan
(`StatusBasis.plan`) serves both modes.
-/

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- The base change's files, read from the mapped tables. -/
def basisRd (R : Rd) (n : ChangeId) : Option WorkspaceB :=
  viewFilesRd R (readSnap R n)

/-- Exactly the basis the loaded route uses, with no premise beyond the
reader's agreement and the store invariant. -/
theorem basisRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (n : ChangeId) :
    basisRd R n = viewFilesBA (st.changeView n) := by
  have hs : readSnap R n = st.snapAt n := funext (readSnap_eq hR I n)
  rw [basisRd, hs, viewFilesBA_eq]
  exact viewFilesRd_eq hR (st.changeView n) rfl rfl

/-- The same basis, read through the head reader when the change asked for is
the current head. The store invariant says the head view *is* that change's
snapshot (`FState.Inv.headIs`) and `Rd.Agrees.head` carries the head reader,
so this is the same workspace by a cheaper route: a change that has just
landed has no snapshot column yet, and reading it key by key costs a full
pass over the store, while the head reader answers it directly. -/
def basisAt (R : Rd) (n : ChangeId) : Option WorkspaceB :=
  if R.headIs == some n then viewFilesRd R R.head else basisRd R n

theorem basisAt_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (n : ChangeId) :
    basisAt R n = viewFilesBA (st.changeView n) := by
  unfold basisAt
  by_cases h : (R.headIs == some n) = true
  · simp only [h, ↓reduceIte]
    have hn : st.headIs = some n := by rw [← hR.headIs]; exact beq_iff_eq.1 h
    have hhead : R.head = readSnap R n := by
      funext p
      rw [hR.head p, (I.headIs n hn).2 p, readSnap_eq hR I n p]
    rw [hhead]
    exact basisRd_eq hR I n
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact basisRd_eq hR I n


/-- The tail of `fileLinesARd` once the line ids are known. -/
def linesFromIds (R : Rd) (ids : List Nat) : Option (List (Nat × ByteArray)) :=
  ids.mapM fun x => (R.text x).map fun b => (x, b)

/-- With the ids in hand, a file's lines need no per-file flattening. -/
theorem linesFromIds_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    {n : ChangeId} {f : Nat} {ids : List Nat} (hf : flatOf st n f = some ids) :
    linesFromIds R ids = fileLinesARd R (readSnap R n (fileKey f)) := by
  have hs : readSnap R n (fileKey f) = st.snapAt n (fileKey f) := readSnap_eq hR I n _
  have he : FL.flatten ({ ops := KeyEnv.buildMap R.op (st.snapAt n (fileKey f)).asLines.ops } : Env)
      (st.snapAt n (fileKey f)).asLines = FL.flatten st.env (st.snapAt n (fileKey f)).asLines := by
    apply flatten_ops_eq
    intro i hi
    exact (KeyEnv.buildMap_mem R.op hi).trans (hR.op i)
  rw [hs, fileLinesARd]
  simp only [he]
  rw [show FL.flatten st.env (st.snapAt n (fileKey f)).asLines = some ids from hf]
  rfl

/-- The basis read through the flat prefix table the runtime already holds.
The table stores each file's flattened line ids for one change, so a basis at
that change skips the per-file flattening entirely; a file the table does not
name falls back to the original read. -/
def basisTab (tab : Option TabI) (R : Rd) (n : ChangeId) : Option WorkspaceB :=
  match tab with
  | some t =>
    if t.c == n then
      let get := if R.headIs == some n then R.head else readSnap R n
      let tops := (get treePath).treeOps.toList
      match TreeK.flatten ⟨tops⟩ with
      | none => none
      | some tr =>
        let fs := (liveFiles tops tr).filter fun (_, p) => !p.contains ".mochi"
        (fs.mapM fun (x : Tree.Inode × List String) =>
          (match t.m[x.1]? with
           | some ids => linesFromIds R ids
           | none => fileLinesARd R (get (fileKey x.1))).map fun (ls : List (Nat × ByteArray)) =>
             (x.2, joinBA (ls.map Prod.snd))).map mkWorkspaceB
    else basisAt R n
  | none => basisAt R n

theorem basisTab_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    {tab : Option TabI} (ht : TabIFor st tab) (n : ChangeId) :
    basisTab tab R n = viewFilesBA (st.changeView n) := by
  unfold basisTab
  cases htab : tab with
  | none => exact basisAt_eq hR I n
  | some t =>
    by_cases hc : (t.c == n) = true
    · have hcn : t.c = n := beq_iff_eq.1 hc
      have hok : t.OK st := ht t htab
      have hget : (if R.headIs == some n then R.head else readSnap R n) = readSnap R n := by
        by_cases hh : (R.headIs == some n) = true
        · simp only [hh, ↓reduceIte]
          funext p
          have hn : st.headIs = some n := by rw [← hR.headIs]; exact beq_iff_eq.1 hh
          rw [hR.head p, (I.headIs n hn).2 p, readSnap_eq hR I n p]
        · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      have hfile : ∀ x : Nat × List String,
          (match t.m[x.1]? with
           | some ids => linesFromIds R ids
           | none => fileLinesARd R (readSnap R n (fileKey x.1)))
            = fileLinesARd R (readSnap R n (fileKey x.1)) := by
        intro x
        cases hm : t.m[x.1]? with
        | none => simp only [hm]
        | some ids =>
          simp only [hm]
          exact linesFromIds_eq hR I (hcn ▸ hok x.1 ids hm)
      simp only [hc, ↓reduceIte, hget, hfile]
      exact basisRd_eq hR I n
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact basisAt_eq hR I n

end Mochi.Foot

#print axioms Mochi.Foot.basisRd_eq
#print axioms Mochi.Foot.basisAt_eq
#print axioms Mochi.Foot.linesFromIds_eq
#print axioms Mochi.Foot.basisTab_eq
