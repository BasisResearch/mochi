import Mochi.Foot.ReplyRead
import Mochi.Impl.Fast.Proof.Settle

/-! # The merge of `deps`, from mapped reads

The same object `FState.mergeObj` lands (`mergeOn_eq`), so a planner that never loads the
store settles the same files. -/

namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def shown (R : Rd) (base : Option ChangeId) : Shown :=
  shownOf (match base with | none => R.head | some i => snap R i) (view R base).lines

theorem shown_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (base : Option ChangeId) :
    shown R base = (match base with | none => st.headView | some i => st.changeView i).shown := by
  unfold shown
  rw [view_eq h I]
  cases base with
  | none => simp only [ofView, FView.shown, FState.headView, show R.head = st.head.get from funext h.head]
  | some i => simp only [ofView, FView.shown, FState.changeView, show snap R i = st.snapAt i from funext (snap_eq h I i)]

/-- Some head of `deps`, given with its ancestors, is or follows every writer of `f`. Read off
the writers index, so a file only one line of work touched is never opened. -/
def oneHead (R : Rd) (deps : List (ChangeId × NSet)) (f : Tree.Inode) : Bool :=
  let ws := R.writers (fileKey f)
  deps.any fun (i, as) => ws.all fun w => w == i || as.contains w

theorem writes_of_ids {st : FState} (I : st.Inv) {c : ChangeId} (hc : st.changes.contains c = true)
    {k : String} {ks : List String} {x : Nat} (hx : x ∈ st.idsAt c (k :: ks)) :
    c ∈ (writersIx st).getD (k :: ks) [] := by
  obtain ⟨o, ho⟩ : ∃ o, st.changes[c]? = some o := by
    rw [Std.HashMap.contains_eq_isSome_getElem?] at hc
    exact Option.isSome_iff_exists.1 hc
  refine (writersIx_iff I).2 ⟨Mochi.Forge.Thin.expandT o, ?_, I.chgId c o ho, ?_⟩
  · exact List.mem_filterMap.2 ⟨c, (I.ordMem c).2 hc, by simp [ho]⟩
  · have hx' : x ∈ st.lineIds c (k :: ks) := hx
    rw [I.lineIds c o ho] at hx'
    obtain ⟨e, he, -⟩ := List.mem_map.1 hx'
    obtain ⟨hm, hk⟩ := atKey_sub he
    simp only [Change.writes, Mochi.Forge.Thin.expandT, List.map_map, List.mem_map]
    refine ⟨e, hm, ?_⟩
    rw [← hk]
    cases e <;> rfl

/-- A head that is or follows every writer of a file shows every op of it that main shows. -/
theorem oneHead_ids {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) {deps : List ChangeId}
    (hd : ∀ i ∈ deps, i ∈ st.main.toList) {f : Tree.Inode}
    (hs : oneHead R (deps.map fun i => (i, (R.anc i).getD {})) f = true) :
    ∃ i ∈ deps, ((st.snapAt i (fileKey f)).asLines.ops).length =
      ((st.head.get (fileKey f)).asLines.ops).length := by
  obtain ⟨p, hp, hw⟩ := List.any_eq_true.1 hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have him := hd i hi
  refine ⟨i, hi, List.Perm.length_eq ((List.perm_ext_iff_of_nodup
    (I.snap_fok i (fileKey f)).1.2 (I.head_fok (fileKey f)).1.2).2 fun x => ?_)⟩
  refine (I.snapIds i him (fileKey f) x).trans (Iff.trans ?_ (I.headIds (fileKey f) x).symm)
  constructor
  · rintro ⟨c, hc, hx⟩
    exact ⟨c, hc.elim (fun e => e ▸ him) (I.mainAnc i him c), hx⟩
  · rintro ⟨c, hc, hx⟩
    have hcw : c ∈ R.writers (fileKey f) := by
      rw [h.writers]; exact writes_of_ids I (I.mainReg c hc) hx
    have := List.all_eq_true.1 hw c hcw
    simp only [Bool.or_eq_true, beq_iff_eq, h.anc] at this
    refine ⟨c, this.imp id fun hm => ?_, hx⟩
    rw [Std.HashMap.getD_eq_getD_getElem?]
    exact hm

def mergeOn (R : Rd) (deps : List ChangeId) (info : Meta) : CObj :=
  let hs := deps.map fun i => (i, (R.anc i).getD {})
  mergeOf R.nextChange deps info R.nextId (R.head treePath).treeOps.toList
    (shown R none) (deps.map fun i => shown R (some i)) (oneHead R hs)

theorem mergeOn_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (info : Meta) :
    mergeOn R st.frontier info = st.mergeObj info := by
  unfold mergeOn FState.mergeObj
  simp only [shown_eq h I, h.nextChange, h.nextId, h.head]
  refine mergeOf_skip _ _ _ _ _ _ _ _ fun f hf => ?_
  obtain ⟨i, hi, hl⟩ := oneHead_ids h I (fun i hi => ((FState.mem_frontier st i).1 hi).1) hf
  exact List.any_eq_true.2 ⟨_, List.mem_map_of_mem hi, beq_iff_eq.2 hl⟩

theorem mergeOn_ids (R : Rd) (deps : List ChangeId) (info : Meta) :
    (∀ e ∈ (mergeOn R deps info).edits, R.nextId ≤ e.id) ∧
      ((mergeOn R deps info).edits.map CEdit.id).Nodup := mergeOf_ids _ _ _ _ _ _ _

end Mochi.Foot.ReplyRd
