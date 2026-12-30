import Mochi.Impl.Fast.Settle
import Mochi.Impl.Fast.Proof.CliSnapSim

/-! # The fast merge object expands to the reference one (`Mochi.Impl.Settle`) -/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapBuild Mochi.Impl.SnapMain Mochi.Impl.Cli

theorem treeOpsC_eq : ∀ (pre : List Nat) (es : List CEdit), treeOpsC pre es = treeExp pre (atKey es [])
  | _, [] => rfl
  | pre, .tree i r :: es => by
    rw [atKey_cons_eq (p := []) rfl]
    simp only [treeOpsC, treeExp]
    rw [treeOpsC_eq]; rfl
  | pre, .line k ks i r :: es => by
    rw [atKey_cons_ne (p := []) (by simp)]
    simp only [treeOpsC]
    exact treeOpsC_eq pre es

section
variable {o : CObj} {E : Path → List Nat}

theorem BRel.treeOps {bf : BuildF} {b : Build} (h : BRel o E bf b) :
    treeOpsC (E []) bf.edits.toList = treeOpsOf b.edits := by
  rw [treeOpsC_eq]
  show _ = (editsAt b.edits [] : List Tree.Op)
  rw [h.edits, editsAt_expand_tree]
  rfl

/-- One settled file keeps the builds related. -/
theorem BRel.settleFile {bf : BuildF} {b : Build} (h : BRel o E bf b) (cv : View) (x : SettleFile)
    (n0 : Nat) (hK : LKeys bf fun g => n0 ≤ g ∧ g < bf.next) (hn : n0 ≤ bf.next)
    (hcov : ∀ g, E (fileKey g) = baseOf cv g) :
    BRel o E (bf.settleFile x) (b.settleFile cv x) ∧
      LKeys (bf.settleFile x) (fun g => n0 ≤ g ∧ g < (bf.settleFile x).next) ∧
      n0 ≤ (bf.settleFile x).next := by
  have h1 := (h.treeOp (.rm x.inode)).treeOp (.mk x.parent x.name x.kind)
  have k1 : LKeys ((bf.treeOp (.rm x.inode)).treeOp (.mk x.parent x.name x.kind))
      (fun g => n0 ≤ g ∧ g < bf.next) := (hK.treeOp _).treeOp _
  let w : FView := ⟨{}, FRC.empty, {}⟩
  have hl := h1.lineOps w cv (bf.next + 1) [] x.lines
    (k1.atKey_nil (fun hf => by have := hf.2; omega)) (hcov _)
  have hnx := lineOps_next ((bf.treeOp (.rm x.inode)).treeOp (.mk x.parent x.name x.kind)) w (bf.next + 1) [] x.lines
  have hs : bf.settleFile x = ((bf.treeOp (.rm x.inode)).treeOp (.mk x.parent x.name x.kind)).lineOps w
      (bf.next + 1) [] x.lines := rfl
  have hs' : b.settleFile cv x = ((b.treeOp (.rm x.inode)).treeOp (.mk x.parent x.name x.kind)).lineOps cv
      (bf.next + 1) [] x.lines := by rw [h.next]; rfl
  have hnx' : bf.next + 2 ≤ (bf.settleFile x).next := by rw [hs]; exact hnx
  rw [hs']
  refine ⟨hl, ?_, by omega⟩
  rw [hs] at hnx' ⊢
  exact (k1.mono fun g hg => ⟨hg.1, by omega⟩).lineOps w _ _ _ ⟨by omega, by omega⟩

theorem settleFiles_rel (cv : View) (n0 : Nat) (hcov : ∀ g, E (fileKey g) = baseOf cv g) :
    ∀ (l : List SettleFile) (bf : BuildF) (b : Build), BRel o E bf b →
      LKeys bf (fun g => n0 ≤ g ∧ g < bf.next) → n0 ≤ bf.next →
      BRel o E (l.foldl BuildF.settleFile bf) (l.foldl (Build.settleFile cv) b)
  | [], _, _, h, _, _ => h
  | x :: l, _, _, h, hK, hn => by
    obtain ⟨h1, k1, n1⟩ := h.settleFile cv x n0 hK hn hcov
    exact settleFiles_rel cv n0 hcov l _ _ h1 k1 n1

theorem settle_rel (cv : View) (heads : List View) (next : Nat)
    (hcov : ∀ g, E (fileKey g) = baseOf cv g) (hcov0 : E [] = sortIds ((sTops cv).map (·.id))) :
    BRel o E (settleBF (sTops cv) next cv.shown (heads.map View.shown)) (settleB cv heads next) := by
  have h0 : BRel o E ⟨next, #[], #[], []⟩ ⟨next, sortIds ((sTops cv).map (·.id)), [], [], []⟩ :=
    ⟨rfl, rfl, rfl, rfl, by simp [hcov0, atKey_nil]⟩
  have k0 : LKeys ⟨next, #[], #[], []⟩ (fun _ => False) := fun e he => by simp at he
  unfold settleBF settleB
  simp only [show (cv.get treePath).asTree.ops = sTops cv from rfl]
  generalize settlePlan (sTops cv) next cv.shown (heads.map View.shown) = p
  obtain ⟨h1, k1, n1⟩ := phase1F p.same _ _ (fun _ => False) h0 k0
  have h2 := settleFiles_rel cv next hcov p.files _ _ h1 (k1.mono fun g hg => hg.elim) n1
  have ht := h2.treeOps
  rw [hcov0] at ht
  split
  · exact h0
  · rw [ht]
    split
    · exact h2
    · exact h0
end

theorem settleBF_ids (tops : List Tree.Op) (next : Nat) (main : Shown) (heads : List Shown)
    {skip : Tree.Inode → Bool} :
    IdsRange next (settleBF tops next main heads skip) := by
  have h0 : IdsRange next ⟨next, #[], #[], []⟩ := ⟨by simp, Nat.le_refl _⟩
  unfold settleBF
  simp only
  split
  · exact h0
  · split
    · exact idsRange_fold _ (fun b x h => ((h.treeOp _).treeOp _).lineOps ⟨{}, FRC.empty, {}⟩ _ _ _) _ _
        (idsRange_fold _ (fun b _ h => h.treeOp _) _ _ h0)
    · exact h0

/-- A merge's op ids are fresh and distinct. -/
theorem mergeOf_ids (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat)
    (tops : List Tree.Op) (main : Shown) (heads : List Shown)
    {skip : Tree.Inode → Bool} :
    (∀ e ∈ (mergeOf cid deps info next tops main heads skip).edits, next ≤ e.id) ∧
      ((mergeOf cid deps info next tops main heads skip).edits.map CEdit.id).Nodup := by
  have h := (settleBF_ids tops next main heads (skip := skip)).1
  refine ⟨fun e he => ?_, ?_⟩
  · have hm : e.id ∈ (settleBF tops next main heads skip).edits.toList.map (·.id) := List.mem_map_of_mem he
    rw [h, List.mem_range'_1] at hm
    exact hm.1
  · show ((settleBF tops next main heads skip).edits.toList.map (·.id)).Nodup
    rw [h]; exact List.nodup_range'

theorem mergeOf_expand (cv : View) (heads : List View) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (E : Path → List Nat)
    (hcov : ∀ g, E (fileKey g) = baseOf cv g) (hcov0 : E [] = sortIds ((sTops cv).map (·.id))) :
    (mergeOf cid deps info next (sTops cv) cv.shown (heads.map View.shown)).expand E =
      ⟨⟨cid, deps, (settleB cv heads next).edits, [], info⟩, (settleB cv heads next).texts⟩ := by
  generalize ho : mergeOf cid deps info next (sTops cv) cv.shown (heads.map View.shown) = o
  have h := settle_rel (o := o) cv heads next hcov hcov0
  subst ho
  show (⟨⟨cid, deps, CObj.expandEdits _ E [] _, [], info⟩, (_ : List _).map BA.entL⟩ : ChangeObj) = _
  rw [h.edits, ← h.texts]
  simp only [mergeOf]
  rw [BA.map_entL_entA]

/-! ## The merge of the frontier -/

open FState in
/-- A view's twin shows the same. -/
theorem shown_twin {st : FState} {s : EStore} (I : st.Inv) (hr : st.SRel s) {cs : Cli.State}
    (hcs : cs.store = s) (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList)) (v : FView) (cv : View)
    (hv : (v = st.headView ∧ cv = cs.headView) ∨
      (∃ i ∈ st.main.toList, v = st.changeView i ∧ cv = cs.changeView i)) :
    (v.get treePath).treeOps.toList = sTops cv ∧ v.shown = cv.shown ∧
      ∀ g, sortIds (v.get (fileKey g)).asLines.ops = baseOf cv g := by
  obtain ⟨hget, hvenv, hvtx, hcvtx, hfok⟩ :
      (∀ p, cv.get p = st.absRC p (v.get p)) ∧ v.env = st.env ∧ v.texts = st.texts ∧ cv.texts = cs.texts ∧
      (∀ p, st.FOK p (v.get p)) := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact ⟨fun p => by
        show cs.store.head.get p = st.absRC p (st.head.get p)
        rw [hcs]; exact hr.head p, rfl, rfl, rfl, I.head_fok⟩
    · exact ⟨fun p => by
        show cs.store.snapAt i p = st.absRC p (st.snapAt i p)
        rw [hcs]; exact hr.snap i p, rfl, rfl, rfl, fun p => I.snap_fok i p⟩
  have hids : ∀ g, (v.get (fileKey g)).asLines.ops = (cv.get (fileKey g)).asLines.ops.map (·.id) := by
    intro g
    rw [hget]
    exact (I.absLines_ids (k := "f") (ks := [toString g]) (hfok _)).symm
  have hF : ∀ f, v.fileLines f = fileLines cv f := by
    intro f
    rw [I.fileLines_eq hvenv f (hfok _)]
    unfold fileLines
    rw [hget]
    simp only [absView, toList_lookupL, hcvtx, htexts, hvtx]
  refine ⟨by unfold sTops; rw [hget]; rfl, ?_, fun g => by rw [hids]; rfl⟩
  unfold FView.shown shownOf View.shown
  simp only [hids, hF]

open FState in
/-- The ops a merge of the frontier has seen at a key are the head's. -/
theorem base_head_perm {st st' : FState} {o : CObj} (I : st.Inv) (hodeps : o.deps = st.frontier)
    (hsub : st.submit o = some st') (p : Path) :
    (frcIds p (st.head.get p)).Perm ((st'.env.anc.getD o.id {}).toList.flatMap (st.idsAt · p)) := by
  have F := submit_facts hsub
  have hdeps : ∀ d ∈ o.deps, st.changes.contains d = true := by
    rw [hodeps]; intro d hd; exact I.mainReg d ((mem_frontier st d).1 hd).1
  have hanc : ∀ a, a ∈ st'.env.anc.getD o.id {} ↔ ∃ d ∈ o.deps, a = d ∨ a ∈ st.env.anc.getD d {} :=
    fun a => F.mem_anc_new a
  have hreg : ∀ a ∈ (st'.env.anc.getD o.id {}).toList, st.changes.contains a = true :=
    fun a ha => F.anc_new_reg I hdeps (Std.TreeSet.mem_toList.1 ha)
  have hmem : ∀ x, x ∈ frcIds p (st.head.get p) ↔
      ∃ a, a ∈ st'.env.anc.getD o.id {} ∧ x ∈ st.idsAt a p := by
    intro x
    rw [I.headIds p x]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨f, hf, hcf⟩ := I.cover c hc
      exact ⟨c, (hanc c).2 ⟨f, by rw [hodeps]; exact hf, hcf⟩, hx⟩
    · rintro ⟨a, ha, hx⟩
      obtain ⟨d, hd, had⟩ := (hanc a).1 ha
      rw [hodeps] at hd
      have hdm := ((mem_frontier st d).1 hd).1
      rcases had with rfl | had
      · exact ⟨a, hdm, hx⟩
      · exact ⟨a, I.mainAnc d hdm a had, hx⟩
  refine (List.perm_ext_iff_of_nodup ?_ (I.idsAt_flat_nodup _ (treeSet_nodup _) hreg p)).2 fun x => ?_
  · cases p with
    | nil => exact (I.head_fok []).1.2
    | cons k ks => exact (I.head_fok (k :: ks)).1.2
  · rw [hmem, List.mem_flatMap]
    simp only [Std.TreeSet.mem_toList]

end Mochi.Impl.Fast
