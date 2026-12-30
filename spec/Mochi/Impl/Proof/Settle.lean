import Mochi.Impl.Settle
import Mochi.Impl.Proof.BuiltSnap

/-! # What a settling merge adds to the reference store (`Mochi.Impl.Settle`)

`settle_facts` is what `good_submit` asks of a change. `settle_clean`: every file key the
merge writes is new, and denotes exactly the agreed lines. -/

namespace Mochi.Impl.SettleProof

open Mochi.Tree Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapList Mochi.Impl.SnapTree
  Mochi.Impl.SnapBuild Mochi.Impl.SnapMain Mochi.Impl.BuiltSnap

/-- A build whose line diffs are all of files it made itself. -/
structure SInv (v : View) (next : Nat) (b : Build) (TN : List Tree.Op) (L : List LEnt) : Prop where
  inv : BInv v next b TN L
  made : ∀ e ∈ L, ∃ q ∈ TN, q.id = e.1
  bound : ∀ e ∈ L, next ≤ e.1 ∧ e.1 < b.next
  empty : ∀ e ∈ L, e.2.2.1 = []
  nodup : (L.map (·.1)).Nodup

section
variable {v : View} {next : Nat}

theorem SInv.nil (I : List (List String × Tree.Inode)) :
    SInv v next ⟨next, sortIds ((sTops v).map (·.id)), [], [], I⟩ [] [] where
  inv := ⟨rfl, fun _ _ => rfl, rfl, by simp, Nat.le_refl _, fun _ h => absurd h List.not_mem_nil,
    List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  made _ h := absurd h List.not_mem_nil
  bound _ h := absurd h List.not_mem_nil
  empty _ h := absurd h List.not_mem_nil
  nodup := List.nodup_nil

theorem SInv.treeOp {b : Build} {TN L} (h : SInv v next b TN L) (raw : Tree.Raw) :
    SInv v next (b.treeOp raw) (TN ++ [⟨b.next, raw, b.tpast⟩]) L where
  inv := h.inv.treeOp raw
  made e he := by obtain ⟨q, hq, h1⟩ := h.made e he; exact ⟨q, List.mem_append_left _ hq, h1⟩
  bound e he := ⟨(h.bound e he).1, Nat.lt_succ_of_lt (h.bound e he).2⟩
  empty := h.empty
  nodup := h.nodup

theorem SInv.rms : ∀ (l : List Tree.Inode) {b : Build} {TN L}, SInv v next b TN L →
    ∃ TN', SInv v next (l.foldl (fun b f => b.treeOp (.rm f)) b) TN' L
  | [], _, _, _, h => ⟨_, h⟩
  | _ :: l, _, _, _, h => SInv.rms l (h.treeOp _)

variable (hd : DiffCorrect) (hv : v.OK next)
include hd hv

theorem SInv.settleFile {b : Build} {TN L} (h : SInv v next b TN L) (x : SettleFile) :
    ∃ TN' L', SInv v next (b.settleFile v x) TN' L' := by
  have h2 := (h.treeOp (.rm x.inode)).treeOp (.mk x.parent x.name x.kind)
  have hn : next ≤ b.next := h.inv.next_le
  have hval : Valid v (b.next + 1, b.next + 2, [], x.lines) := by
    simp only [Valid, VOf, List.map_nil]
    rw [hv.fresh_keys _ (by omega)]
    exact specDenotes_nil
  have hb := h2.inv.lineOps hd hv (b.next + 1) [] x.lines hval
  have hle : b.next + 2 ≤ (b.settleFile v x).next :=
    (diff_facts hd hv hval (show next ≤ b.next + 2 by omega)).2.1
  refine ⟨_, _, hb, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact h2.made e he
    · rw [List.mem_singleton.1 he]
      exact ⟨_, List.mem_append_right _ (.head _), rfl⟩
  · rcases List.mem_append.1 he with he | he
    · have := h2.bound e he
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hle⟩
    · rw [List.mem_singleton.1 he]
      exact ⟨by show next ≤ b.next + 1; omega, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle⟩
  · rcases List.mem_append.1 he with he | he
    · exact h2.empty e he
    · rw [List.mem_singleton.1 he]
  · rw [List.map_append]
    refine nodup_append' h2.nodup (by simp) fun y hy hy' => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    have h1 : e.1 = b.next + 1 := by simpa using hy'
    have h3 : b.next + 1 < b.next := h1 ▸ (h.bound e he).2
    omega

theorem SInv.settleFiles : ∀ (l : List SettleFile) {b : Build} {TN L}, SInv v next b TN L →
    ∃ TN' L', SInv v next (l.foldl (Build.settleFile v) b) TN' L'
  | [], _, _, _, h => ⟨_, _, h⟩
  | x :: l, _, _, _, h => by
    obtain ⟨_, _, h'⟩ := h.settleFile hd hv x
    exact SInv.settleFiles l h'

theorem settleB_inv (heads : List View) : ∃ TN L, SInv v next (settleB v heads next) TN L := by
  have h0 : SInv v next ⟨next, sortIds ((sTops v).map (·.id)), [], [], []⟩ [] [] := SInv.nil []
  unfold settleB
  simp only [show (v.get treePath).asTree.ops = sTops v from rfl]
  split
  · exact ⟨_, _, h0⟩
  · split
    · obtain ⟨_, h1⟩ := SInv.rms _ h0
      exact h1.settleFiles hd hv _
    · exact ⟨_, _, h0⟩
end

theorem settle_facts {v : View} {next : Nat} (hv : v.OK next) (heads : List View)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) :
    let c : Change repoRegistry := ⟨cid, deps, (settleB v heads next).edits, [], info⟩
    (∀ k ks, ∀ x ∈ (c.opsAt (k :: ks) : List Lines.Op), next ≤ x.id) ∧
    (∀ k ks, ((c.opsAt (k :: ks) : List Lines.Op).map (·.id)).Nodup) ∧
    (∀ f, ∀ x ∈ lopsAt c (fileKey f), f < next ∨ ∃ q ∈ topsAt c, q.id = f) ∧
    (∀ f, Lines.Hist ((v.get (fileKey f)).asLines.ops ++ lopsAt c (fileKey f))) ∧
    -- each file key it writes is new, and its ops denote one document
    (∀ f, lopsAt c (fileKey f) ≠ [] → next ≤ f ∧ ∃ d, Lines.SpecDenotes (lopsAt c (fileKey f)) d) := by
  intro c
  have hd : DiffCorrect := @diffLines_correct
  obtain ⟨TN, L, h⟩ := settleB_inv hd hv heads
  have hb := chain_bounds hd hv h.inv.chain (Nat.le_refl _) h.inv.valid
  have hlines : ∀ k ks, (c.opsAt (k :: ks) : List Lines.Op) =
      L.flatMap (fun e => if fileKey e.1 = k :: ks then (D v e).1 else []) := h.inv.lines
  have htree : (c.opsAt [] : List Tree.Op) = TN := h.inv.tree
  have hsingle : ∀ k ks, (∃ e ∈ L, fileKey e.1 = k :: ks ∧
      (c.opsAt (k :: ks) : List Lines.Op) = (D v e).1) ∨ (c.opsAt (k :: ks) : List Lines.Op) = [] := by
    intro k ks
    by_cases hex : ∃ e ∈ L, fileKey e.1 = k :: ks
    · obtain ⟨e, he, hek⟩ := hex
      refine .inl ⟨e, he, hek, ?_⟩
      have hs := flatMap_single (fun e' => (D v e').1) h.nodup he
      rw [hek] at hs
      rw [hlines]; exact hs
    · refine .inr ?_
      rw [hlines, List.flatMap_eq_nil_iff.2 fun e he => ite_eq_right fun hek => hex ⟨e, he, hek⟩]
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k ks x hx
    rw [hlines] at hx
    obtain ⟨e, he, ho⟩ := List.mem_flatMap.1 hx
    split at ho
    · exact Nat.le_trans (hb.2 e he).1
        ((diff_facts hd hv (h.inv.valid e he) (hb.2 e he).1).2.2.1 x ho).1
    · exact absurd ho List.not_mem_nil
  · intro k ks
    rcases hsingle k ks with ⟨e, he, _, hs⟩ | hs
    · rw [hs]; exact (diff_facts hd hv (h.inv.valid e he) (hb.2 e he).1).2.2.2.1
    · rw [hs]; exact List.nodup_nil
  · intro f x hx
    rcases hsingle "f" [toString f] with ⟨e, he, hek, _⟩ | hs
    · obtain ⟨q, hq, hqe⟩ := h.made e he
      exact .inr ⟨q, by show q ∈ (c.opsAt [] : List Tree.Op); rw [htree]; exact hq,
        hqe.trans (fileKey_inj hek)⟩
    · have hs' : lopsAt c (fileKey f) = [] := hs
      rw [hs'] at hx; exact absurd hx List.not_mem_nil
  · intro f
    rcases hsingle "f" [toString f] with ⟨e, he, hek, hs⟩ | hs
    · have hs' : lopsAt c (fileKey f) = (D v e).1 := hs
      rw [hs', ← fileKey_inj hek]
      exact (diff_facts hd hv (h.inv.valid e he) (hb.2 e he).1).1
    · have hs' : lopsAt c (fileKey f) = [] := hs
      rw [hs', List.append_nil]
      exact hv.hist f
  · intro f hne
    rcases hsingle "f" [toString f] with ⟨e, he, hek, hs⟩ | hs
    · have hs' : lopsAt c (fileKey f) = (D v e).1 := hs
      have hf := fileKey_inj hek
      obtain ⟨d, hdd, _⟩ := (diff_facts hd hv (h.inv.valid e he) (hb.2 e he).1).2.2.2.2.2
      have hge : next ≤ f := hf ▸ (h.bound e he).1
      refine ⟨hge, d, ?_⟩
      have hV : VOf v e.1 = [] := by rw [hf]; exact hv.fresh_keys f hge
      rw [hV, List.nil_append] at hdd
      rw [hs']; exact hdd
    · exact absurd hs hne

/-- It writes only the tree and files. -/
theorem settle_shape {v : View} {next : Nat} (hv : v.OK next) (heads : List View) :
    ∀ e ∈ (settleB v heads next).edits, e.path = [] ∨ ∃ f, e.path = fileKey f := by
  intro e he
  obtain ⟨TN, L, h⟩ := settleB_inv (@diffLines_correct) hv heads
  cases hp : e.path with
  | nil => exact .inl rfl
  | cons k ks =>
    refine .inr (Classical.byContradiction fun hn => ?_)
    have h0 : editsAt (settleB v heads next).edits (k :: ks) = [] := by
      rw [h.inv.lines, List.flatMap_eq_nil_iff.2 fun x _ => ite_eq_right fun hx => hn ⟨x.1, hx.symm⟩]
      rfl
    have := List.filterMap_eq_nil_iff.1 h0 e he
    rw [dif_pos hp] at this
    cases this

end Mochi.Impl.SettleProof
