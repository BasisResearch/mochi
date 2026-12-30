import Mochi.Impl.Fast.Proof.CliView

/-!
# The fast snapshot expands to the reference snapshot

`FView.snapshot` and `snapshot` run the same three folds (removals, makes,
line diffs of kept files) over the same lists, once the fast view's tree
ops and file lines are the reference view's. A `BuildF` and a `Build` stay
related (`BRel`): same next id, inodes and texts, and the reference edits are
the expansion of the compact ones. A line diff expands to the reference diff
because no earlier edit of the change is at its key and the key's base is the
sorted view ids there (coverage).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapBuild Mochi.Impl.SnapMain

/-! ## Expansion algebra -/

theorem expandEdits_append (o : CObj) (base : Path → List Nat) : ∀ (done es es' : List CEdit),
    o.expandEdits base done (es ++ es') = o.expandEdits base done es ++ o.expandEdits base (done ++ es) es'
  | done, [], es' => by simp [CObj.expandEdits]
  | done, e :: es, es' => by
    simp only [List.cons_append, CObj.expandEdits, List.cons_append]
    rw [expandEdits_append o base (done ++ [e]) es es']
    simp [List.append_assoc]

/-- A run of line ops at one key, with the pasts the reference diff gives them. -/
theorem expandEdits_batch (o : CObj) (base : Path → List Nat) (k0 : String) (ks0 : List String) :
    ∀ (L : List Lines.Op) (done : List CEdit) (pre : List Nat),
    (atKey done (k0 :: ks0)).map (·.id) = pre →
    (∀ k (h : k < L.length), L[k].past = base (k0 :: ks0) ++ pre ++ (L.take k).map (·.id)) →
    o.expandEdits base done (L.map fun x => CEdit.line k0 ks0 x.id x.raw) =
      L.map fun x => (⟨k0 :: ks0, x⟩ : Edit repoRegistry)
  | [], _, _, _, _ => rfl
  | x :: L, done, pre, hpre, hp => by
    simp only [List.map_cons, CObj.expandEdits]
    have h0 := hp 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] at h0
    have ih := expandEdits_batch o base k0 ks0 L (done ++ [CEdit.line k0 ks0 x.id x.raw]) (pre ++ [x.id])
      (by rw [atKey_append, atKey_cons_eq (p := k0 :: ks0) rfl, atKey_nil, List.map_append, hpre]; rfl)
      (fun k hk => by
        have := hp (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons] at this
        rw [this]; simp)
    rw [ih]
    congr 2
    obtain ⟨xi, xr, xp⟩ := x
    simp only [CEdit.key_line, CEdit.id_line] at h0 ⊢
    rw [h0, ← hpre]
    rfl

/-! ## The fast snapshot's pieces, named as the reference ones -/

section
variable (v : FView) (cv : View) (W : Workspace) (next : Nat)

def fB0 : BuildF := ⟨next, #[], #[], (sKept cv W).map fun e => (e.2.1, e.1)⟩

def fB1 : BuildF := (sGone cv W).foldl (fun b f => b.treeOp (.rm f)) (fB0 cv W next)

def fB2 : BuildF := (sToMake cv W).foldl (fun b p => b.make v W p) (fB1 cv W next)

def fKeptStep (b : BuildF) (e : LiveE) : BuildF :=
  match e.2.2.2, W.lookup e.2.1 with
  | some old, some bytes => b.lineOps v e.1 old (splitLines bytes)
  | _, _ => b

def fB3 : BuildF := (sKept cv W).foldl (fKeptStep v W) (fB2 v cv W next)

end

theorem fsnapshot_eq (v : FView) (cv : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (hT : (v.get treePath).treeOps.toList = sTops cv)
    (hF : ∀ f, v.fileLines f = fileLines cv f) (rd : List (List String)) :
    v.snapshot W cid deps info next rd =
      ⟨cid, deps, readKeys (sTops cv) rd, info, (fB3 v cv W next).edits.toList, (fB3 v cv W next).texts.toList.map BA.entA⟩ := by
  unfold FView.snapshot
  rw [hT]
  simp only [hF]
  rfl

/-- `fsnapshot_eq` for the folded fast snapshot (C31-R-modes-fold). -/
theorem fsnapshotM_eq (v : FView) (cv : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (hT : (v.get treePath).treeOps.toList = sTops cv)
    (hF : ∀ f, v.fileLines f = fileLines cv f) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    v.snapshotM W cid deps info next rd ms =
      ⟨cid, deps, readKeys (sTops cv) rd, info,
        (ms.foldl BuildF.chmodOp (fB3 v cv W next)).edits.toList,
        (ms.foldl BuildF.chmodOp (fB3 v cv W next)).texts.toList.map BA.entA⟩ := by
  unfold FView.snapshotM
  rw [hT]
  simp only [hF]
  rfl

/-! ## Next ids only grow -/

theorem delOps_next (kept : List Lines.OpId) : ∀ (xs : List Lines.OpId) (past : List Nat) (n : Nat),
    n ≤ (delOps kept xs past n).2.2
  | [], _, _ => Nat.le_refl _
  | x :: xs, past, n => by
    unfold delOps
    split
    · exact delOps_next kept xs past n
    · exact Nat.le_trans (Nat.le_succ n) (delOps_next kept xs (past ++ [n]) (n + 1))

theorem insOps_next (km : List (Option Lines.OpId)) : ∀ (j : Nat) (ys : List Bytes) (doc : List Lines.OpId)
    (past : List Nat) (n : Nat), n ≤ (insOps km j ys doc past n).2.2
  | _, [], _, _, _ => Nat.le_refl _
  | j, y :: ys, doc, past, n => by
    unfold insOps
    split
    · exact insOps_next km (j + 1) ys _ past n
    · exact Nat.le_trans (Nat.le_succ n) (insOps_next km (j + 1) ys _ _ (n + 1))

theorem diffLines_next (base : List Nat) (old : List (Lines.OpId × Bytes)) (new : List Bytes) (next : Nat) :
    next ≤ (diffLines base old new next).2.2 := by
  unfold diffLines
  simp only
  exact Nat.le_trans (delOps_next _ _ _ _) (insOps_next _ _ _ _ _ _)

/-! ## Related builds -/

structure BRel (o : CObj) (E : Path → List Nat) (bf : BuildF) (b : Build) : Prop where
  next : bf.next = b.next
  inodes : bf.inodes = b.inodes
  texts : bf.texts.toList = b.texts
  edits : b.edits = o.expandEdits E [] bf.edits.toList
  tpast : b.tpast = ((atKey bf.edits.toList []).map (·.id)).reverse ++ E []

/-- The line keys of a compact build are files whose inodes satisfy `K`. -/
def LKeys (bf : BuildF) (K : Nat → Prop) : Prop :=
  ∀ e ∈ bf.edits.toList, e.key ≠ [] → ∃ g, e.key = fileKey g ∧ K g

theorem LKeys.mono {bf : BuildF} {K K' : Nat → Prop} (h : LKeys bf K) (hk : ∀ g, K g → K' g) :
    LKeys bf K' := fun e he hk' => by
  obtain ⟨g, h1, h2⟩ := h e he hk'
  exact ⟨g, h1, hk g h2⟩

theorem LKeys.atKey_nil {bf : BuildF} {K : Nat → Prop} (h : LKeys bf K) {f : Nat} (hf : ¬ K f) :
    atKey bf.edits.toList (fileKey f) = [] :=
  atKey_nil_of fun e he hk => by
    obtain ⟨g, h1, h2⟩ := h e he (by rw [hk]; exact List.cons_ne_nil _ _)
    rw [hk] at h1
    rw [fileKey_inj h1] at hf
    exact hf h2

section
variable {o : CObj} {E : Path → List Nat}

theorem BRel.treeOp {bf : BuildF} {b : Build} (h : BRel o E bf b) (raw : Tree.Raw) :
    BRel o E (bf.treeOp raw) (b.treeOp raw) where
  next := by simp [BuildF.treeOp, Build.treeOp, h.next]
  inodes := h.inodes
  texts := h.texts
  edits := by
    simp only [BuildF.treeOp, Build.treeOp, Array.toList_push]
    rw [expandEdits_append, ← h.edits, h.tpast, h.next]
    simp [CObj.expandEdits, atKey]
  tpast := by
    simp only [BuildF.treeOp, Build.treeOp, Array.toList_push]
    rw [h.tpast, atKey_append, atKey_cons_eq (p := []) rfl, atKey_nil, h.next]
    simp

/-- **A whole fold of mode ops crosses the simulation** (C31-R-modes-fold), by iterating
`BRel.treeOp`. This is why the folded snapshot needs no second copy of `sim_snapshot_core`:
`Build.chmodOp` and `BuildF.chmodOp` are both just `treeOp (.chmod ..)`. -/
theorem BRel.chmodOp_fold :
    ∀ (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) {bf : BuildF} {b : Build},
      BRel o E bf b → BRel o E (ms.foldl BuildF.chmodOp bf) (ms.foldl Build.chmodOp b)
  | [], _, _, h => h
  | x :: r, bf, b, h => by
    simp only [List.foldl_cons]
    exact BRel.chmodOp_fold r (h.treeOp (.chmod x.1 x.2.1 x.2.2.1 x.2.2.2))

theorem LKeys.treeOp {bf : BuildF} {K : Nat → Prop} (h : LKeys bf K) (raw : Tree.Raw) :
    LKeys (bf.treeOp raw) K := by
  intro e he hk
  simp only [BuildF.treeOp, Array.toList_push, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · exact h e he hk
  · exact absurd rfl hk

theorem BRel.lineOps {bf : BuildF} {b : Build} (h : BRel o E bf b) (v : FView) (cv : View) (f : Nat)
    (old : List (Nat × Bytes)) (new : List Bytes) (hk : atKey bf.edits.toList (fileKey f) = [])
    (hE : E (fileKey f) = baseOf cv f) :
    BRel o E (bf.lineOps v f old new) (b.lineOps cv f old new) := by
  obtain ⟨d1, d2, d3⟩ := diffLinesF_eq (baseOf cv f) old new bf.next
  have hp := diffLines_pasts (baseOf cv f) old new bf.next
  have hG : (diffLinesF old new bf.next).1.toList.map (fun (x : Nat × Lines.Raw) => CEdit.line "f" [toString f] x.1 x.2) =
      (diffLines (baseOf cv f) old new bf.next).1.map fun x => CEdit.line "f" [toString f] x.id x.raw := by
    rw [d1, List.map_map]; rfl
  have hb : baseOf cv f = sortIds ((cv.get (fileKey f)).asLines.ops.map (·.id)) := rfl
  refine ⟨?_, h.inodes, ?_, ?_, ?_⟩
  · simp only [BuildF.lineOps, Build.lineOps]
    rw [d3, h.next]; rfl
  · simp only [BuildF.lineOps, Build.lineOps, Array.toList_append]
    rw [h.texts, d2, h.next]; rfl
  · simp only [BuildF.lineOps, Build.lineOps, Array.toList_append, Array.toList_map]
    rw [expandEdits_append, ← h.edits, ← h.next, ← hb]
    congr 1
    rw [hG, List.nil_append]
    exact (expandEdits_batch o E "f" [toString f] _ _ [] (by rw [show ("f" :: [toString f]) = fileKey f from rfl, hk]; rfl)
      (fun k hk' => by rw [hp k hk', ← hE]; simp; rfl)).symm
  · simp only [BuildF.lineOps, Build.lineOps, Array.toList_append, Array.toList_map]
    rw [h.tpast, atKey_append, atKey_nil_of (p := [])
      (es := List.map (fun x => CEdit.line "f" [toString f] x.fst x.snd) (diffLinesF old new bf.next).fst.toList)
      (fun e he => ?_), List.append_nil]
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
    simp

theorem LKeys.lineOps {bf : BuildF} {K : Nat → Prop} (h : LKeys bf K) (v : FView) (f : Nat)
    (old : List (Nat × Bytes)) (new : List Bytes) (hf : K f) : LKeys (bf.lineOps v f old new) K := by
  intro e he hk
  simp only [BuildF.lineOps, Array.toList_append, Array.toList_map, List.mem_append, List.mem_map] at he
  rcases he with he | ⟨x, _, rfl⟩
  · exact h e he hk
  · exact ⟨f, rfl, hf⟩

theorem lineOps_next (bf : BuildF) (v : FView) (f : Nat) (old : List (Nat × Bytes)) (new : List Bytes) :
    bf.next ≤ (bf.lineOps v f old new).next := by
  simp only [BuildF.lineOps]
  rw [(diffLinesF_eq [] old new bf.next).2.2]
  exact diffLines_next _ _ _ _

end

section
variable {o : CObj} {E : Path → List Nat}

theorem BRel.setInodes {bf : BuildF} {b : Build} (h : BRel o E bf b) (I : List (List String × Tree.Inode)) :
    BRel o E { bf with inodes := I } { b with inodes := I } :=
  ⟨h.next, rfl, h.texts, h.edits, h.tpast⟩

theorem treeOp_next (bf : BuildF) (raw : Tree.Raw) : (bf.treeOp raw).next = bf.next + 1 := rfl

def parOfF (b : BuildF) (p : List String) : Tree.Parent :=
  match b.inodes.lookup p.dropLast with
  | some d => .inode d
  | none => .root

def mkBF (b : BuildF) (W : Workspace) (p : List String) : BuildF :=
  let b' := b.treeOp (.mk (parOfF b p) (p.getLast?.getD "") (mkKind W p))
  { b' with inodes := b'.inodes ++ [(p, b.next)] }

theorem makeF_eq (b : BuildF) (v : FView) (W : Workspace) (p : List String) :
    b.make v W p = match W.lookup p with
      | some bytes => (mkBF b W p).lineOps v b.next [] (splitLines bytes)
      | none => mkBF b W p := rfl

theorem BRel.mkStep {bf : BuildF} {b : Build} (h : BRel o E bf b) (W : Workspace) (p : List String) :
    BRel o E (mkBF bf W p) (mkB b W p) := by
  have hp : parOfF bf p = parOf b p := by simp only [parOfF, parOf, h.inodes]; rfl
  have h1 := h.treeOp (.mk (parOf b p) (p.getLast?.getD "") (mkKind W p))
  refine ⟨?_, ?_, h1.texts, ?_, ?_⟩
  · exact h1.next
  · simp only [mkBF, mkB, BuildF.treeOp, Build.treeOp, h.inodes, h.next]
  · simp only [mkBF, mkB, hp]; exact h1.edits
  · simp only [mkBF, mkB, hp]; exact h1.tpast

theorem mkBF_next (b : BuildF) (W : Workspace) (p : List String) : (mkBF b W p).next = b.next + 1 := rfl

theorem LKeys.mk {bf : BuildF} {K : Nat → Prop} (h : LKeys bf K) (W : Workspace) (p : List String) :
    LKeys (mkBF bf W p) K := h.treeOp _

theorem BRel.make {bf : BuildF} {b : Build} (h : BRel o E bf b) (v : FView) (cv : View) (W : Workspace)
    (p : List String) (n0 : Nat) (hK : LKeys bf fun g => n0 ≤ g ∧ g < bf.next) (hn : n0 ≤ bf.next)
    (hcov : ∀ g, E (fileKey g) = baseOf cv g) :
    BRel o E (bf.make v W p) (b.make cv W p) ∧
      LKeys (bf.make v W p) (fun g => n0 ≤ g ∧ g < (bf.make v W p).next) ∧ n0 ≤ (bf.make v W p).next := by
  rw [makeF_eq, make_eq]
  have h1 := h.mkStep W p
  have hK1 : LKeys (mkBF bf W p) (fun g => n0 ≤ g ∧ g < bf.next) := hK.mk W p
  cases hw : W.lookup p with
  | some bytes =>
    simp only
    have hl := h1.lineOps v cv bf.next [] (splitLines bytes)
      (hK1.atKey_nil (fun hf => Nat.lt_irrefl _ hf.2)) (hcov _)
    have hnx : bf.next + 1 ≤ ((mkBF bf W p).lineOps v bf.next [] (splitLines bytes)).next := by
      have := lineOps_next (mkBF bf W p) v bf.next [] (splitLines bytes)
      rwa [mkBF_next] at this
    rw [← h.next]
    refine ⟨hl, ?_, Nat.le_trans (Nat.le_succ_of_le hn) hnx⟩
    exact (hK1.mono fun g hg => ⟨hg.1, Nat.lt_of_lt_of_le hg.2 (Nat.le_trans (Nat.le_succ _) hnx)⟩).lineOps
      v _ _ _ ⟨hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hnx⟩
  | none =>
    simp only
    refine ⟨h1, hK1.mono fun g hg => ⟨hg.1, Nat.lt_succ_of_lt hg.2⟩, ?_⟩
    rw [mkBF_next]
    exact Nat.le_succ_of_le hn

theorem phase1F : ∀ (gone : List Tree.Inode) (bf : BuildF) (b : Build) (K : Nat → Prop),
    BRel o E bf b → LKeys bf K →
    BRel o E (gone.foldl (fun b f => b.treeOp (.rm f)) bf) (gone.foldl (fun b f => b.treeOp (.rm f)) b) ∧
      LKeys (gone.foldl (fun b f => b.treeOp (.rm f)) bf) K ∧
      bf.next ≤ (gone.foldl (fun b f => b.treeOp (.rm f)) bf).next
  | [], _, _, _, h, hK => ⟨h, hK, Nat.le_refl _⟩
  | f :: gone, bf, b, K, h, hK => by
    obtain ⟨a1, a2, a3⟩ := phase1F gone _ _ K (h.treeOp (.rm f)) (hK.treeOp _)
    exact ⟨a1, a2, Nat.le_trans (Nat.le_succ _) a3⟩

theorem phase2F (v : FView) (cv : View) (W : Workspace) (n0 : Nat) (hcov : ∀ g, E (fileKey g) = baseOf cv g) :
    ∀ (ps : List (List String)) (bf : BuildF) (b : Build),
    BRel o E bf b → LKeys bf (fun g => n0 ≤ g ∧ g < bf.next) → n0 ≤ bf.next →
    BRel o E (ps.foldl (fun b p => b.make v W p) bf) (ps.foldl (fun b p => b.make cv W p) b) ∧
      LKeys (ps.foldl (fun b p => b.make v W p) bf) (fun g => n0 ≤ g) ∧
      n0 ≤ (ps.foldl (fun b p => b.make v W p) bf).next
  | [], _, _, h, hK, hn => ⟨h, hK.mono fun g hg => hg.1, hn⟩
  | p :: ps, bf, b, h, hK, hn => by
    obtain ⟨a1, a2, a3⟩ := h.make v cv W p n0 hK hn hcov
    exact phase2F v cv W n0 hcov ps _ _ a1 a2 a3

theorem phase3F (v : FView) (cv : View) (W : Workspace) (n0 : Nat) (hcov : ∀ g, E (fileKey g) = baseOf cv g) :
    ∀ (rest done : List LiveE) (bf : BuildF) (b : Build),
    BRel o E bf b → LKeys bf (fun g => n0 ≤ g ∨ g ∈ done.map (·.1)) → ((done ++ rest).map (·.1)).Nodup →
    (∀ e ∈ rest, e.1 < n0) →
    BRel o E (rest.foldl (fKeptStep v W) bf) (rest.foldl (SnapBuild.keptStep cv W) b)
  | [], _, _, _, h, _, _, _ => h
  | e :: rest, done, bf, b, h, hK, hnd, hlt => by
    simp only [List.foldl_cons]
    have hnd' : ((done ++ [e]) ++ rest).map (·.1) |>.Nodup := by simpa using hnd
    have hlt' : ∀ e' ∈ rest, e'.1 < n0 := fun e' he' => hlt e' (.tail _ he')
    have he1 : e.1 ∉ done.map (·.1) := by
      intro hm
      rw [List.map_append, List.map_cons] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ hm _ (.head _) rfl
    unfold fKeptStep SnapBuild.keptStep
    cases hm : e.2.2.2 with
    | none =>
      simp only
      exact phase3F v cv W n0 hcov rest (done ++ [e]) _ _ h
        (hK.mono fun g hg => hg.elim .inl fun h' => .inr (by simp [h'])) hnd' hlt'
    | some old =>
    cases hw : W.lookup e.2.1 with
    | none =>
      simp only
      exact phase3F v cv W n0 hcov rest (done ++ [e]) _ _ h
        (hK.mono fun g hg => hg.elim .inl fun h' => .inr (by simp [h'])) hnd' hlt'
    | some bytes =>
      simp only
      refine phase3F v cv W n0 hcov rest (done ++ [e]) _ _
        (h.lineOps v cv e.1 old (splitLines bytes) (hK.atKey_nil fun hf => hf.elim
          (fun h' => absurd (hlt e (.head _)) (Nat.not_lt_of_le h')) he1) (hcov _))
        ((hK.mono fun g hg => hg.elim .inl fun h' => .inr (by simp [h']))
          |>.lineOps v e.1 old (splitLines bytes) (.inr (by simp))) hnd' hlt'

end

/-- The fast snapshot change, expanded, is the reference snapshot change. -/
theorem snapshot_expand (v : FView) (cv : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (E : Path → List Nat)
    (hT : (v.get treePath).treeOps.toList = sTops cv) (hF : ∀ f, v.fileLines f = fileLines cv f)
    (hcov : ∀ g, E (fileKey g) = baseOf cv g) (hcov0 : E [] = sortIds ((sTops cv).map (·.id)))
    (hlt : ∀ e ∈ sKept cv W, e.1 < next) (rd : List (List String)) :
    (v.snapshot W cid deps info next rd).expand E = snapshot cv W cid deps info next rd := by
  rw [fsnapshot_eq v cv W cid deps info next hT hF rd, snapshot_eq]
  generalize ho : (⟨cid, deps, readKeys (sTops cv) rd, info, (fB3 v cv W next).edits.toList,
    (fB3 v cv W next).texts.toList.map BA.entA⟩ : CObj) = o
  have h0 : BRel o E (fB0 cv W next) (sB0 cv W next) :=
    ⟨rfl, rfl, rfl, rfl, by simp [fB0, sB0, hcov0, atKey_nil]⟩
  obtain ⟨h1, k1, n1⟩ := phase1F (sGone cv W) _ _ (fun _ => False) h0 (fun e he => by simp [fB0] at he)
  obtain ⟨h2, k2, _⟩ := phase2F v cv W next hcov (sToMake cv W) _ _ h1
    (k1.mono fun g hg => hg.elim) n1
  have h3 := phase3F v cv W next hcov (sKept cv W) [] _ _ h2 (k2.mono fun g hg => .inl hg)
    (by simpa using sKept_keys_nodup) hlt
  subst ho
  show (⟨⟨cid, deps, CObj.expandEdits _ E [] (fB3 v cv W next).edits.toList, readKeys (sTops cv) rd, info⟩,
    ((fB3 v cv W next).texts.toList.map BA.entA).map BA.entL⟩ : ChangeObj) =
    ⟨⟨cid, deps, (sB3 cv W next).edits, readKeys (sTops cv) rd, info⟩, (sB3 cv W next).texts⟩
  have e1 : (sB3 cv W next).edits = _ := h3.edits
  have e2 : (fB3 v cv W next).texts.toList = (sB3 cv W next).texts := h3.texts
  rw [e1, BA.map_entL_entA, e2]; rfl

/-- **`snapshot_expand` for the folded snapshot** (C31-R-modes-fold): the SAME phase chain,
then one `BRel.chmodOp_fold` step. The fold crosses the simulation because `Build.chmodOp` and
`BuildF.chmodOp` are both `treeOp (.chmod ..)` on builders that `BRel` already relates -- which
is why this needs no second copy of the phase argument. -/
theorem snapshotM_expand (v : FView) (cv : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (E : Path → List Nat)
    (hT : (v.get treePath).treeOps.toList = sTops cv) (hF : ∀ f, v.fileLines f = fileLines cv f)
    (hcov : ∀ g, E (fileKey g) = baseOf cv g) (hcov0 : E [] = sortIds ((sTops cv).map (·.id)))
    (hlt : ∀ e ∈ sKept cv W, e.1 < next) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    (v.snapshotM W cid deps info next rd ms).expand E = snapshotM cv W cid deps info next rd ms := by
  rw [fsnapshotM_eq v cv W cid deps info next hT hF rd ms, snapshotM_eq]
  generalize ho : (⟨cid, deps, readKeys (sTops cv) rd, info,
    (ms.foldl BuildF.chmodOp (fB3 v cv W next)).edits.toList,
    (ms.foldl BuildF.chmodOp (fB3 v cv W next)).texts.toList.map BA.entA⟩ : CObj) = o
  have h0 : BRel o E (fB0 cv W next) (sB0 cv W next) :=
    ⟨rfl, rfl, rfl, rfl, by simp [fB0, sB0, hcov0, atKey_nil]⟩
  obtain ⟨h1, k1, n1⟩ := phase1F (sGone cv W) _ _ (fun _ => False) h0 (fun e he => by simp [fB0] at he)
  obtain ⟨h2, k2, _⟩ := phase2F v cv W next hcov (sToMake cv W) _ _ h1
    (k1.mono fun g hg => hg.elim) n1
  have h3 := phase3F v cv W next hcov (sKept cv W) [] _ _ h2 (k2.mono fun g hg => .inl hg)
    (by simpa using sKept_keys_nodup) hlt
  have h4 := BRel.chmodOp_fold ms h3
  subst ho
  show (⟨⟨cid, deps, CObj.expandEdits _ E [] (ms.foldl BuildF.chmodOp (fB3 v cv W next)).edits.toList,
      readKeys (sTops cv) rd, info⟩,
    (((ms.foldl BuildF.chmodOp (fB3 v cv W next)).texts.toList.map BA.entA).map BA.entL)⟩ : ChangeObj) =
    ⟨⟨cid, deps, (ms.foldl Build.chmodOp (sB3 cv W next)).edits, readKeys (sTops cv) rd, info⟩,
      (ms.foldl Build.chmodOp (sB3 cv W next)).texts⟩
  have e1 : (ms.foldl Build.chmodOp (sB3 cv W next)).edits = _ := h4.edits
  have e2 : (ms.foldl BuildF.chmodOp (fB3 v cv W next)).texts.toList
      = (ms.foldl Build.chmodOp (sB3 cv W next)).texts := h4.texts
  rw [e1, BA.map_entL_entA, e2]; rfl

/-! ## The ids of a snapshot change are fresh and distinct -/

theorem delOps_ids (kept : List Lines.OpId) : ∀ (xs : List Lines.OpId) (past : List Nat) (n : Nat),
    (delOps kept xs past n).1.map (·.id) = List.range' n ((delOps kept xs past n).2.2 - n)
  | [], _, n => by simp [delOps]
  | x :: xs, past, n => by
    unfold delOps
    split
    · exact delOps_ids kept xs past n
    · have ih := delOps_ids kept xs (past ++ [n]) (n + 1)
      have hge := delOps_next kept xs (past ++ [n]) (n + 1)
      simp only [List.map_cons]
      rw [ih, show (delOps kept xs (past ++ [n]) (n + 1)).2.2 - n =
        ((delOps kept xs (past ++ [n]) (n + 1)).2.2 - (n + 1)) + 1 by omega, List.range'_succ]

theorem insOps_ids (km : List (Option Lines.OpId)) : ∀ (j : Nat) (ys : List Bytes) (doc : List Lines.OpId)
    (past : List Nat) (n : Nat),
    (insOps km j ys doc past n).1.map (·.id) = List.range' n ((insOps km j ys doc past n).2.2 - n)
  | _, [], _, _, n => by simp [insOps]
  | j, y :: ys, doc, past, n => by
    unfold insOps
    split
    · exact insOps_ids km (j + 1) ys _ past n
    · have ih := insOps_ids km (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)
      have hge := insOps_next km (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)
      simp only [List.map_cons]
      rw [ih, show (insOps km (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).2.2 - n =
        ((insOps km (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).2.2 - (n + 1)) + 1 by omega,
        List.range'_succ]

theorem diffLines_ids (base : List Nat) (old : List (Lines.OpId × Bytes)) (new : List Bytes) (next : Nat) :
    (diffLines base old new next).1.map (·.id) = List.range' next ((diffLines base old new next).2.2 - next) := by
  unfold diffLines
  simp only [List.map_append]
  rw [delOps_ids, insOps_ids]
  have h1 := delOps_next (List.filterMap (fun x => (List.map (fun x => x.fst) old)[x.fst]?)
    (if validPairs (List.map (fun x => x.snd) old) new (lcsPairs (List.map (fun x => x.snd) old) new) = true then
      lcsPairs (List.map (fun x => x.snd) old) new else [])) (List.map (fun x => x.fst) old) base next
  generalize (delOps _ _ base next) = D at h1 ⊢
  obtain ⟨dels, past, a⟩ := D
  simp only at h1 ⊢
  have h2 := insOps_next (keepMap (if validPairs (List.map (fun x => x.snd) old) new
    (lcsPairs (List.map (fun x => x.snd) old) new) = true then
      lcsPairs (List.map (fun x => x.snd) old) new else []) (List.map (fun x => x.fst) old) new.length) 0 new [] past a
  generalize (insOps _ 0 new [] past a) = J at h2 ⊢
  obtain ⟨ins, texts, b⟩ := J
  simp only at h2 ⊢
  rw [show b - next = (a - next) + (b - a) by omega]
  rw [← List.range'_append_1, show next + (a - next) = a by omega]

/-- The ids a compact build has emitted: consecutive, from `n0`. -/
def IdsRange (n0 : Nat) (bf : BuildF) : Prop :=
  bf.edits.toList.map (·.id) = List.range' n0 (bf.next - n0) ∧ n0 ≤ bf.next

theorem IdsRange.treeOp {n0 : Nat} {bf : BuildF} (h : IdsRange n0 bf) (raw : Tree.Raw) :
    IdsRange n0 (bf.treeOp raw) := by
  refine ⟨?_, Nat.le_succ_of_le h.2⟩
  simp only [BuildF.treeOp, Array.toList_push, List.map_append, h.1, List.map_cons, List.map_nil, CEdit.id_tree]
  rw [show bf.next + 1 - n0 = (bf.next - n0) + 1 by have := h.2; omega, List.range'_concat]
  congr 2; have := h.2; omega

theorem IdsRange.lineOps {n0 : Nat} {bf : BuildF} (h : IdsRange n0 bf) (v : FView) (f : Nat)
    (old : List (Nat × Bytes)) (new : List Bytes) : IdsRange n0 (bf.lineOps v f old new) := by
  obtain ⟨d1, _, d3⟩ := diffLinesF_eq [] old new bf.next
  have hids := diffLines_ids [] old new bf.next
  have hge := diffLines_next [] old new bf.next
  refine ⟨?_, ?_⟩
  · simp only [BuildF.lineOps, Array.toList_append, Array.toList_map, List.map_append, List.map_map, h.1]
    have : ((diffLinesF old new bf.next).1.toList.map ((·.id) ∘ fun (x : Nat × Lines.Raw) =>
        CEdit.line "f" [toString f] x.1 x.2)) = (diffLines [] old new bf.next).1.map (·.id) := by
      rw [d1, List.map_map]; rfl
    rw [this, hids, d3]
    have := h.2
    rw [show (diffLines [] old new bf.next).2.2 - n0 = (bf.next - n0) +
      ((diffLines [] old new bf.next).2.2 - bf.next) by omega, ← List.range'_append_1,
      show n0 + (bf.next - n0) = bf.next by omega]
  · simp only [BuildF.lineOps]
    rw [d3]; exact Nat.le_trans h.2 hge

theorem IdsRange.make {n0 : Nat} {bf : BuildF} (h : IdsRange n0 bf) (v : FView) (W : Workspace)
    (p : List String) : IdsRange n0 (bf.make v W p) := by
  rw [makeF_eq]
  have h1 : IdsRange n0 (mkBF bf W p) := h.treeOp _
  split
  · exact h1.lineOps v _ _ _
  · exact h1

theorem idsRange_fold {α} {n0 : Nat} (step : BuildF → α → BuildF)
    (hs : ∀ b a, IdsRange n0 b → IdsRange n0 (step b a)) :
    ∀ (l : List α) (b : BuildF), IdsRange n0 b → IdsRange n0 (l.foldl step b)
  | [], _, h => h
  | a :: l, b, h => idsRange_fold step hs l _ (hs b a h)

theorem fB3_ids (v : FView) (cv : View) (W : Workspace) (next : Nat) : IdsRange next (fB3 v cv W next) := by
  have h0 : IdsRange next (fB0 cv W next) := ⟨by simp [fB0], Nat.le_refl _⟩
  have h1 : IdsRange next (fB1 cv W next) :=
    idsRange_fold _ (fun b _ h => h.treeOp _) _ _ h0
  have h2 : IdsRange next (fB2 v cv W next) :=
    idsRange_fold _ (fun b p h => h.make v W p) _ _ h1
  refine idsRange_fold _ (fun b e h => ?_) _ _ h2
  unfold fKeptStep
  split
  · exact h.lineOps v _ _ _
  · exact h

/-- The fast snapshot change's op ids are fresh and distinct. -/
theorem snapshot_ids (v : FView) (cv : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (hT : (v.get treePath).treeOps.toList = sTops cv)
    (hF : ∀ f, v.fileLines f = fileLines cv f) (rd : List (List String)) :
    (∀ e ∈ (v.snapshot W cid deps info next rd).edits, next ≤ e.id) ∧
      ((v.snapshot W cid deps info next rd).edits.map CEdit.id).Nodup := by
  rw [fsnapshot_eq v cv W cid deps info next hT hF rd]
  have h := (fB3_ids v cv W next).1
  refine ⟨fun e he => ?_, ?_⟩
  · have hm : e.id ∈ (fB3 v cv W next).edits.toList.map (·.id) := List.mem_map_of_mem he
    rw [h, List.mem_range'] at hm
    obtain ⟨i, _, hi⟩ := hm
    omega
  · show ((fB3 v cv W next).edits.toList.map (·.id)).Nodup
    rw [h]; exact List.nodup_range'

/-- Folding mode ops keeps the id range, since each is a `treeOp` (C31-R-modes-fold). -/
theorem IdsRange.chmodOp_fold {n0 : Nat}
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) {bf : BuildF}
    (h : IdsRange n0 bf) : IdsRange n0 (ms.foldl BuildF.chmodOp bf) :=
  idsRange_fold BuildF.chmodOp (fun _ _ h => h.treeOp _) ms _ h

/-- **`snapshot_ids` for the folded snapshot**: the mode ops draw from the SAME counter, so
their ids are fresh and distinct exactly as the content's are. This is what the earlier
`CObj.withModeEdits` could not give -- it restarted the numbering at 0. -/
theorem snapshotM_ids (v : FView) (cv : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (hT : (v.get treePath).treeOps.toList = sTops cv)
    (hF : ∀ f, v.fileLines f = fileLines cv f) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    (∀ e ∈ (v.snapshotM W cid deps info next rd ms).edits, next ≤ e.id) ∧
      ((v.snapshotM W cid deps info next rd ms).edits.map CEdit.id).Nodup := by
  rw [fsnapshotM_eq v cv W cid deps info next hT hF rd ms]
  have h := (IdsRange.chmodOp_fold ms (fB3_ids v cv W next)).1
  refine ⟨fun e he => ?_, ?_⟩
  · have hm : e.id ∈ (ms.foldl BuildF.chmodOp (fB3 v cv W next)).edits.toList.map (·.id) :=
      List.mem_map_of_mem he
    rw [h, List.mem_range'] at hm
    obtain ⟨i, _, hi⟩ := hm
    omega
  · show ((ms.foldl BuildF.chmodOp (fB3 v cv W next)).edits.toList.map (·.id)).Nodup
    rw [h]; exact List.nodup_range'

end Mochi.Impl.Fast
