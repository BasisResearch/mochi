import Mochi.Impl.Proof.SnapshotTree

/-!
# The snapshot change, phase by phase

`snapshot` threads a `Build` through three folds: removals, makes (each
with the line inserts of a made file), and the line diffs of kept files.
`BInv` describes a `Build` by the tree ops it has emitted (`TN`) and the
line diffs it has emitted (`L`: inode, first id, old lines, new lines).
-/

namespace Mochi.Impl.SnapBuild

open Mochi.Tree Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapList Mochi.Impl.SnapTree

/-! ## The pieces of `snapshot`, named -/

section
variable (v : View) (W : Workspace) (next : Nat)

def sTops : List Tree.Op := (v.get treePath).asTree.ops

def sWanted : List (List String × Bool) :=
  (wantedDirs W).map (·, false) ++ W.map fun (p, _) => (p, true)

abbrev LiveE := Tree.Inode × List String × Bool × Option (List (Nat × Bytes))

def sLiveOf (t : List (Tree.Inode × Tree.Loc)) : List LiveE :=
  t.filterMap fun (f, _) => (pathOf t (t.length + 1) (.inode f)).map fun path =>
    let isFile := Tree.isFileK (Tree.kindOf (sTops v) f) = true
    (f, path, isFile, if isFile then fileLines v f else none)

def sLive : List LiveE :=
  match TreeK.flatten ⟨sTops v⟩ with
  | none => []
  | some t => sLiveOf v t

def sKeep (e : LiveE) : Bool :=
  (sWanted W).contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
    (sLive v).all fun e' => !(e'.2.1.isPrefixOf e.2.1 && e'.2.1 != e.2.1) || !e'.2.2.1

def sKept : List LiveE := (sLive v).filter (sKeep v W)

def sGone : List Tree.Inode :=
  match TreeK.flatten ⟨sTops v⟩ with
  | none => (Tree.support (sTops v)).filter fun f => (aliveTargets' (sTops v) f).any Option.isSome
  | some _ => ((sLive v).filter (!sKeep v W ·)).map (·.1)

def sB0 : Build := ⟨next, sortIds ((sTops v).map (·.id)), [], [], (sKept v W).map fun e => (e.2.1, e.1)⟩

def sB1 : Build := (sGone v W).foldl (fun b f => b.treeOp (.rm f)) (sB0 v W next)

def sToMake : List (List String) :=
  (((sWanted W).map (·.1)).filter (fun p => !((sKept v W).any (·.2.1 == p)))).mergeSort
    fun p q => p.length ≤ q.length

def sB2 : Build := (sToMake v W).foldl (fun b p => b.make v W p) (sB1 v W next)

def keptStep (b : Build) (e : LiveE) : Build :=
  match e.2.2.2, W.lookup e.2.1 with
  | some old, some bytes => b.lineOps v e.1 old (splitLines bytes)
  | _, _ => b

def sB3 : Build := (sKept v W).foldl (keptStep v W) (sB2 v W next)

theorem snapshot_eq (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) :
    snapshot v W cid deps info next rd =
      ⟨⟨cid, deps, (sB3 v W next).edits, readKeys (sTops v) rd, info⟩, (sB3 v W next).texts⟩ :=
  rfl

/-- `snapshot_eq` for the folded snapshot (C31-R-modes-fold): the mode ops are folded onto
`sB3`, the same builder the content went through. -/
theorem snapshotM_eq (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    snapshotM v W cid deps info next rd ms =
      ⟨⟨cid, deps, (ms.foldl Build.chmodOp (sB3 v W next)).edits, readKeys (sTops v) rd, info⟩,
        (ms.foldl Build.chmodOp (sB3 v W next)).texts⟩ :=
  rfl

end

/-! ## Ops of a change at a key -/

def editsAt (es : List (Edit repoRegistry)) (p : Path) : List (repoRegistry.kindOf p).Op :=
  es.filterMap fun e => if h : e.path = p then some (h ▸ e.op) else none

theorem opsAt_eq (c : Change repoRegistry) (p : Path) : c.opsAt p = editsAt c.edits p := rfl

theorem editsAt_append (a b : List (Edit repoRegistry)) (p : Path) :
    editsAt (a ++ b) p = editsAt a p ++ editsAt b p := List.filterMap_append

theorem editsAt_tree_tree (o : Tree.Op) : editsAt [⟨[], o⟩] [] = [o] := rfl

theorem editsAt_tree_lines (o : Tree.Op) (k : String) (ks : List String) :
    editsAt [⟨[], o⟩] (k :: ks) = [] := rfl

theorem editsAt_cons_ne (e : Edit repoRegistry) (es : List (Edit repoRegistry)) (p : Path)
    (h : e.path ≠ p) : editsAt (e :: es) p = editsAt es p := by
  simp [editsAt, h]

theorem editsAt_cons_line (f : Nat) (o : Lines.Op) (es : List (Edit repoRegistry)) :
    editsAt ((⟨fileKey f, o⟩ : Edit repoRegistry) :: es) (fileKey f) = o :: editsAt es (fileKey f) := by
  unfold editsAt
  rw [List.filterMap_cons]
  split
  · next heq =>
    split at heq
    · cases heq
    · next hn => exact absurd rfl hn
  · next b heq =>
    split at heq
    · cases heq; rfl
    · next hn => exact absurd rfl hn

theorem editsAt_lines_tree (f : Nat) (ops : List Lines.Op) :
    editsAt (ops.map fun o => (⟨fileKey f, o⟩ : Edit repoRegistry)) [] = [] := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    exact (editsAt_cons_ne _ _ _ (List.cons_ne_nil _ _)).trans ih

theorem editsAt_lines (f : Nat) (ops : List Lines.Op) (k : String) (ks : List String) :
    editsAt (ops.map fun o => (⟨fileKey f, o⟩ : Edit repoRegistry)) (k :: ks) =
      if fileKey f = k :: ks then ops else [] := by
  by_cases h : fileKey f = k :: ks
  · simp only [h, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := List.cons.inj (h : "f" :: [toString f] = k :: ks)
    induction ops with
    | nil => rfl
    | cons o ops ih =>
      exact (editsAt_cons_line f o _).trans (congrArg (o :: ·) ih)
  · simp only [h, ↓reduceIte]
    induction ops with
    | nil => rfl
    | cons o ops ih =>
      exact (editsAt_cons_ne _ _ _ h).trans ih

/-! ## Line diffs emitted so far -/

def baseOf (v : View) (f : Nat) : List Nat := sortIds ((v.get (fileKey f)).asLines.ops.map (·.id))

def VOf (v : View) (f : Nat) : List Lines.Op := (v.get (fileKey f)).asLines.ops

/-- A line diff: inode, first id, old lines (with texts), new lines. -/
abbrev LEnt := Tree.Inode × Nat × List (Nat × Bytes) × List Bytes

def D (v : View) (e : LEnt) : List Lines.Op × List (Nat × Bytes) × Nat :=
  diffLines (baseOf v e.1) e.2.2.1 e.2.2.2 e.2.1

/-- The ids of the diffs are consecutive ranges, from `n` up to `m`. -/
def Chain (v : View) : Nat → List LEnt → Nat → Prop
  | n, [], m => n ≤ m
  | n, e :: L, m => n ≤ e.2.1 ∧ Chain v (D v e).2.2 L m

theorem Chain.mono {v : View} : ∀ {n L m m'}, Chain v n L m → m ≤ m' → Chain v n L m'
  | _, [], _, _, h, hm => Nat.le_trans h hm
  | _, _ :: _, _, _, h, hm => ⟨h.1, Chain.mono h.2 hm⟩

theorem Chain.snoc {v : View} : ∀ {n L m} (e : LEnt), Chain v n L m → m ≤ e.2.1 →
    Chain v n (L ++ [e]) (D v e).2.2
  | _, [], _, _, h, hm => ⟨Nat.le_trans h hm, Nat.le_refl _⟩
  | _, _ :: _, _, e, h, hm => ⟨h.1, Chain.snoc e h.2 hm⟩

/-- The old document of a diff is what the view denotes at its key. -/
def Valid (v : View) (e : LEnt) : Prop := Lines.SpecDenotes (VOf v e.1) (e.2.2.1.map (·.1))

/-- `diffLines_correct`, as a hypothesis. -/
def DiffCorrect : Prop :=
  ∀ {V : List Lines.Op}, Lines.Hist V → ∀ {d : Lines.Doc}, Lines.SpecDenotes V d →
    ∀ {old : List (Lines.OpId × Bytes)}, old.map (·.1) = d → ∀ (new : List Bytes) {next : Nat},
    (∀ o ∈ V, o.id < next) → ∀ (base : List Nat), (∀ i, i ∈ base ↔ i ∈ V.map (·.id)) →
    let r := diffLines base old new next
    Lines.Hist (V ++ r.1) ∧ next ≤ r.2.2 ∧ (∀ o ∈ r.1, next ≤ o.id ∧ o.id < r.2.2) ∧
      (r.1.map (·.id)).Nodup ∧ (∀ p ∈ r.2.1, next ≤ p.1 ∧ p.1 < r.2.2) ∧
      ∃ d', Lines.SpecDenotes (V ++ r.1) d' ∧ d'.mapM (fun x => (r.2.1 ++ old).lookup x) = some new

section
variable {v : View} {next : Nat} (hd : DiffCorrect) (hv : v.OK next)
include hd hv

theorem diff_facts {e : LEnt} (hval : Valid v e) (hn : next ≤ e.2.1) :
    let r := D v e
    Lines.Hist (VOf v e.1 ++ r.1) ∧ e.2.1 ≤ r.2.2 ∧ (∀ o ∈ r.1, e.2.1 ≤ o.id ∧ o.id < r.2.2) ∧
      (r.1.map (·.id)).Nodup ∧ (∀ p ∈ r.2.1, e.2.1 ≤ p.1 ∧ p.1 < r.2.2) ∧
      ∃ d', Lines.SpecDenotes (VOf v e.1 ++ r.1) d' ∧
        d'.mapM (fun x => (r.2.1 ++ e.2.2.1).lookup x) = some e.2.2.2 :=
  hd (hv.hist e.1) hval rfl e.2.2.2 (fun o ho => Nat.lt_of_lt_of_le (hv.line_ids _ o ho) hn)
    (baseOf v e.1) (fun i => by simp [baseOf, sortIds, List.mem_mergeSort, ])

theorem chain_bounds : ∀ {n L m}, Chain v n L m → next ≤ n → (∀ e ∈ L, Valid v e) →
    n ≤ m ∧ ∀ e ∈ L, n ≤ e.2.1 ∧ (D v e).2.2 ≤ m
  | _, [], _, h, _, _ => ⟨h, fun _ he => absurd he List.not_mem_nil⟩
  | n, e :: L, m, h, hn, hval => by
    have hf := diff_facts hd hv (hval e (.head _)) (Nat.le_trans hn h.1)
    have ih := chain_bounds h.2 (Nat.le_trans hn (Nat.le_trans h.1 hf.2.1))
      fun e' he' => hval e' (.tail _ he')
    refine ⟨Nat.le_trans h.1 (Nat.le_trans hf.2.1 ih.1), fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨h.1, ih.1⟩
    · have := ih.2 e' he'
      exact ⟨Nat.le_trans h.1 (Nat.le_trans hf.2.1 this.1), this.2⟩

theorem chain_texts : ∀ {n L m}, Chain v n L m → next ≤ n → (∀ e ∈ L, Valid v e) →
    (∀ p ∈ L.flatMap (fun e => (D v e).2.1), n ≤ p.1 ∧ p.1 < m) ∧
    ∀ e ∈ L, ∀ p ∈ (D v e).2.1,
      (L.flatMap (fun e => (D v e).2.1)).lookup p.1 = (D v e).2.1.lookup p.1
  | _, [], _, _, _, _ => ⟨fun _ h => by simp at h, fun _ h => absurd h List.not_mem_nil⟩
  | n, e :: L, m, h, hn, hval => by
    have hf := diff_facts hd hv (hval e (.head _)) (Nat.le_trans hn h.1)
    have hn' : next ≤ (D v e).2.2 := Nat.le_trans hn (Nat.le_trans h.1 hf.2.1)
    have ih := chain_texts h.2 hn' fun e' he' => hval e' (.tail _ he')
    have hb := chain_bounds hd hv h.2 hn' fun e' he' => hval e' (.tail _ he')
    rw [List.flatMap_cons]
    refine ⟨fun p hp => ?_, fun e' he' p hp => ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · have := hf.2.2.2.2.1 p hp
        exact ⟨Nat.le_trans h.1 this.1, Nat.lt_of_lt_of_le this.2 hb.1⟩
      · have := ih.1 p hp
        exact ⟨Nat.le_trans h.1 (Nat.le_trans hf.2.1 this.1), this.2⟩
    · rcases List.mem_cons.1 he' with h1 | he'
      · rw [h1] at hp ⊢
        obtain ⟨b, hb'⟩ : ∃ b, (D v e).2.1.lookup p.1 = some b :=
          Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨p, hp, by simp⟩)
        rw [hb', lookup_append_left hb']
      · have hge := (ih.1 p (List.mem_flatMap.2 ⟨e', he', hp⟩)).1
        rw [lookup_append_right fun q hq => by
          have := (hf.2.2.2.2.1 q hq).2; omega]
        exact ih.2 e' he' p hp

end

/-! ## The invariant of a `Build` -/

structure BInv (v : View) (next : Nat) (b : Build) (TN : List Tree.Op) (L : List LEnt) : Prop where
  tree : editsAt b.edits [] = TN
  lines : ∀ k ks, editsAt b.edits (k :: ks) =
    L.flatMap (fun e => if fileKey e.1 = k :: ks then (D v e).1 else [])
  texts : b.texts = L.flatMap (fun e => (D v e).2.1)
  tpast : b.tpast = (TN.map (·.id)).reverse ++ sortIds ((sTops v).map (·.id))
  next_le : next ≤ b.next
  tn_ids : ∀ q ∈ TN, next ≤ q.id ∧ q.id < b.next
  tn_nodup : (TN.map (·.id)).Nodup
  tn_past : ∀ q ∈ TN, ∀ i ∈ q.past, i ∈ (sTops v).map (·.id) ∨ i < q.id
  tn_saw : ∀ q ∈ TN, ∀ o ∈ sTops v, o.id ∈ q.past
  chain : Chain v next L b.next
  valid : ∀ e ∈ L, Valid v e

theorem BInv.treeOp {v : View} {next : Nat} {b : Build} {TN L} (h : BInv v next b TN L) (raw : Tree.Raw) :
    BInv v next (b.treeOp raw) (TN ++ [⟨b.next, raw, b.tpast⟩]) L where
  tree := by simp only [Build.treeOp]; rw [editsAt_append, h.tree]; rfl
  lines k ks := by simp only [Build.treeOp]; rw [editsAt_append, h.lines, editsAt_tree_lines]; exact List.append_nil _
  texts := h.texts
  tpast := by simp only [Build.treeOp]; rw [h.tpast]; simp
  next_le := Nat.le_succ_of_le h.next_le
  tn_ids q hq := by
    rcases List.mem_append.1 hq with hq | hq
    · have := h.tn_ids q hq; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
    · simp at hq; subst hq; exact ⟨h.next_le, Nat.lt_succ_self _⟩
  tn_nodup := by
    rw [List.map_append]
    refine nodup_append' h.tn_nodup (by simp) fun x hx hx' => ?_
    simp at hx'; subst hx'
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hx
    have := (h.tn_ids q hq).2
    rw [hqe] at this; exact Nat.lt_irrefl _ this
  tn_past q hq i hi := by
    rcases List.mem_append.1 hq with hq | hq
    · exact h.tn_past q hq i hi
    · simp at hq; subst hq
      -- `tpast` is newest first now, so the new ids come before the base in the append.
      simp only [h.tpast, List.mem_append, List.mem_reverse, sortIds, List.mem_mergeSort] at hi
      rcases hi with hi | hi
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hi
        exact .inr (h.tn_ids q' hq').2
      · exact .inl hi
  tn_saw q hq o ho := by
    rcases List.mem_append.1 hq with hq | hq
    · exact h.tn_saw q hq o ho
    · simp at hq; subst hq; simp only [h.tpast]
      exact List.mem_append_right _ (List.mem_mergeSort.2 (List.mem_map_of_mem ho))
  chain := h.chain.mono (Nat.le_succ _)
  valid := h.valid

theorem BInv.lineOps {v : View} {next : Nat} (hd : DiffCorrect) (hv : v.OK next) {b : Build} {TN L}
    (h : BInv v next b TN L) (f : Nat) (old : List (Nat × Bytes)) (new : List Bytes)
    (hval : Valid v (f, b.next, old, new)) :
    BInv v next (b.lineOps v f old new) TN (L ++ [(f, b.next, old, new)]) where
  tree := by simp only [Build.lineOps]; rw [editsAt_append, h.tree, editsAt_lines_tree]; exact List.append_nil _
  lines k ks := by
    simp only [Build.lineOps]
    rw [editsAt_append, h.lines, editsAt_lines, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  texts := by simp only [Build.lineOps]; rw [h.texts, List.flatMap_append]; simp [D, baseOf]
  tpast := h.tpast
  next_le := Nat.le_trans h.next_le (diff_facts hd hv hval h.next_le).2.1
  tn_ids q hq := by
    have := h.tn_ids q hq
    exact ⟨this.1, Nat.lt_of_lt_of_le this.2 (diff_facts hd hv hval h.next_le).2.1⟩
  tn_nodup := h.tn_nodup
  tn_past := h.tn_past
  tn_saw := h.tn_saw
  chain := h.chain.snoc _ (Nat.le_refl _)
  valid e he := by
    rcases List.mem_append.1 he with he | he
    · exact h.valid e he
    · simp at he; subst he; exact hval

theorem BInv.setInodes {v : View} {next : Nat} {b : Build} {TN L} (h : BInv v next b TN L)
    (I : List (List String × Tree.Inode)) : BInv v next { b with inodes := I } TN L :=
  ⟨h.tree, h.lines, h.texts, h.tpast, h.next_le, h.tn_ids, h.tn_nodup, h.tn_past, h.tn_saw, h.chain,
    h.valid⟩

/-! ## Facts about line documents -/

theorem specDenotes_nil : Lines.SpecDenotes [] [] := by
  refine ⟨rfl, ⟨[], List.Perm.refl _, rfl, [], .head _, rfl⟩, fun d' hd' => ?_⟩
  have := (Lines.Sound.exec_sound_parts hd').2.1
  cases d' with
  | nil => rfl
  | cons x d' => exact absurd ((this x).1 (.head _)).1 (by simp [Lines.inserted])

theorem specDenotes_mem {V : List Lines.Op} {d : Lines.Doc} (h : Lines.SpecDenotes V d) {x : Nat}
    (hx : x ∈ d) : ∃ o ∈ V, o.id = x := by
  have := ((Lines.Sound.exec_sound_parts h.2.1).2.1 x).1 hx
  obtain ⟨o, ho, hx⟩ := List.mem_filterMap.1 this.1
  refine ⟨o, ho, ?_⟩
  split at hx
  · cases hx; rfl
  · cases hx

theorem mapM_pair_inv {α β} {g : α → Option β} : ∀ {l : List α} {zs : List (α × β)},
    l.mapM (fun x => (g x).map (x, ·)) = some zs → zs.map (·.1) = l ∧ ∀ p ∈ zs, g p.1 = some p.2
  | [], zs, h => by simp at h; subst h; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, zs, h => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some y =>
      cases hl : l.mapM (fun x => (g x).map (x, ·)) with
      | none => simp [ha, hl] at h
      | some zs' =>
        simp [ha, hl] at h
        subst h
        obtain ⟨h1, h2⟩ := mapM_pair_inv hl
        refine ⟨by simp [h1], fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ha
        · exact h2 p hp

/-- What a clean file of the view gives. -/
theorem fileLines_spec {v : View} {next : Nat} (hv : v.OK next) {f : Nat} {old : List (Nat × Bytes)}
    (h : fileLines v f = some old) :
    Lines.SpecDenotes (VOf v f) (old.map (·.1)) ∧ ∀ p ∈ old, v.texts.lookup p.1 = some p.2 := by
  simp only [fileLines] at h
  cases hf : flatten (v.get (fileKey f)).asLines with
  | none => simp [hf] at h
  | some d =>
    rw [hf] at h
    obtain ⟨h1, h2⟩ := mapM_pair_inv (g := fun x => v.texts.lookup x) h
    refine ⟨?_, h2⟩
    rw [h1]
    exact (flatten_spec (hv.inv _) (hv.hist f) d).1 hf

/-! ## Phase 1: removals -/

section
variable {v : View} {next : Nat}

theorem binv_b0 (W : Workspace) : BInv v next (sB0 v W next) [] [] where
  tree := rfl
  lines _ _ := rfl
  texts := rfl
  tpast := by simp [sB0]
  next_le := Nat.le_refl _
  tn_ids _ h := absurd h List.not_mem_nil
  tn_nodup := List.nodup_nil
  tn_past _ h := absurd h List.not_mem_nil
  tn_saw _ h := absurd h List.not_mem_nil
  chain := Nat.le_refl _
  valid _ h := absurd h List.not_mem_nil

theorem phase1 : ∀ (gone : List Tree.Inode) (b : Build) (TN : List Tree.Op) (L : List LEnt),
    BInv v next b TN L → ∃ R, BInv v next (gone.foldl (fun b f => b.treeOp (.rm f)) b) (TN ++ R) L ∧
      R.map (·.raw) = gone.map .rm ∧ (gone.foldl (fun b f => b.treeOp (.rm f)) b).inodes = b.inodes
  | [], b, TN, L, h => ⟨[], by simpa using h, rfl, rfl⟩
  | f :: gone, b, TN, L, h => by
    obtain ⟨R, h1, h2, h3⟩ := phase1 gone _ _ _ (h.treeOp (.rm f))
    refine ⟨_ :: R, by simpa using h1, by simp [h2], h3⟩

end

/-! ## Phase 2: makes -/

def ParOK (I : List (List String × Nat)) (par : Tree.Parent) (p : List String) : Prop :=
  (par = .root ∧ p.dropLast = []) ∨ ∃ d, par = .inode d ∧ (p.dropLast, d) ∈ I

def mkKind (W : Workspace) (p : List String) : Tree.Kind := if (W.lookup p).isSome then .file else .dir

def MXI (MX : List (List String × Tree.Op)) : List (List String × Nat) := MX.map fun x => (x.1, x.2.id)

structure P2 (W : Workspace) (K : List (List String × Nat)) (b : Build)
    (MX : List (List String × Tree.Op)) (L : List LEnt) : Prop where
  inodes : b.inodes = K ++ MXI MX
  shape : ∀ x ∈ MX, ∃ par, x.2.raw = .mk par (x.1.getLast?.getD "") (mkKind W x.1) ∧
    ParOK (K ++ MXI MX) par x.1
  lmap : L.map (·.1) = (MX.filter fun x => (W.lookup x.1).isSome).map (·.2.id)
  lent : ∀ e ∈ L, ∃ x ∈ MX, e.1 = x.2.id ∧ e.2.2.1 = [] ∧
    ∃ bytes, W.lookup x.1 = some bytes ∧ e.2.2.2 = splitLines bytes

def parOf (b : Build) (p : List String) : Tree.Parent :=
  match b.inodes.lookup p.dropLast with
  | some d => .inode d
  | none => .root

def mkB (b : Build) (W : Workspace) (p : List String) : Build :=
  let b' := b.treeOp (.mk (parOf b p) (p.getLast?.getD "") (mkKind W p))
  { b' with inodes := b'.inodes ++ [(p, b.next)] }

theorem make_eq (b : Build) (v : View) (W : Workspace) (p : List String) :
    b.make v W p = match W.lookup p with
      | some bytes => (mkB b W p).lineOps v b.next [] (splitLines bytes)
      | none => mkB b W p := rfl

section
variable {v : View} {next : Nat} (hd : DiffCorrect) (hv : v.OK next) (W : Workspace)
include hd hv

theorem make_step {K : List (List String × Nat)} {b : Build} {TN : List Tree.Op}
    {MX : List (List String × Tree.Op)} {L : List LEnt} (p : List String)
    (hcl : p.dropLast = [] ∨ p.dropLast ∈ K.map (·.1) ∨ p.dropLast ∈ MX.map (·.1))
    (h : BInv v next b (TN ++ MX.map (·.2)) L) (h2 : P2 W K b MX L) :
    ∃ q L', BInv v next (b.make v W p) (TN ++ (MX ++ [(p, q)]).map (·.2)) L' ∧
      P2 W K (b.make v W p) (MX ++ [(p, q)]) L' := by
  let q : Tree.Op := ⟨b.next, .mk (parOf b p) (p.getLast?.getD "") (mkKind W p), b.tpast⟩
  have hpar : ParOK (K ++ MXI (MX ++ [(p, q)])) (parOf b p) p := by
    simp only [parOf]
    cases hl : b.inodes.lookup p.dropLast with
    | some d =>
      refine .inr ⟨d, rfl, ?_⟩
      have := mem_of_lookup hl
      rw [h2.inodes] at this
      simp only [MXI, List.map_append, ← List.append_assoc]
      exact List.mem_append_left _ this
    | none =>
      refine .inl ⟨rfl, ?_⟩
      rcases hcl with hcl | hcl | hcl
      · exact hcl
      · exfalso
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 hcl
        have := (List.lookup_eq_none_iff.1 hl) y (by rw [h2.inodes]; exact List.mem_append_left _ hy)
        simp [hye] at this
      · exfalso
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 hcl
        have := (List.lookup_eq_none_iff.1 hl) (y.1, y.2.id)
          (by rw [h2.inodes]; exact List.mem_append_right _ (List.mem_map_of_mem hy))
        simp [hye] at this
  have hB : BInv v next (mkB b W p) (TN ++ (MX ++ [(p, q)]).map (·.2)) L := by
    have := (h.treeOp (.mk (parOf b p) (p.getLast?.getD "") (mkKind W p))).setInodes
      ((b.treeOp (.mk (parOf b p) (p.getLast?.getD "") (mkKind W p))).inodes ++ [(p, b.next)])
    have e : TN ++ (MX ++ [(p, q)]).map (·.2) = TN ++ MX.map (·.2) ++ [q] := by simp
    rw [e]; exact this
  have hBnext : (mkB b W p).next = b.next + 1 := rfl
  have hshape : ∀ x ∈ MX ++ [(p, q)], ∃ par, x.2.raw = .mk par (x.1.getLast?.getD "") (mkKind W x.1) ∧
      ParOK (K ++ MXI (MX ++ [(p, q)])) par x.1 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨par', h1, h3⟩ := h2.shape x hx
      refine ⟨par', h1, ?_⟩
      rcases h3 with h3 | ⟨d, hd', hm⟩
      · exact .inl h3
      · refine .inr ⟨d, hd', ?_⟩
        simp only [MXI, List.map_append, ← List.append_assoc]
        exact List.mem_append_left _ (by simpa [MXI] using hm)
    · simp at hx; subst hx; exact ⟨parOf b p, rfl, hpar⟩
  have hinodes : (mkB b W p).inodes = K ++ MXI (MX ++ [(p, q)]) := by
    simp only [mkB, Build.treeOp, h2.inodes, MXI, List.map_append, List.append_assoc]; rfl
  refine ⟨q, ?_⟩
  rw [make_eq]
  cases hw : W.lookup p with
  | none =>
    refine ⟨L, hB, hinodes, hshape, ?_, ?_⟩
    · rw [h2.lmap, List.filter_append]; simp [hw]
    · intro e he
      obtain ⟨x, hx, h1, h3, h4⟩ := h2.lent e he
      exact ⟨x, List.mem_append_left _ hx, h1, h3, h4⟩
  | some bytes =>
    have hval : Valid v (b.next, (mkB b W p).next, [], splitLines bytes) := by
      simp only [Valid, VOf, List.map_nil]
      rw [hv.fresh_keys _ h.next_le]
      exact specDenotes_nil
    refine ⟨L ++ [(b.next, (mkB b W p).next, [], splitLines bytes)], hB.lineOps hd hv _ _ _ hval,
      hinodes, hshape, ?_, ?_⟩
    · rw [List.map_append, h2.lmap, List.filter_append]; simp [hw, q]
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨x, hx, h1, h3, h4⟩ := h2.lent e he
        exact ⟨x, List.mem_append_left _ hx, h1, h3, h4⟩
      · simp at he; subst he
        exact ⟨(p, q), List.mem_append_right _ (.head _), rfl, rfl, bytes, hw, rfl⟩

end

section
variable {v : View} {next : Nat} (hd : DiffCorrect) (hv : v.OK next) (W : Workspace)
include hd hv

theorem phase2 (K : List (List String × Nat)) (M : List (List String))
    (hcl : ∀ pre p post, M = pre ++ p :: post →
      p.dropLast = [] ∨ p.dropLast ∈ K.map (·.1) ∨ p.dropLast ∈ pre) :
    ∀ (rest : List (List String)) (b : Build) (TN : List Tree.Op) (MX : List (List String × Tree.Op))
      (L : List LEnt), MX.map (·.1) ++ rest = M → BInv v next b (TN ++ MX.map (·.2)) L → P2 W K b MX L →
      ∃ MX' L', BInv v next (rest.foldl (fun b p => b.make v W p) b) (TN ++ MX'.map (·.2)) L' ∧
        P2 W K (rest.foldl (fun b p => b.make v W p) b) MX' L' ∧ MX'.map (·.1) = M
  | [], b, TN, MX, L, hM, h, h2 => ⟨MX, L, h, h2, by simpa using hM⟩
  | p :: rest, b, TN, MX, L, hM, h, h2 => by
    have hc := hcl _ p rest hM.symm
    obtain ⟨q, L', h', h2'⟩ := make_step hd hv W p hc h h2
    exact phase2 K M hcl rest _ TN _ L' (by simpa using hM) h' h2'

def hasL (W : Workspace) (k : LiveE) : Bool := k.2.2.2.isSome && (W.lookup k.2.1).isSome

structure P3 (W : Workspace) (done : List LiveE) (L : List LEnt) : Prop where
  lmap : L.map (·.1) = (done.filter (hasL W)).map (·.1)
  lent : ∀ e ∈ L, ∃ k ∈ done, e.1 = k.1 ∧ k.2.2.2 = some e.2.2.1 ∧
    ∃ bytes, W.lookup k.2.1 = some bytes ∧ e.2.2.2 = splitLines bytes

theorem phase3 (Kp : List LiveE)
    (hk : ∀ e ∈ Kp, ∀ old, e.2.2.2 = some old → Lines.SpecDenotes (VOf v e.1) (old.map (·.1))) :
    ∀ (rest done : List LiveE) (b : Build) (TN : List Tree.Op) (L0 L : List LEnt),
      done ++ rest = Kp → BInv v next b TN (L0 ++ L) → P3 W done L →
      ∃ L', BInv v next (rest.foldl (keptStep v W) b) TN (L0 ++ L') ∧ P3 W Kp L'
  | [], done, b, TN, L0, L, hK, h, h3 => ⟨L, h, by rw [← hK, List.append_nil]; exact h3⟩
  | e :: rest, done, b, TN, L0, L, hK, h, h3 => by
    have he : e ∈ Kp := hK ▸ List.mem_append_right _ (.head _)
    have hK' : (done ++ [e]) ++ rest = Kp := by simpa using hK
    simp only [List.foldl_cons]
    cases hl : e.2.2.2 with
    | none =>
      have hs : keptStep v W b e = b := by simp [keptStep, hl]
      rw [hs]
      refine phase3 Kp hk rest (done ++ [e]) b TN L0 L hK' h ⟨?_, ?_⟩
      · rw [h3.lmap, List.filter_append]; simp [hasL, hl]
      · intro e' he'
        obtain ⟨k, hk', h1⟩ := h3.lent e' he'
        exact ⟨k, List.mem_append_left _ hk', h1⟩
    | some old =>
      cases hw : W.lookup e.2.1 with
      | none =>
        have hs : keptStep v W b e = b := by simp [keptStep, hl, hw]
        rw [hs]
        refine phase3 Kp hk rest (done ++ [e]) b TN L0 L hK' h ⟨?_, ?_⟩
        · rw [h3.lmap, List.filter_append]; simp [hasL, hl, hw]
        · intro e' he'
          obtain ⟨k, hk', h1⟩ := h3.lent e' he'
          exact ⟨k, List.mem_append_left _ hk', h1⟩
      | some bytes =>
        have hs : keptStep v W b e = b.lineOps v e.1 old (splitLines bytes) := by
          simp [keptStep, hl, hw]
        rw [hs]
        have hval : Valid v (e.1, b.next, old, splitLines bytes) := hk e he old hl
        have h' := h.lineOps hd hv e.1 old (splitLines bytes) hval
        rw [List.append_assoc] at h'
        refine phase3 Kp hk rest (done ++ [e]) _ TN L0 _ hK' h' ⟨?_, ?_⟩
        · rw [List.map_append, h3.lmap, List.filter_append]; simp [hasL, hl, hw]
        · intro e' he'
          rcases List.mem_append.1 he' with he' | he'
          · obtain ⟨k, hk', h1⟩ := h3.lent e' he'
            exact ⟨k, List.mem_append_left _ hk', h1⟩
          · simp at he'; subst he'
            exact ⟨e, List.mem_append_right _ (.head _), rfl, hl, bytes, hw, rfl⟩

end

end Mochi.Impl.SnapBuild
