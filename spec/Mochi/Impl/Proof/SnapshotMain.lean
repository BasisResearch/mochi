import Mochi.Impl.Proof.SnapshotBuild

/-!
# Snapshot correctness

Assembles the phases of `SnapshotBuild` into `snapshot_correct_of`:
the tree after the snapshot is a path assignment (kept entries at their old
places, made entries under their parents), so the tree flattens
(`TreeK.flatten_complete`) and every live file sits at its workspace path;
every live file's lines are the diff (or full insert) emitted for it.
-/

namespace Mochi.Impl.SnapMain

open Mochi.Tree Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapList Mochi.Impl.SnapTree
  Mochi.Impl.SnapBuild

/-! ## Wanted paths -/

section
variable {W : Workspace}

theorem mem_wantedDirs {p : List String} :
    p ∈ wantedDirs W ↔ ∃ x ∈ W, ∃ k, k ≠ 0 ∧ k < x.1.length ∧ x.1.take k = p := by
  simp only [wantedDirs, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨⟨path, b⟩, hx, k, hk, hp⟩
    split at hp
    · cases hp
    · cases hp; exact ⟨(path, b), hx, k, by assumption, hk, rfl⟩
  · rintro ⟨⟨path, b⟩, hx, k, hk0, hk, rfl⟩
    exact ⟨(path, b), hx, k, hk, by simp [hk0]⟩

theorem mem_wanted {p : List String} {b : Bool} :
    (p, b) ∈ sWanted W ↔ (b = false ∧ p ∈ wantedDirs W) ∨ (b = true ∧ p ∈ W.map (·.1)) := by
  simp only [sWanted, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨q, hq, rfl, rfl⟩ | ⟨⟨q, c⟩, hq, rfl, rfl⟩)
    · exact .inl ⟨rfl, hq⟩
    · exact .inr ⟨rfl, ⟨(q, c), hq, rfl⟩⟩
  · rintro (⟨rfl, hq⟩ | ⟨rfl, ⟨⟨q, c⟩, hq, rfl⟩⟩)
    · exact .inl ⟨p, hq, rfl, rfl⟩
    · exact .inr ⟨(q, c), hq, rfl, rfl⟩

theorem mem_wanted_path {p : List String} :
    p ∈ (sWanted W).map (·.1) ↔ p ∈ wantedDirs W ∨ p ∈ W.map (·.1) := by
  constructor
  · intro h
    obtain ⟨⟨q, b⟩, hq, rfl⟩ := List.mem_map.1 h
    rcases mem_wanted.1 hq with ⟨_, h⟩ | ⟨_, h⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact List.mem_map.2 ⟨(p, false), mem_wanted.2 (.inl ⟨rfl, h⟩), rfl⟩
    · exact List.mem_map.2 ⟨(p, true), mem_wanted.2 (.inr ⟨rfl, h⟩), rfl⟩

variable (hW : W.WF)
include hW

theorem dir_not_file {p : List String} (hp : p ∈ wantedDirs W) : p ∉ W.map (·.1) := by
  obtain ⟨x, hx, k, hk0, hk, rfl⟩ := mem_wantedDirs.1 hp
  intro hm
  obtain ⟨y, hy, hye⟩ := List.mem_map.1 hm
  have := hW.2.2 y hy x hx (hye ▸ List.take_prefix k x.1)
  have hl := congrArg List.length (hye.symm.trans this)
  rw [List.length_take] at hl; omega

theorem wanted_ne_nil {p : List String} (hp : p ∈ (sWanted W).map (·.1)) : p ≠ [] := by
  rcases mem_wanted_path.1 hp with h | h
  · obtain ⟨x, hx, k, hk0, hk, rfl⟩ := mem_wantedDirs.1 h
    intro he
    have := congrArg List.length he
    rw [List.length_take, List.length_nil] at this; omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact (hW.2.1 x hx).1

theorem wanted_nodup : ((sWanted W).map (·.1)).Nodup := by
  have : (sWanted W).map (·.1) = wantedDirs W ++ W.map (·.1) := by
    simp [sWanted, Function.comp_def]
  rw [this]
  exact nodup_append' (nodup_eraseDups _) hW.1 fun x hx => dir_not_file hW hx

omit hW in
theorem wanted_dropLast {p : List String} (hp : p ∈ (sWanted W).map (·.1)) :
    p.dropLast = [] ∨ p.dropLast ∈ wantedDirs W := by
  rcases mem_wanted_path.1 hp with h | h
  · obtain ⟨x, hx, k, hk0, hk, rfl⟩ := mem_wantedDirs.1 h
    rw [List.dropLast_take (Nat.le_of_lt hk)]
    by_cases hk1 : k - 1 = 0
    · left; rw [hk1]; rfl
    · right; exact mem_wantedDirs.2 ⟨x, hx, k - 1, hk1, by omega, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    rw [List.dropLast_eq_take]
    by_cases hk1 : x.1.length - 1 = 0
    · left; rw [hk1]; rfl
    · right; exact mem_wantedDirs.2 ⟨x, hx, x.1.length - 1, hk1, by omega, rfl⟩

end

/-! ## Live entries of the view's tree -/

def liveE (v : View) (f : Tree.Inode) (path : List String) : LiveE :=
  (f, path, decide (Tree.isFileK (Tree.kindOf (sTops v) f) = true),
    if Tree.isFileK (Tree.kindOf (sTops v) f) = true then fileLines v f else none)

theorem flatten_parts {s : TSnap} {t : TL} (h : TreeK.flatten s = some t) :
    rootedAll t = true ∧ distinctPlaces t = true := by
  simp only [TreeK.flatten] at h
  cases hp : placesOf s.ops with
  | none => simp [hp] at h
  | some t' =>
    simp only [hp, Option.bind_some] at h
    split at h
    · next hc => cases h; simpa using hc
    · cases h

section
variable {v : View} {W : Workspace} {t : TL}

theorem mem_sLiveOf {e : LiveE} :
    e ∈ sLiveOf v t ↔ ∃ l, (e.1, l) ∈ t ∧ pathOf t (t.length + 1) (.inode e.1) = some e.2.1 ∧
      e = liveE v e.1 e.2.1 := by
  simp only [sLiveOf, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨f, l⟩, hf, ps, hps, rfl⟩
    exact ⟨l, hf, hps, rfl⟩
  · rintro ⟨l, hf, hps, he⟩
    exact ⟨(e.1, l), hf, e.2.1, hps, he.symm⟩

theorem sLiveOf_keys_nodup (hn : (t.map (·.1)).Nodup) : ((sLiveOf v t).map (·.1)).Nodup := by
  have hp : (t.map (·.1)).Pairwise (· ≠ ·) := hn
  rw [List.pairwise_map] at hp
  show ((sLiveOf v t).map (·.1)).Pairwise (· ≠ ·)
  rw [List.pairwise_map, sLiveOf, List.pairwise_filterMap]
  refine hp.imp fun {a a'} hne b hb b' hb' => ?_
  simp only [Option.map_eq_some_iff] at hb hb'
  obtain ⟨_, _, rfl⟩ := hb
  obtain ⟨_, _, rfl⟩ := hb'
  exact hne

theorem sLiveOf_complete (hn : (t.map (·.1)).Nodup) (hr : rootedAll t = true) {f : Tree.Inode} {l : Loc}
    (hf : (f, l) ∈ t) : ∃ e ∈ sLiveOf v t, e.1 = f := by
  obtain ⟨ps, hps⟩ := rootedAll_pathOf hn hr _ hf
  exact ⟨liveE v f ps, mem_sLiveOf.2 ⟨l, hf, hps, rfl⟩, rfl⟩

theorem mem_sKept {e : LiveE} : e ∈ sKept v W ↔ e ∈ sLive v ∧ sKeep v W e = true := by
  simp [sKept]

theorem sKept_keys_sub : ((sKept v W).map (·.1)).Sublist ((sLive v).map (·.1)) :=
  (List.filter_sublist).map _

theorem sLive_none (h : TreeK.flatten ⟨sTops v⟩ = none) : sLive v = [] := by
  simp [sLive, h]

theorem sLive_some (h : TreeK.flatten ⟨sTops v⟩ = some t) : sLive v = sLiveOf v t := by
  simp [sLive, h]

theorem sGone_some (h : TreeK.flatten ⟨sTops v⟩ = some t) :
    sGone v W = ((sLive v).filter (!sKeep v W ·)).map (·.1) := by
  simp [sGone, h]

theorem sGone_none (h : TreeK.flatten ⟨sTops v⟩ = none) :
    sGone v W = (Tree.support (sTops v)).filter fun f => (aliveTargets' (sTops v) f).any Option.isSome := by
  simp [sGone, h]

/-- The view's tree, or nothing. -/
def oldT (v : View) : TL := (TreeK.flatten ⟨sTops v⟩).getD []

theorem sLive_keys_nodup : ((sLive v).map (·.1)).Nodup := by
  cases h : TreeK.flatten ⟨sTops v⟩ with
  | none => rw [sLive_none h]; exact List.nodup_nil
  | some t => rw [sLive_some h]; exact sLiveOf_keys_nodup (flatten_sound h).2

theorem sKept_keys_nodup : ((sKept v W).map (·.1)).Nodup :=
  sLive_keys_nodup.sublist sKept_keys_sub

theorem sGone_nodup : (sGone v W).Nodup := by
  cases h : TreeK.flatten ⟨sTops v⟩ with
  | none => rw [sGone_none h]; exact nodup_filter _ (support_nodup _)
  | some t =>
    rw [sGone_some h]
    exact sLive_keys_nodup.sublist ((List.filter_sublist).map _)

/-- Every live entry is an alive place of the view's tree. -/
theorem sLive_alive {e : LiveE} (he : e ∈ sLive v) :
    ∃ t, TreeK.flatten ⟨sTops v⟩ = some t ∧ ∃ l, (e.1, l) ∈ t ∧ Alive (sTops v) e.1 (some l) ∧
      pathOf t (t.length + 1) (.inode e.1) = some e.2.1 ∧ e = liveE v e.1 e.2.1 := by
  cases h : TreeK.flatten ⟨sTops v⟩ with
  | none => rw [sLive_none h] at he; exact absurd he List.not_mem_nil
  | some t =>
    rw [sLive_some h] at he
    obtain ⟨l, hl, hp, hee⟩ := mem_sLiveOf.1 he
    have hd := (flatten_sound h)
    refine ⟨t, rfl, l, hl, ?_, hp, hee⟩
    exact (hd.1.2.2.1 e.1 l).1 (lookup_of_mem hd.2 hl)

theorem alive_lt {next : Nat} (hv : v.OK next) {f : Tree.Inode} {x : Option Loc}
    (h : Alive (sTops v) f x) : f < next := by
  obtain ⟨o, ho, hi, _, _⟩ := alive_iff.1 h
  exact hi ▸ (hv.tree_ids o ho).2.1

theorem sLive_lt {next : Nat} (hv : v.OK next) {e : LiveE} (he : e ∈ sLive v) : e.1 < next := by
  obtain ⟨_, _, _, _, ha, _⟩ := sLive_alive he
  exact alive_lt hv ha

theorem mem_sGone {f : Tree.Inode} :
    f ∈ sGone v W ↔ (∃ e ∈ sLive v, sKeep v W e = false ∧ e.1 = f) ∨
      (TreeK.flatten ⟨sTops v⟩ = none ∧ ∃ l, Alive (sTops v) f (some l)) := by
  cases h : TreeK.flatten ⟨sTops v⟩ with
  | none =>
    rw [sGone_none h, sLive_none h]
    simp only [List.mem_filter, mem_support, aliveTargets'_any, List.not_mem_nil, false_and,
      exists_const, false_or, true_and]
    constructor
    · exact fun h => h.2
    · rintro ⟨l, hl⟩
      obtain ⟨o, ho, hi, _, _⟩ := alive_iff.1 hl
      exact ⟨⟨o, ho, hi⟩, l, hl⟩
  | some t =>
    rw [sGone_some h]
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', reduceCtorEq, false_and, or_false]
    exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, h2, h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨a, ⟨h1, h2⟩, h3⟩⟩

theorem sGone_lt {next : Nat} (hv : v.OK next) {f : Tree.Inode} (hf : f ∈ sGone v W) : f < next := by
  rcases mem_sGone.1 hf with ⟨e, he, _, rfl⟩ | ⟨_, l, hl⟩
  · exact sLive_lt hv he
  · exact alive_lt hv hl

end

/-! ## Paths to make -/

section
variable {v : View} {W : Workspace}

def keptI (v : View) (W : Workspace) : List (List String × Nat) := (sKept v W).map fun e => (e.2.1, e.1)

theorem mem_toMake {p : List String} :
    p ∈ sToMake v W ↔ p ∈ (sWanted W).map (·.1) ∧ ¬ ∃ e ∈ sKept v W, e.2.1 = p := by
  rw [sToMake, (List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro h ⟨e, he, hee⟩
    exact h e he (by simp [hee])
  · intro h e he hb
    exact h ⟨e, he, by simpa using hb⟩

theorem toMake_nodup (hW : W.WF) : (sToMake v W).Nodup := by
  rw [sToMake, (List.mergeSort_perm _ _).nodup_iff]
  exact nodup_filter _ (wanted_nodup hW)

theorem toMake_sorted : (sToMake v W).Pairwise (fun p q => p.length ≤ q.length) := by
  have := List.pairwise_mergeSort (le := fun p q : List String => decide (p.length ≤ q.length))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega)
    (((sWanted W).map (·.1)).filter (fun p => !((sKept v W).any (·.2.1 == p))))
  unfold sToMake; simpa using this

theorem toMake_closed (hW : W.WF) : ∀ pre p post, sToMake v W = pre ++ p :: post →
    p.dropLast = [] ∨ p.dropLast ∈ (keptI v W).map (·.1) ∨ p.dropLast ∈ pre := by
  intro pre p post hM
  have hp : p ∈ sToMake v W := hM ▸ List.mem_append_right _ (.head _)
  have hpw := (mem_toMake.1 hp).1
  have hne := wanted_ne_nil hW hpw
  rcases wanted_dropLast hpw with h | h
  · exact .inl h
  · right
    by_cases hk : ∃ e ∈ sKept v W, e.2.1 = p.dropLast
    · obtain ⟨e, he, hee⟩ := hk
      exact .inl (List.mem_map.2 ⟨(e.2.1, e.1), List.mem_map.2 ⟨e, he, rfl⟩, by simp [hee]⟩)
    · right
      have hm : p.dropLast ∈ sToMake v W := mem_toMake.2 ⟨mem_wanted_path.2 (.inl h), hk⟩
      have hs := toMake_sorted (v := v) (W := W)
      rw [hM] at hm hs
      have hlt : p.dropLast.length < p.length := by
        rw [List.length_dropLast]
        have : p.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.1 h0)
        omega
      rcases List.mem_append.1 hm with hm | hm
      · exact hm
      · exfalso
        rw [List.pairwise_append] at hs
        rcases List.mem_cons.1 hm with he | hm
        · rw [he] at hlt; omega
        · have := (List.pairwise_cons.1 hs.2.1).1 _ hm
          omega

end

/-! ## Running the phases -/

section
variable {v : View} {next : Nat} {W : Workspace}

theorem kept_valid {next : Nat} (hv : v.OK next) :
    ∀ e ∈ sKept v W, ∀ old, e.2.2.2 = some old → Lines.SpecDenotes (VOf v e.1) (old.map (·.1)) := by
  intro e he old hold
  obtain ⟨_, _, _, _, _, _, hee⟩ := sLive_alive (mem_sKept.1 he).1
  rw [hee] at hold
  simp only [liveE] at hold
  split at hold
  · exact (fileLines_spec hv hold).1
  · cases hold

theorem phases (hd : DiffCorrect) (hv : v.OK next) (hW : W.WF) :
    ∃ R MX L2 Lk, BInv v next (sB3 v W next) (R ++ MX.map (·.2)) (L2 ++ Lk) ∧
      R.map (·.raw) = (sGone v W).map .rm ∧ P2 W (keptI v W) (sB2 v W next) MX L2 ∧
      MX.map (·.1) = sToMake v W ∧ P3 W (sKept v W) Lk := by
  obtain ⟨R, h1, hR, hin⟩ := phase1 (sGone v W) _ _ _ (binv_b0 (v := v) (next := next) W)
  have h1' : BInv v next (sB1 v W next) (R ++ ([] : List (List String × Tree.Op)).map (·.2)) [] := by
    simp only [List.map_nil, List.append_nil]; exact h1
  have hp2 : P2 W (keptI v W) (sB1 v W next) [] [] :=
    ⟨by rw [sB1, hin]; simp [sB0, keptI, MXI], fun _ h => absurd h List.not_mem_nil, rfl,
      fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨MX, L2, h2, hP2, hM⟩ := phase2 hd hv W (keptI v W) (sToMake v W) (toMake_closed hW)
    (sToMake v W) _ R [] [] (by simp) h1' hp2
  have h2' : BInv v next (sB2 v W next) (R ++ MX.map (·.2)) (L2 ++ []) := by
    simp only [List.append_nil]; exact h2
  obtain ⟨Lk, h3, hP3⟩ := phase3 hd hv W (sKept v W) (kept_valid hv) (sKept v W) [] _ _ L2 []
    (by simp) h2' ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  exact ⟨R, MX, L2, Lk, h3, hR, hP2, hM, hP3⟩

end

/-! ## The tree after the snapshot -/

theorem rm_inodes : ∀ (R : List Tree.Op) (gone : List Tree.Inode), R.map (·.raw) = gone.map .rm →
    R.map (·.inode) = gone ∧ ∀ q ∈ R, q.effect = none
  | [], [], _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | q :: R, f :: gone, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨ih1, ih2⟩ := rm_inodes R gone h.2
    refine ⟨?_, fun q' hq' => ?_⟩
    · simp only [List.map_cons, ih1, List.cons.injEq, and_true]
      simp [Tree.Op.inode, h.1]
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · simp [Tree.Op.effect, h.1]
      · exact ih2 q' hq'

/-- What the tree phases give, in the shape the tree argument needs. -/
structure TreeOps (v : View) (next : Nat) (W : Workspace) (R : List Tree.Op)
    (MX : List (List String × Tree.Op)) : Prop where
  ids : ∀ q ∈ R ++ MX.map (·.2), next ≤ q.id
  ids_nodup : ((R ++ MX.map (·.2)).map (·.id)).Nodup
  past : ∀ q ∈ R ++ MX.map (·.2), ∀ i ∈ q.past, i ∈ (sTops v).map (·.id) ∨ i < q.id
  saw : ∀ q ∈ R ++ MX.map (·.2), ∀ o ∈ sTops v, o.id ∈ q.past
  rm : R.map (·.raw) = (sGone v W).map .rm
  shape : ∀ x ∈ MX, ∃ par, x.2.raw = .mk par (x.1.getLast?.getD "") (mkKind W x.1) ∧
    ParOK (keptI v W ++ MXI MX) par x.1
  paths : MX.map (·.1) = sToMake v W

section
variable {v : View} {next : Nat} {W : Workspace} (hv : v.OK next) {R : List Tree.Op}
  {MX : List (List String × Tree.Op)} (hT : TreeOps v next W R MX)
include hv hT

omit hv in
theorem TreeOps.mk_inode {x : List String × Tree.Op} (hx : x ∈ MX) :
    x.2.inode = x.2.id ∧ ∃ par, x.2.effect = some (par, x.1.getLast?.getD "") ∧
      ParOK (keptI v W ++ MXI MX) par x.1 := by
  obtain ⟨par, h1, h2⟩ := hT.shape x hx
  exact ⟨by simp [Tree.Op.inode, h1], par, by simp [Tree.Op.effect, h1], h2⟩

theorem TreeOps.inode_nodup : ((R ++ MX.map (·.2)).map (·.inode)).Nodup := by
  have hR := rm_inodes R _ hT.rm
  have hMX : (MX.map (·.2)).map (·.inode) = (MX.map (·.2)).map (·.id) := by
    simp only [List.map_map]
    exact List.map_congr_left fun x hx => (hT.mk_inode hx).1
  rw [List.map_append, hR.1, hMX]
  have hn := hT.ids_nodup
  rw [List.map_append] at hn
  refine nodup_append' sGone_nodup (List.nodup_append.1 hn).2.1 fun f hf hf' => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hf'
  have h1 := hT.ids q (List.mem_append_right _ hq)
  have h2 := sGone_lt hv hf
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1)

theorem TreeOps.uniq {q q' : Tree.Op} (hq : q ∈ R ++ MX.map (·.2)) (hq' : q' ∈ R ++ MX.map (·.2))
    (he : q'.inode = q.inode) : q' = q :=
  nodup_map_inj (hT.inode_nodup hv) hq' hq he

theorem TreeOps.self {q : Tree.Op} (hq : q ∈ R ++ MX.map (·.2)) : Tree.hb q q = false := by
  simp only [Tree.hb, List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
  intro i hi hiq
  subst hiq
  rcases hT.past q hq _ hi with h | h
  · obtain ⟨o, ho, hoe⟩ := List.mem_map.1 h
    have h1 := (hv.tree_ids o ho).1
    have h2 := hT.ids q hq
    rw [hoe] at h1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)
  · exact Nat.lt_irrefl _ h

omit hv in
theorem TreeOps.saw_hb {q : Tree.Op} (hq : q ∈ R ++ MX.map (·.2)) : ∀ o ∈ sTops v, Tree.hb o q = true := by
  intro o ho
  simp only [Tree.hb, List.contains_iff_mem]
  exact hT.saw q hq o ho

omit hv in
theorem TreeOps.mem_inodes {f : Tree.Inode} :
    f ∈ (R ++ MX.map (·.2)).map (·.inode) ↔ f ∈ sGone v W ∨ ∃ x ∈ MX, x.2.id = f := by
  rw [List.map_append, List.mem_append, (rm_inodes R _ hT.rm).1]
  refine or_congr_right ⟨fun h => ?_, fun ⟨x, hx, hxe⟩ => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact ⟨x, hx, (hT.mk_inode hx).1.symm⟩
  · exact List.mem_map.2 ⟨x.2, List.mem_map_of_mem hx, by rw [(hT.mk_inode hx).1, hxe]⟩

theorem TreeOps.alive_gone {f : Tree.Inode} (hf : f ∈ sGone v W) (l : Loc) :
    ¬ Alive (sTops v ++ (R ++ MX.map (·.2))) f (some l) := by
  intro h
  have hR := rm_inodes R _ hT.rm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hR.1 ▸ hf : f ∈ R.map (·.inode))
  have hq' : q ∈ R ++ MX.map (·.2) := List.mem_append_left _ hq
  have := alive_append_touched hq' (hT.saw_hb hq') (fun q' h1 h2 => hT.uniq hv hq' h1 h2) h
  rw [hR.2 q hq] at this; cases this

theorem TreeOps.alive_made {x : List String × Tree.Op} (hx : x ∈ MX) {y : Option Loc} :
    Alive (sTops v ++ (R ++ MX.map (·.2))) x.2.id y ↔ y = x.2.effect := by
  have hq' : x.2 ∈ R ++ MX.map (·.2) := List.mem_append_right _ (List.mem_map_of_mem hx)
  have hi := (hT.mk_inode hx).1
  constructor
  · intro h
    rw [← hi] at h
    exact alive_append_touched hq' (hT.saw_hb hq') (fun q' h1 h2 => hT.uniq hv hq' h1 h2) h
  · rintro rfl
    rw [← hi]
    refine alive_append_mk hq' (fun q' h1 h2 => hT.uniq hv hq' h1 h2) (hT.self hv hq') fun o ho he => ?_
    have h1 := (hv.tree_ids o ho).2.1
    have h2 := hT.ids _ hq'
    rw [hi] at he
    rw [he] at h1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

omit hv in
theorem TreeOps.alive_other {f : Tree.Inode} (hf : f ∉ sGone v W) (hf' : ∀ x ∈ MX, x.2.id ≠ f)
    {y : Option Loc} : Alive (sTops v ++ (R ++ MX.map (·.2))) f y ↔ Alive (sTops v) f y := by
  refine alive_append_untouched fun q hq he => ?_
  have : f ∈ (R ++ MX.map (·.2)).map (·.inode) := List.mem_map.2 ⟨q, hq, he⟩
  rcases (hT.mem_inodes).1 this with h | ⟨x, hx, hxe⟩
  · exact hf h
  · exact hf' x hx hxe

end

/-! ## The path assignment after the snapshot -/

def keptEnts (v : View) (W : Workspace) : List Ent :=
  (sKept v W).map fun e => (e.1, ((oldT v).lookup e.1).getD (.root, ""), e.2.1)

def madeEnts (MX : List (List String × Tree.Op)) : List Ent :=
  MX.map fun x => (x.2.id, x.2.effect.getD (.root, ""), x.1)

theorem sKeep_iff {v : View} {W : Workspace} {e : LiveE} :
    sKeep v W e = true ↔ (e.2.1, e.2.2.1) ∈ sWanted W ∧ (e.2.2.1 = true → e.2.2.2.isSome = true) ∧
      ∀ e' ∈ sLive v, e'.2.1 <+: e.2.1 → e'.2.1 ≠ e.2.1 → e'.2.2.1 = false := by
  simp only [sKeep, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ne_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun hf => ?_, fun e' he' hp hne => ?_⟩
    · rcases h2 with h2 | h2
      · rw [hf] at h2; cases h2
      · exact h2
    · rcases h3 e' he' with h | h
      · simp [hp, hne] at h
      · exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, fun e' he' => ?_⟩
    · cases hf : e.2.2.1
      · exact .inl rfl
      · exact .inr (h2 hf)
    · by_cases hp : e'.2.1 <+: e.2.1
      · by_cases hne : e'.2.1 = e.2.1
        · left; simp [hne]
        · exact .inr (h3 e' he' hp hne)
      · left; simp [hp]

theorem eq_dropLast_append {p : List String} (h : p ≠ []) : p = p.dropLast ++ [p.getLast?.getD ""] := by
  rw [List.getLast?_eq_some_getLast h, Option.getD_some, List.dropLast_concat_getLast h]

section
variable {v : View} {next : Nat} {W : Workspace} (hv : v.OK next) (hW : W.WF) {R : List Tree.Op}
  {MX : List (List String × Tree.Op)} (hT : TreeOps v next W R MX)

theorem kept_info {e : LiveE} (he : e ∈ sKept v W) :
    ∃ t, TreeK.flatten ⟨sTops v⟩ = some t ∧ ∃ l, t.lookup e.1 = some l ∧ (oldT v).lookup e.1 = some l ∧
      Alive (sTops v) e.1 (some l) ∧ pathOf t (t.length + 1) (.inode e.1) = some e.2.1 ∧
      e = liveE v e.1 e.2.1 := by
  obtain ⟨t, ht, l, hl, ha, hp, hee⟩ := sLive_alive (mem_sKept.1 he).1
  have hlk := lookup_of_mem (flatten_sound ht).2 hl
  exact ⟨t, ht, l, hlk, by simp [oldT, ht, hlk], ha, hp, hee⟩

include hv hW hT

theorem ents_assign : PathAssign (keptEnts v W ++ madeEnts MX) := by
  have hmx_nodup : (MX.map (·.2.id)).Nodup := by
    have := hT.ids_nodup
    rw [List.map_append] at this
    simpa [Function.comp_def] using (List.nodup_append.1 this).2.1
  have hmx_ge : ∀ x ∈ MX, next ≤ x.2.id := fun x hx =>
    hT.ids x.2 (List.mem_append_right _ (List.mem_map_of_mem hx))
  have hmx_paths : (MX.map (·.1)).Nodup := by rw [hT.paths]; exact toMake_nodup hW
  refine ⟨?_, ?_, ?_⟩
  · have : (keptEnts v W ++ madeEnts MX).map (·.1) = (sKept v W).map (·.1) ++ MX.map (·.2.id) := by
      simp [keptEnts, madeEnts, Function.comp_def]
    rw [this]
    refine nodup_append' sKept_keys_nodup hmx_nodup fun f hf hf' => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hf'
    have h1 := sLive_lt hv (mem_sKept.1 he).1
    have h2 := hmx_ge x hx
    have hxe' : x.2.id = e.1 := hxe
    rw [hxe'] at h2
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)
  · have : (keptEnts v W ++ madeEnts MX).map (·.2.2) = (sKept v W).map (·.2.1) ++ MX.map (·.1) := by
      simp [keptEnts, madeEnts, Function.comp_def]
    rw [this]
    refine nodup_append' ?_ hmx_paths fun p hp hp' => ?_
    · refine nodup_map_of_inj (nodup_of_map sKept_keys_nodup) fun e he e' he' hee => ?_
      obtain ⟨t, ht, _, _, _, _, hp1, _⟩ := kept_info he
      obtain ⟨t', ht', _, _, _, _, hp2, _⟩ := kept_info he'
      rw [ht] at ht'; cases ht'
      have hd := flatten_sound ht
      have hi := pathOf_inj hd.2 (flatten_parts ht).2 hp1 (hee ▸ hp2)
      exact nodup_map_inj sKept_keys_nodup he he' hi
    · rw [hT.paths] at hp'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact (mem_toMake.1 hp').2 ⟨e, he, rfl⟩
  · intro ent hent
    rcases List.mem_append.1 hent with hk | hm
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
      obtain ⟨t, ht, l, hlk, hlo, _, hp, _⟩ := kept_info he
      rw [hlo]
      obtain ⟨par, nm, pps, hl', hpp, hps⟩ := pathOf_inode_succ.1 hp
      rw [hlk] at hl'; cases hl'
      refine ⟨pps, ?_, hps⟩
      cases par with
      | root => rw [pathOf_root] at hpp; cases hpp; rfl
      | inode d =>
        simp only [PPath]
        obtain ⟨ld, hld⟩ := pathOf_lookup hpp
        have hd := flatten_sound ht
        obtain ⟨ed, hed, hede⟩ := sLiveOf_complete (v := v) hd.2 (flatten_parts ht).1 (mem_of_lookup hld)
        obtain ⟨_, _, hpd, hedd⟩ := mem_sLiveOf.1 hed
        rw [hede] at hpd
        have hpe : ed.2.1 = pps := pathOf_unique hpd (pathOf_succ hpp)
        have hed' : ed ∈ sLive v := by rw [sLive_some ht]; exact hed
        have hk := sKeep_iff.1 (mem_sKept.1 he).2
        have hpre : pps <+: e.2.1 := hps ▸ List.prefix_append _ _
        have hne : pps ≠ e.2.1 := by
          intro h; have := congrArg List.length h; rw [hps] at this; simp at this
        have hfile : ed.2.2.1 = false := hk.2.2 ed hed' (hpe ▸ hpre) (hpe ▸ hne)
        have hkeep : sKeep v W ed = true := by
          refine sKeep_iff.2 ⟨?_, fun h => (by rw [hfile] at h; cases h), fun e' he' h1 h2 => ?_⟩
          · rw [hfile, hpe]
            have hw : e.2.1 ∈ (sWanted W).map (·.1) := List.mem_map.2 ⟨_, hk.1, rfl⟩
            have hdl : e.2.1.dropLast = pps := by rw [hps]; simp
            rcases wanted_dropLast hw with h | h
            · rw [hdl] at h; exact absurd h (pathOf_ne_nil hpp)
            · rw [hdl] at h; exact mem_wanted.2 (.inl ⟨rfl, h⟩)
          · rw [hpe] at h1 h2
            refine hk.2.2 e' he' (h1.trans hpre) fun h3 => ?_
            have := h1.length_le
            rw [h3, hps] at this; simp at this; omega
        refine ⟨((oldT v).lookup ed.1).getD (.root, ""),
          List.mem_append_left _ (List.mem_map.2 ⟨ed, mem_sKept.2 ⟨hed', hkeep⟩, ?_⟩)⟩
        rw [hpe, hede]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, par, heff, hpar⟩ := hT.mk_inode hx
      simp only [heff, Option.getD_some]
      have hne : x.1 ≠ [] := by
        have : x.1 ∈ sToMake v W := hT.paths ▸ List.mem_map_of_mem hx
        exact wanted_ne_nil hW (mem_toMake.1 this).1
      refine ⟨x.1.dropLast, ?_, eq_dropLast_append hne⟩
      rcases hpar with ⟨rfl, h⟩ | ⟨d, rfl, hm⟩
      · exact h
      · rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
          simp only [Prod.mk.injEq] at hee
          exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨e, he, by rw [hee.1, hee.2]⟩)⟩
        · obtain ⟨x', hx', hxe⟩ := List.mem_map.1 hm
          simp only [Prod.mk.injEq] at hxe
          exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x', hx', by rw [hxe.1, hxe.2]⟩)⟩

end

section
variable {v : View} {next : Nat} {W : Workspace} (hv : v.OK next) (hW : W.WF) {R : List Tree.Op}
  {MX : List (List String × Tree.Op)} (hT : TreeOps v next W R MX)
include hv hT

omit hv hT in
theorem kept_not_gone {e : LiveE} (he : e ∈ sKept v W) : e.1 ∉ sGone v W := by
  intro hg
  rcases mem_sGone.1 hg with ⟨e', he', hk, hee⟩ | ⟨hn, _⟩
  · have := nodup_map_inj sLive_keys_nodup he' (mem_sKept.1 he).1 hee
    subst this
    rw [(mem_sKept.1 he).2] at hk; cases hk
  · obtain ⟨t, ht, _⟩ := kept_info he
    rw [hn] at ht; cases ht

theorem kept_not_made {e : LiveE} (he : e ∈ sKept v W) : ∀ x ∈ MX, x.2.id ≠ e.1 := by
  intro x hx hxe
  have h1 := sLive_lt hv (mem_sKept.1 he).1
  have h2 := hT.ids x.2 (List.mem_append_right _ (List.mem_map_of_mem hx))
  rw [hxe] at h2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

theorem ents_alive (f : Tree.Inode) (l : Loc) :
    Alive (sTops v ++ (R ++ MX.map (·.2))) f (some l) ↔ ∃ ps, (f, l, ps) ∈ keptEnts v W ++ madeEnts MX := by
  constructor
  · intro h
    by_cases hg : f ∈ sGone v W
    · exact absurd h (hT.alive_gone hv hg l)
    by_cases hm : ∃ x ∈ MX, x.2.id = f
    · obtain ⟨x, hx, rfl⟩ := hm
      have := (hT.alive_made hv hx).1 h
      refine ⟨x.1, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, ?_⟩)⟩
      rw [← this]; rfl
    have hold := (hT.alive_other hg fun x hx he => hm ⟨x, hx, he⟩).1 h
    cases ht : TreeK.flatten ⟨sTops v⟩ with
    | none => exact absurd (mem_sGone.2 (.inr ⟨ht, l, hold⟩)) hg
    | some t =>
      have hd := flatten_sound ht
      have hlk : t.lookup f = some l := (hd.1.2.2.1 f l).2 hold
      obtain ⟨e, he, hef⟩ := sLiveOf_complete (v := v) hd.2 (flatten_parts ht).1 (mem_of_lookup hlk)
      have he' : e ∈ sLive v := by rw [sLive_some ht]; exact he
      have hk : sKeep v W e = true := by
        cases hk : sKeep v W e
        · exact absurd (mem_sGone.2 (.inl ⟨e, he', hk, hef⟩)) hg
        · rfl
      refine ⟨e.2.1, List.mem_append_left _ (List.mem_map.2 ⟨e, mem_sKept.2 ⟨he', hk⟩, ?_⟩)⟩
      rw [hef]; simp [oldT, ht, hlk]
  · rintro ⟨ps, hm⟩
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at hee
      obtain ⟨rfl, rfl, rfl⟩ := hee
      obtain ⟨t, ht, l0, _, hlo, ha, _⟩ := kept_info he
      rw [hlo, Option.getD_some]
      exact (hT.alive_other (kept_not_gone he) (kept_not_made hv hT he)).2 ha
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl, rfl⟩ := hxe
      obtain ⟨_, par, heff, _⟩ := hT.mk_inode hx
      refine (hT.alive_made hv hx).2 ?_
      rw [heff]; rfl

theorem ents_zombie (f : Tree.Inode) (l : Loc) :
    Alive (sTops v ++ (R ++ MX.map (·.2))) f none → ¬ Alive (sTops v ++ (R ++ MX.map (·.2))) f (some l) := by
  intro h0 h1
  by_cases hg : f ∈ sGone v W
  · exact hT.alive_gone hv hg l h1
  by_cases hm : ∃ x ∈ MX, x.2.id = f
  · obtain ⟨x, hx, rfl⟩ := hm
    have e0 := (hT.alive_made hv hx).1 h0
    have e1 := (hT.alive_made hv hx).1 h1
    rw [← e0] at e1; cases e1
  have ho : ∀ y, _ ↔ _ := fun y => hT.alive_other hg (y := y) fun x hx he => hm ⟨x, hx, he⟩
  cases ht : TreeK.flatten ⟨sTops v⟩ with
  | none => exact hg (mem_sGone.2 (.inr ⟨ht, l, (ho _).1 h1⟩))
  | some t => exact (flatten_sound ht).1.1 f l ((ho _).1 h0) ((ho _).1 h1)

include hW in
theorem tree_denotes :
    TreeDenotes (sTops v ++ (R ++ MX.map (·.2))) (ofList (entsTree (keptEnts v W ++ madeEnts MX))) :=
  treeDenotes_of_assign (ents_assign hv hW hT) (ents_zombie hv hT) (ents_alive hv hT)

end

/-! ## Lines after the snapshot -/

theorem lsnap_apply_fresh : ∀ (l : List Lines.Op) (s : LSnap), l.Nodup → (∀ o ∈ l, o ∉ s.ops) →
    (LSnap.apply l s).ops = s.ops ++ l
  | [], s, _, _ => by simp [LSnap.apply]
  | o :: l, s, hn, hf => by
    have ho : s.ops.contains o = false := by
      simpa using hf o (.head _)
    have hstep : (LSnap.step o s).ops = s.ops ++ [o] := by
      unfold LSnap.step; split <;> rfl
    show (LSnap.apply l (if s.ops.contains o then s else LSnap.step o s)).ops = _
    rw [ho, ite_eq_right Bool.false_ne_true]
    rw [List.nodup_cons] at hn
    rw [lsnap_apply_fresh l _ hn.2 fun o' ho' => ?_, hstep]
    · simp
    · rw [hstep, List.mem_append, List.mem_singleton]
      rintro (h | rfl)
      · exact hf o' (.tail _ ho') h
      · exact hn.1 ho'

theorem tsnap_apply_fresh : ∀ (l : List Tree.Op) (s : TSnap), l.Nodup → (∀ o ∈ l, o ∉ s.ops) →
    (TSnap.apply l s).ops = s.ops ++ l
  | [], s, _, _ => by simp [TSnap.apply]
  | o :: l, s, hn, hf => by
    have ho : s.ops.contains o = false := by
      simpa using hf o (.head _)
    show (TSnap.apply l (if s.ops.contains o then s else ⟨s.ops ++ [o]⟩)).ops = _
    rw [ho, ite_eq_right Bool.false_ne_true]
    rw [List.nodup_cons] at hn
    rw [tsnap_apply_fresh l _ hn.2 fun o' ho' => ?_]
    · simp
    · show o' ∉ s.ops ++ [o]
      rw [List.mem_append, List.mem_singleton]
      rintro (h | rfl)
      · exact hf o' (.tail _ ho') h
      · exact hn.1 ho'

theorem flatMap_single {β} (g : LEnt → List β) : ∀ {L : List LEnt}, (L.map (·.1)).Nodup →
    ∀ {e : LEnt}, e ∈ L → L.flatMap (fun e' => if fileKey e'.1 = fileKey e.1 then g e' else []) = g e
  | [], _, _, he => absurd he List.not_mem_nil
  | e' :: L, hn, e, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 he with rfl | he
    · rw [ite_eq_left rfl]
      have : L.flatMap (fun e'' => if fileKey e''.1 = fileKey e.1 then g e'' else []) = [] := by
        refine List.flatMap_eq_nil_iff.2 fun e'' he'' => ?_
        rw [ite_eq_right]
        intro hk
        exact hn.1 (fileKey_inj hk ▸ List.mem_map_of_mem he'')
      rw [this, List.append_nil]
    · have hne : fileKey e'.1 ≠ fileKey e.1 := fun hk =>
        hn.1 (fileKey_inj hk ▸ List.mem_map_of_mem he)
      rw [ite_eq_right hne, List.nil_append]
      exact flatMap_single g hn.2 he

/-- The view after applying edits. -/
def applyEdits (v : View) (es : List (Edit repoRegistry)) (texts : List (Nat × Bytes)) : View :=
  ⟨fun p => RC.apply p (editsAt es p) (v.get p), texts ++ v.texts⟩

section
variable {v : View} {next : Nat} (hd : DiffCorrect) (hv : v.OK next)
include hd hv

theorem file_content {b : Build} {TN : List Tree.Op} {L : List LEnt} (h : BInv v next b TN L)
    (hnd : (L.map (·.1)).Nodup) {e : LEnt} (he : e ∈ L)
    (htx : ∀ p ∈ e.2.2.1, v.texts.lookup p.1 = some p.2) :
    ∃ ls, fileLines (applyEdits v b.edits b.texts) e.1 = some ls ∧ ls.map (·.2) = e.2.2.2 := by
  have hval := h.valid e he
  have hb := chain_bounds hd hv h.chain (Nat.le_refl _) h.valid
  have hn0 := (hb.2 e he).1
  have hf := diff_facts hd hv hval hn0
  obtain ⟨hH, _, hids, hnodup, _, d', hden, hmap⟩ := hf
  have hops : editsAt b.edits (fileKey e.1) = (D v e).1 := by
    show editsAt b.edits ("f" :: [toString e.1]) = _
    rw [h.lines]
    exact flatMap_single (fun e' => (D v e').1) hnd he
  have hget : ((applyEdits v b.edits b.texts).get (fileKey e.1)).asLines =
      LSnap.apply (D v e).1 (v.get (fileKey e.1)).asLines := by
    show (RC.apply ("f" :: [toString e.1]) (editsAt b.edits (fileKey e.1)) _).asLines = _
    rw [hops]; rfl
  have hfresh : ∀ o ∈ (D v e).1, o ∉ (v.get (fileKey e.1)).asLines.ops := by
    intro o ho ho'
    have h1 := hv.line_ids _ o ho'
    have h2 := (hids o ho).1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans hn0 h2))
  have happ : (LSnap.apply (D v e).1 (v.get (fileKey e.1)).asLines).ops = VOf v e.1 ++ (D v e).1 :=
    lsnap_apply_fresh _ _ (nodup_of_map hnodup) hfresh
  have hinv := LSnap.inv_apply (D v e).1 (hv.inv (fileKey e.1))
  have hfl : flatten (LSnap.apply (D v e).1 (v.get (fileKey e.1)).asLines) = some d' := by
    refine (flatten_spec hinv (happ ▸ hH) d').2 ?_
    rw [happ]; exact hden
  have htexts := chain_texts hd hv h.chain (Nat.le_refl _) h.valid
  have hlk : ∀ x ∈ d', ((b.texts ++ v.texts).lookup x) = (((D v e).2.1 ++ e.2.2.1).lookup x) := by
    intro x hx
    obtain ⟨y, hy⟩ := mapM_some_mem hmap x hx
    by_cases hk : ∃ p ∈ (D v e).2.1, p.1 = x
    · obtain ⟨p, hp, rfl⟩ := hk
      have h1 := htexts.2 e he p hp
      rw [← h.texts] at h1
      obtain ⟨z, hz⟩ : ∃ z, (D v e).2.1.lookup p.1 = some z :=
        Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨p, hp, by simp⟩)
      rw [lookup_append_left (h1.trans hz), lookup_append_left hz]
    · have hk' : ∀ p ∈ (D v e).2.1, p.1 ≠ x := fun p hp hpe => hk ⟨p, hp, hpe⟩
      rw [lookup_append_right hk'] at hy ⊢
      have hxo := mem_of_lookup hy
      obtain ⟨o, ho, hoe⟩ := specDenotes_mem hval (List.mem_map.2 ⟨_, hxo, rfl⟩)
      have hxlt : x < next := by
        have := hv.line_ids _ o ho
        rw [hoe] at this; exact this
      have hnone : b.texts.lookup x = none := by
        refine lookup_none fun p hp hpe => ?_
        rw [h.texts] at hp
        have := (htexts.1 p hp).1
        rw [hpe] at this
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hxlt this)
      rw [List.lookup_append, hnone, Option.none_or, hy]
      exact htx _ hxo
  obtain ⟨zs, hzs, h2, _⟩ := mapM_pair hmap
  refine ⟨zs, ?_, h2⟩
  simp only [fileLines]
  rw [hget, hfl]
  show d'.mapM (fun x => ((b.texts ++ v.texts).lookup x).map (x, ·)) = some zs
  rw [mapM_congr fun x hx => by rw [hlk x hx]]
  exact hzs

end

/-! ## Kinds after the snapshot -/

theorem findSome?_unique {α β} {g : α → Option β} : ∀ {l : List α} {a : α} {b : β}, a ∈ l → g a = some b →
    (∀ a' ∈ l, (g a').isSome → a' = a) → l.findSome? g = some b
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | x :: l, a, b, ha, hg, hu => by
    rw [List.findSome?_cons]
    cases hx : g x with
    | some c =>
      have := hu x (.head _) (by simp [hx])
      subst this; rw [hg] at hx; cases hx; rfl
    | none =>
      have ha' : a ∈ l := by
        rcases List.mem_cons.1 ha with rfl | ha
        · rw [hg] at hx; cases hx
        · exact ha
      exact findSome?_unique ha' hg fun a' h1 h2 => hu a' (.tail _ h1) h2

theorem kindOf_append (A B : List Tree.Op) (f : Tree.Inode) :
    Tree.kindOf (A ++ B) f = (Tree.kindOf A f).or (Tree.kindOf B f) := by
  simp [Tree.kindOf, List.findSome?_append]

theorem kindOf_none {B : List Tree.Op} {f : Tree.Inode} (h : ∀ o ∈ B, o.id ≠ f) : Tree.kindOf B f = none := by
  simp only [Tree.kindOf, List.findSome?_eq_none_iff]
  intro o ho
  split
  · simp [h o ho]
  · rfl

section
variable {v : View} {next : Nat} {W : Workspace} (hv : v.OK next) {R : List Tree.Op}
  {MX : List (List String × Tree.Op)} (hT : TreeOps v next W R MX)
include hv hT

theorem kind_kept {e : LiveE} (he : e ∈ sKept v W) :
    Tree.kindOf (sTops v ++ (R ++ MX.map (·.2))) e.1 = Tree.kindOf (sTops v) e.1 := by
  rw [kindOf_append, kindOf_none (B := R ++ MX.map (·.2)) fun o ho hoe => ?_, Option.or_none]
  have h1 := sLive_lt hv (mem_sKept.1 he).1
  have h2 := hT.ids o ho
  rw [hoe] at h2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

theorem kind_made {x : List String × Tree.Op} (hx : x ∈ MX) :
    Tree.kindOf (sTops v ++ (R ++ MX.map (·.2))) x.2.id = some (mkKind W x.1) := by
  have hq : x.2 ∈ R ++ MX.map (·.2) := List.mem_append_right _ (List.mem_map_of_mem hx)
  rw [kindOf_append, kindOf_none (B := sTops v) fun o ho hoe => ?_, Option.none_or]
  · obtain ⟨par, hraw, _⟩ := hT.shape x hx
    refine findSome?_unique hq (by simp [hraw]) fun a' ha' hs => ?_
    have hid : a'.id = x.2.id := by
      revert hs; split
      · split
        · intro _; assumption
        · simp
      · simp
    exact nodup_map_inj hT.ids_nodup ha' hq hid
  · have h1 := (hv.tree_ids o ho).1
    have h2 := hT.ids x.2 hq
    rw [hoe] at h1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

end

/-! ## Snapshot correctness -/

theorem mapM_eq_map {α β} {g : α → Option β} (h : α → β) : ∀ {l : List α}, (∀ x ∈ l, g x = some (h x)) →
    l.mapM g = some (l.map h)
  | [], _ => rfl
  | a :: l, hl => by
    rw [List.mapM_cons, hl a (.head _), mapM_eq_map h fun x hx => hl x (.tail _ hx)]
    rfl

theorem view_apply_eq (v : View) (W : Workspace) (next : Nat) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (rd : List (List String)) :
    v.apply (snapshot v W cid deps info next rd) = applyEdits v (sB3 v W next).edits (sB3 v W next).texts := by
  rw [snapshot_eq]; rfl

theorem filterMap_keys_sublist {α β γ} {g : α × β → Option (α × γ)}
    (hg : ∀ a b, g a = some b → b.1 = a.1) : ∀ (t : List (α × β)),
    ((t.filterMap g).map (·.1)).Sublist (t.map (·.1))
  | [] => List.Sublist.slnil
  | a :: t => by
    rw [List.filterMap_cons]
    cases h : g a with
    | none => exact (filterMap_keys_sublist hg t).cons _
    | some b =>
      rw [List.map_cons, List.map_cons, hg a b h]
      exact (filterMap_keys_sublist hg t).cons_cons _

theorem liveFiles_keys_nodup {ops : List Tree.Op} {t : TL} (hn : (t.map (·.1)).Nodup) :
    ((liveFiles ops t).map (·.1)).Nodup := by
  refine hn.sublist (filterMap_keys_sublist ?_ t)
  intro a b h
  obtain ⟨f, l⟩ := a
  simp only at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  · cases h

theorem mem_liveFiles {ops : List Tree.Op} {t : TL} {x : Tree.Inode × List String} :
    x ∈ liveFiles ops t ↔ ∃ l, (x.1, l) ∈ t ∧ Tree.isFileK (Tree.kindOf ops x.1) = true ∧
      pathOf t (t.length + 1) (.inode x.1) = some x.2 := by
  simp only [liveFiles, List.mem_filterMap]
  constructor
  · rintro ⟨⟨f, l⟩, hf, hx⟩
    split at hx
    · next hk =>
      simp only [Option.map_eq_some_iff] at hx
      obtain ⟨ps, hps, rfl⟩ := hx
      exact ⟨l, hf, hk, hps⟩
    · cases hx
  · rintro ⟨l, hf, hk, hps⟩
    refine ⟨(x.1, l), hf, ?_⟩
    show (if Tree.isFileK (Tree.kindOf ops x.1) = true then
      Option.map (fun y => (x.1, y)) (pathOf t (t.length + 1) (.inode x.1)) else none) = some x
    rw [ite_eq_left hk, hps]; rfl

theorem L_nodup {v : View} {next : Nat} {W : Workspace} (hv : v.OK next) {R : List Tree.Op}
    {MX : List (List String × Tree.Op)} (hT : TreeOps v next W R MX) {b : Build} {L2 Lk : List LEnt}
    (hP2 : P2 W (keptI v W) b MX L2) (hP3 : P3 W (sKept v W) Lk) : ((L2 ++ Lk).map (·.1)).Nodup := by
  have hL2 : (L2.map (·.1)).Nodup := by
    rw [hP2.lmap]
    have hmx : (MX.map (·.2.id)).Nodup := by
      have := hT.ids_nodup
      rw [List.map_append] at this
      simpa [Function.comp_def] using (List.nodup_append.1 this).2.1
    have : ((MX.filter fun x => (W.lookup x.1).isSome).map (·.2.id)).Sublist (MX.map (·.2.id)) :=
      (List.filter_sublist).map _
    exact hmx.sublist this
  have hLk : (Lk.map (·.1)).Nodup := by
    rw [hP3.lmap]
    exact sKept_keys_nodup.sublist ((List.filter_sublist).map _)
  rw [List.map_append]
  refine nodup_append' hL2 hLk fun f hf hf' => ?_
  rw [hP2.lmap] at hf
  rw [hP3.lmap] at hf'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
  obtain ⟨e, he, hee⟩ := List.mem_map.1 hf'
  have h1 := sLive_lt hv (mem_sKept.1 (List.mem_filter.1 he).1).1
  have h2 := hT.ids x.2 (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hx).1))
  rw [← hee] at h2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

theorem snapshot_correct_of (hd : DiffCorrect) {v : View} {next : Nat} (hv : v.OK next) {W : Workspace}
    (hW : W.WF) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) :
    ∃ W', checkout (v.apply (snapshot v W cid deps info next rd)) = some W' ∧
      (∀ x, x ∈ W' ↔ x ∈ W) ∧ (W'.map (·.1)).Nodup := by
  obtain ⟨R, MX, L2, Lk, hB, hR, hP2, hM, hP3⟩ := phases hd hv hW
  have hT : TreeOps v next W R MX :=
    ⟨fun q hq => (hB.tn_ids q hq).1, hB.tn_nodup, hB.tn_past, hB.tn_saw, hR, hP2.shape, hM⟩
  rw [view_apply_eq]
  -- the tree
  have hops : ((applyEdits v (sB3 v W next).edits (sB3 v W next).texts).get treePath).asTree.ops =
      sTops v ++ (R ++ MX.map (·.2)) := by
    show (TSnap.apply (editsAt (sB3 v W next).edits []) (v.get []).asTree).ops = _
    rw [hB.tree]
    refine tsnap_apply_fresh _ _ (nodup_of_map hB.tn_nodup) fun q hq hq' => ?_
    have h1 := (hv.tree_ids q hq').1
    have h2 := (hB.tn_ids q hq).1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)
  have hA := ents_assign hv hW hT
  obtain ⟨t', hfl, hofl⟩ := flatten_complete (s := ⟨sTops v ++ (R ++ MX.map (·.2))⟩) (tree_denotes hv hW hT)
  have hsnd := flatten_sound hfl
  have hroot := (flatten_parts hfl).1
  have hlk : ∀ f, t'.lookup f = (entsTree (keptEnts v W ++ madeEnts MX)).lookup f :=
    fun f => congrFun hofl f
  have hpath : ∀ {n f ps}, pathOf t' n (.inode f) = some ps →
      ∃ l, (f, l, ps) ∈ keptEnts v W ++ madeEnts MX := by
    intro n f ps h
    rw [pathOf_congr hlk] at h
    exact hA.pathOf_eq h
  -- live files of the new tree
  let ops' := sTops v ++ (R ++ MX.map (·.2))
  let LF := liveFiles ops' t'
  have hF1 : ∀ x ∈ LF, (∃ l, (x.1, l, x.2) ∈ keptEnts v W ++ madeEnts MX) ∧
      Tree.isFileK (Tree.kindOf ops' x.1) = true := by
    intro x hx
    obtain ⟨_, _, hk, hps⟩ := mem_liveFiles.1 hx
    exact ⟨hpath hps, hk⟩
  have hF2 : ∀ f l ps, (f, l, ps) ∈ keptEnts v W ++ madeEnts MX → Tree.isFileK (Tree.kindOf ops' f) = true →
      (f, ps) ∈ LF := by
    intro f l ps hm hk
    have hl : t'.lookup f = some l := by rw [hlk]; exact hA.lookup_iff.2 ⟨ps, hm⟩
    have hmt := mem_of_lookup hl
    obtain ⟨ps', hps'⟩ := rootedAll_pathOf hsnd.2 hroot _ hmt
    obtain ⟨l', hm'⟩ := hpath hps'
    have := (hA.uniq hm hm').2
    subst this
    exact mem_liveFiles.2 ⟨l, hmt, hk, hps'⟩
  -- file contents
  have hL := L_nodup hv hT hP2 hP3
  have hC : ∀ f l ps, (f, l, ps) ∈ keptEnts v W ++ madeEnts MX → Tree.isFileK (Tree.kindOf ops' f) = true →
      ∃ bytes, W.lookup ps = some bytes ∧ ∃ ls,
        fileLines (applyEdits v (sB3 v W next).edits (sB3 v W next).texts) f = some ls ∧
        ls.map (·.2) = splitLines bytes := by
    intro f l ps hm hk
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at hee
      obtain ⟨rfl, rfl, rfl⟩ := hee
      rw [kind_kept hv hT he] at hk
      obtain ⟨_, _, _, _, _, _, _, hle⟩ := kept_info he
      have hkeep := sKeep_iff.1 (mem_sKept.1 he).2
      have hfile : e.2.2.1 = true := by rw [hle]; simp [liveE, hk]
      have hold : e.2.2.2 = fileLines v e.1 := by rw [hle]; simp [liveE, hk]
      obtain ⟨old, hold'⟩ := Option.isSome_iff_exists.1 (hkeep.2.1 hfile)
      have hw : e.2.1 ∈ W.map (·.1) := by
        have := hkeep.1
        rw [hfile] at this
        rcases mem_wanted.1 this with ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · exact h
      obtain ⟨bytes, hbytes⟩ : ∃ bytes, W.lookup e.2.1 = some bytes := by
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 hw
        exact ⟨y.2, lookup_of_mem hW.1 (by rw [← hye]; exact hy)⟩
      have hhas : e.1 ∈ Lk.map (·.1) := by
        rw [hP3.lmap]
        exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [hasL, hold', hbytes]⟩, rfl⟩
      obtain ⟨e', he', he'e⟩ := List.mem_map.1 hhas
      obtain ⟨k, hk', hke, hkold, bytes', hkb, hnew⟩ := hP3.lent e' he'
      have hke' : k = e := nodup_map_inj sKept_keys_nodup hk' he (hke.symm.trans he'e)
      subst hke'
      rw [hold'] at hkold; cases hkold
      rw [hbytes] at hkb; cases hkb
      have htx : ∀ p ∈ e'.2.2.1, v.texts.lookup p.1 = some p.2 :=
        (fileLines_spec hv (hold ▸ hold')).2
      obtain ⟨ls, hls, hlsm⟩ := file_content hd hv hB hL (List.mem_append_right _ he') htx
      refine ⟨bytes, hbytes, ls, he'e ▸ hls, hlsm.trans hnew⟩
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl, rfl⟩ := hxe
      rw [kind_made hv hT hx] at hk
      obtain ⟨bytes, hbytes⟩ : ∃ bytes, W.lookup x.1 = some bytes := by
        simp only [mkKind] at hk
        split at hk
        · next h => exact Option.isSome_iff_exists.1 h
        · cases hk
      have hhas : x.2.id ∈ L2.map (·.1) := by
        rw [hP2.lmap]
        exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hbytes]⟩, rfl⟩
      obtain ⟨e', he', he'e⟩ := List.mem_map.1 hhas
      obtain ⟨x', hx', hxe', hold, bytes', hb', hnew⟩ := hP2.lent e' he'
      have hmx : (MX.map (·.2.id)).Nodup := by
        have := hT.ids_nodup
        rw [List.map_append] at this
        simpa [Function.comp_def] using (List.nodup_append.1 this).2.1
      have : x' = x := nodup_map_inj hmx hx' hx (hxe'.symm.trans he'e)
      subst this
      rw [hbytes] at hb'; cases hb'
      have htx : ∀ p ∈ e'.2.2.1, v.texts.lookup p.1 = some p.2 := by
        rw [hold]; intro p hp; exact absurd hp List.not_mem_nil
      obtain ⟨ls, hls, hlsm⟩ := file_content hd hv hB hL (List.mem_append_left _ he') htx
      exact ⟨bytes, hbytes, ls, he'e ▸ hls, hlsm.trans hnew⟩
  -- the checkout
  let h : Tree.Inode × List String → List String × Bytes := fun x => (x.2, (W.lookup x.2).getD [])
  have hg : ∀ x ∈ LF, (do
      let ls ← fileLines (applyEdits v (sB3 v W next).edits (sB3 v W next).texts) x.1
      pure (x.2, joinLines (ls.map (·.2))) : Option (List String × Bytes)) = some (h x) := by
    intro x hx
    obtain ⟨⟨l, hm⟩, hk⟩ := hF1 x hx
    obtain ⟨bytes, hb, ls, hls, hlsm⟩ := hC _ _ _ hm hk
    rw [hls]
    simp only [Option.bind_eq_bind, Option.bind_some, h, hb, Option.getD_some, hlsm, joinLines_splitLines]
    rfl
  refine ⟨LF.map h, ?_, ?_, ?_⟩
  · simp only [checkout]
    rw [hops]
    rw [show TreeK.flatten ⟨sTops v ++ (R ++ MX.map (·.2))⟩ = some t' from hfl]
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact mapM_eq_map h hg
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨⟨l, hm⟩, hk⟩ := hF1 y hy
      obtain ⟨bytes, hb, _⟩ := hC _ _ _ hm hk
      simp only [h, hb, Option.getD_some]
      exact mem_of_lookup hb
    · intro hx
      have hlx : W.lookup x.1 = some x.2 := lookup_of_mem hW.1 hx
      have hxw : x.1 ∈ W.map (·.1) := List.mem_map_of_mem hx
      -- the path is kept as a file, or made
      have hent : ∃ f l, (f, l, x.1) ∈ keptEnts v W ++ madeEnts MX ∧ Tree.isFileK (Tree.kindOf ops' f) = true := by
        by_cases hk : ∃ e ∈ sKept v W, e.2.1 = x.1
        · obtain ⟨e, he, hee⟩ := hk
          obtain ⟨_, _, _, _, _, _, _, hle⟩ := kept_info he
          have hkeep := sKeep_iff.1 (mem_sKept.1 he).2
          have hfile : e.2.2.1 = true := by
            have := hkeep.1
            rcases mem_wanted.1 this with ⟨_, h⟩ | ⟨h, _⟩
            · exact absurd (hee ▸ hxw) (dir_not_file hW h)
            · exact h
          refine ⟨e.1, _, List.mem_append_left _ (List.mem_map.2 ⟨e, he, by rw [hee]⟩), ?_⟩
          rw [kind_kept hv hT he]
          rw [hle] at hfile
          simpa [liveE] using hfile
        · have hm : x.1 ∈ sToMake v W := mem_toMake.2 ⟨mem_wanted_path.2 (.inr hxw), hk⟩
          rw [← hM] at hm
          obtain ⟨y, hy, hye⟩ := List.mem_map.1 hm
          refine ⟨y.2.id, _, List.mem_append_right _ (List.mem_map.2 ⟨y, hy, by rw [hye]⟩), ?_⟩
          rw [kind_made hv hT hy, mkKind, hye, hlx]; rfl
      obtain ⟨f, l, hm, hk⟩ := hent
      refine List.mem_map.2 ⟨(f, x.1), hF2 f l x.1 hm hk, ?_⟩
      simp [h, hlx]
  · have : (LF.map h).map (·.1) = LF.map (·.2) := by simp [h, Function.comp_def]
    rw [this]
    refine nodup_map_of_inj (nodup_of_map (liveFiles_keys_nodup hsnd.2)) fun x hx y hy hxy => ?_
    obtain ⟨⟨lx, hmx⟩, _⟩ := hF1 x hx
    obtain ⟨⟨ly, hmy⟩, _⟩ := hF1 y hy
    rw [hxy] at hmx
    have := hA.uniq_path hmx hmy
    exact Prod.ext this hxy

/-- The snapshot change's ops are new to the view, once each. -/
theorem snapshot_fresh (hd : DiffCorrect) {v : View} {next : Nat} (hv : v.OK next) {W : Workspace}
    (hW : W.WF) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) (p : Path) :
    RC.Fresh p ((snapshot v W cid deps info next rd).change.opsAt p) (v.get p) := by
  obtain ⟨R, MX, L2, Lk, hB, hR, hP2, hM, hP3⟩ := phases hd hv hW
  have hT : TreeOps v next W R MX :=
    ⟨fun q hq => (hB.tn_ids q hq).1, hB.tn_nodup, hB.tn_past, hB.tn_saw, hR, hP2.shape, hM⟩
  rw [snapshot_eq]
  show RC.Fresh p (editsAt (sB3 v W next).edits p) (v.get p)
  cases p with
  | nil =>
    show (editsAt (sB3 v W next).edits []).Nodup ∧ ∀ o ∈ editsAt (sB3 v W next).edits [], o ∉ (v.get []).asTree.ops
    rw [hB.tree]
    refine ⟨nodup_of_map hB.tn_nodup, fun q hq hq' => ?_⟩
    have h1 := (hv.tree_ids q hq').1
    have h2 := (hB.tn_ids q hq).1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)
  | cons k ks =>
    show (editsAt (sB3 v W next).edits (k :: ks)).Nodup ∧
      ∀ o ∈ editsAt (sB3 v W next).edits (k :: ks), o ∉ (v.get (k :: ks)).asLines.ops
    rw [hB.lines]
    have hb := chain_bounds hd hv hB.chain (Nat.le_refl _) hB.valid
    refine ⟨?_, fun o ho ho' => ?_⟩
    · by_cases hex : ∃ e ∈ L2 ++ Lk, fileKey e.1 = k :: ks
      · obtain ⟨e, he, hek⟩ := hex
        have hL := L_nodup hv hT hP2 hP3
        have hs := flatMap_single (fun e' => (D v e').1) hL he
        rw [hek] at hs
        show (List.flatMap (fun e => if fileKey e.fst = k :: ks then (D v e).fst else []) (L2 ++ Lk)).Nodup
        rw [hs]
        exact nodup_of_map (diff_facts hd hv (hB.valid e he) (hb.2 e he).1).2.2.2.1
      · rw [List.flatMap_eq_nil_iff.2 fun e he => ite_eq_right fun hek => hex ⟨e, he, hek⟩]
        exact List.nodup_nil
    · obtain ⟨e, he, ho⟩ := List.mem_flatMap.1 ho
      split at ho
      · have h1 := hv.line_ids _ o ho'
        have h2 := ((diff_facts hd hv (hB.valid e he) (hb.2 e he).1).2.2.1 o ho).1
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans (hb.2 e he).1 h2))
      · exact absurd ho List.not_mem_nil

end Mochi.Impl.SnapMain

