import Mochi.Swap.Proof.Inv

/-!
# The global invariants under each kind of step

`Bnd`, `GenInv`, `CleanInv` after a crash, a sync, a file operation, a
directory operation, a create, a `mkdir`, a parent rename or removal, each
under the side conditions its callers prove.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps objF logF dirtyF valid)
open Mochi.Crash.Proof (persist_nil)

variable {fs fs' : FS}

/-! ## `Bnd` -/

theorem bnd_narrow (h : Bnd fs) (hn : ∀ V, IsView fs' V → IsView fs V) (hnx : fs'.next = fs.next)
    (hdn : fs'.dnext = fs.dnext) : Bnd fs' :=
  ⟨fun V hV => hdn ▸ h.dir V (hn V hV), fun V hV => hnx ▸ h.ino V (hn V hV),
    fun V hV => h.inj V (hn V hV), fun V hV => h.pinj V (hn V hV)⟩

theorem bnd_crash {fs fs' : FS} (h : Bnd fs) (hc : Crash fs fs') : Bnd fs' := by
  refine bnd_narrow h (fun V hV => view_crash hc hV) ?_ ?_
  · rcases hc with rfl | ⟨-, -, -, hn, -⟩
    · rfl
    · exact hn
  · rcases hc with rfl | ⟨-, -, -, -, hd, -⟩
    · rfl
    · exact hd

/-- Steps whose views keep an old view's parent and directories. -/
theorem bnd_same (h : Bnd fs) (hv : ∀ V, IsView fs' V → ∃ W, IsView fs W ∧ V.pc = W.pc ∧ V.dc = W.dc)
    (hnx : fs'.next = fs.next) (hdn : fs'.dnext = fs.dnext) : Bnd fs' := by
  refine ⟨fun V hV d x hx => ?_, fun V hV x f i hi => ?_, fun V hV x f g i hf hg => ?_,
    fun V hV a b x ha hb => ?_⟩ <;> obtain ⟨W, hW, hp, hd⟩ := hv V hV
  · rw [hdn]; exact h.dir W hW d x (hp ▸ hx)
  · rw [hnx]; exact h.ino W hW x f i (hd ▸ hi)
  · exact h.inj W hW x f g i (hd ▸ hf) (hd ▸ hg)
  · exact h.pinj W hW a b x (hp ▸ ha) (hp ▸ hb)

theorem bnd_fileOp {i : Ino} {op : FOp} (h : Bnd fs) : Bnd (fileOpFS fs i op) :=
  bnd_same h (fun V hV => by obtain ⟨W, hW, hp, hd, -⟩ := view_fileOp_rel hV; exact ⟨W, hW, hp, hd⟩) rfl rfl

theorem bnd_syncFile {i : Ino} {b : Bytes} (hb : Persist (fs.files i).dur (fs.files i).pend b) (h : Bnd fs) :
    Bnd (syncFileFS fs i b) :=
  bnd_narrow h (fun V hV => view_syncFile hb hV) rfl rfl

theorem bnd_syncDir {x : DId} {k : Nat} (hk : k ≤ (fs.dirs x).pend.length) (h : Bnd fs) :
    Bnd (syncDirFS fs x k) :=
  bnd_narrow h (fun V hV => view_syncDir hk hV) rfl rfl

theorem bnd_syncParent {k : Nat} {Q : List POp} (hk : k ≤ fs.ppend.length) (hQ : Q = fs.ppend.drop k ∨ Q = [])
    (h : Bnd fs) : Bnd (syncParentFS fs k Q) :=
  bnd_narrow h (fun V hV => view_syncParent hk hQ hV) rfl rfl

theorem bnd_unlink {x : DId} {f : Name} (h : Bnd fs) : Bnd (fs.dop x (.unlink f)) := by
  have hu : ∀ (d : Dir) g i, (DOp.unlink f).apply d g = some i → d g = some i := by
    intro d g i e; simp only [DOp.apply] at e; split at e
    · cases e
    · exact e
  refine ⟨fun V hV d y hy => ?_, fun V hV y g i hi => ?_, fun V hV y g g' i hg hg' => ?_,
    fun V hV a b z ha hb => ?_⟩ <;> obtain ⟨W, hW, hp, hd, hx, hf⟩ := view_dop_rel hV
  · exact h.dir W hW d y (hp ▸ hy)
  · by_cases hy : y = x
    · subst hy; rcases hx with e | e <;> rw [e] at hi
      · exact h.ino W hW _ g i hi
      · exact h.ino W hW _ g i (hu _ _ _ hi)
    · exact h.ino W hW y g i (hd y hy ▸ hi)
  · by_cases hy : y = x
    · subst hy; rcases hx with e | e <;> rw [e] at hg hg'
      · exact h.inj W hW _ g g' i hg hg'
      · exact h.inj W hW _ g g' i (hu _ _ _ hg) (hu _ _ _ hg')
    · exact h.inj W hW y g g' i (hd y hy ▸ hg) (hd y hy ▸ hg')
  · exact h.pinj W hW a b z (hp ▸ ha) (hp ▸ hb)

theorem bnd_create {x : DId} {f : Name} (h : Bnd fs) : Bnd (createFS fs x f) := by
  have hc : ∀ (d : Dir) g i, (DOp.create f fs.next).apply d g = some i → (g = f ∧ i = fs.next) ∨ d g = some i := by
    intro d g i e; simp only [DOp.apply] at e; split at e
    · rename_i hg; cases e; exact Or.inl ⟨hg, rfl⟩
    · exact Or.inr e
  refine ⟨fun V hV d y hy => ?_, fun V hV y g i hi => ?_, fun V hV y g g' i hg hg' => ?_,
    fun V hV a b z ha hb => ?_⟩ <;> obtain ⟨W, hW, hp, hd, hx, hf⟩ := view_create hV
  · exact h.dir W hW d y (hp ▸ hy)
  · show i < fs.next + 1
    by_cases hy : y = x
    · subst hy; rcases hx with e | ⟨e, -⟩ <;> rw [e] at hi
      · exact Nat.lt_succ_of_lt (h.ino W hW _ g i hi)
      · rcases hc _ _ _ hi with ⟨-, rfl⟩ | hi
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (h.ino W hW _ g i hi)
    · exact Nat.lt_succ_of_lt (h.ino W hW y g i (hd y hy ▸ hi))
  · by_cases hy : y = x
    · subst hy; rcases hx with e | ⟨e, -⟩ <;> rw [e] at hg hg'
      · exact h.inj W hW _ g g' i hg hg'
      · rcases hc _ _ _ hg with ⟨e1, e2⟩ | hg1 <;> rcases hc _ _ _ hg' with ⟨e3, e4⟩ | hg2
        · exact e1.trans e3.symm
        · exact absurd (e2 ▸ h.ino W hW _ _ _ hg2) (Nat.lt_irrefl _)
        · exact absurd (e4 ▸ h.ino W hW _ _ _ hg1) (Nat.lt_irrefl _)
        · exact h.inj W hW _ g g' i hg1 hg2
    · exact h.inj W hW y g g' i (hd y hy ▸ hg) (hd y hy ▸ hg')
  · exact h.pinj W hW a b z (hp ▸ ha) (hp ▸ hb)

theorem bnd_mkdir {d : DName} (h : Bnd fs) : Bnd (mkdirFS fs d) := by
  have hm : ∀ (pc : PDir) a y, (POp.mk d fs.dnext).apply pc a = some y → (a = d ∧ y = fs.dnext) ∨ pc a = some y := by
    intro pc a y e; simp only [POp.apply] at e; split at e
    · rename_i ha; cases e; exact Or.inl ⟨ha, rfl⟩
    · exact Or.inr e
  refine ⟨fun V hV a y hy => ?_, fun V hV y g i hi => ?_, fun V hV y g g' i hg hg' => ?_,
    fun V hV a b z ha hb => ?_⟩ <;> obtain ⟨W, hW, hp, hd, hnew, hf⟩ := view_mkdir hV
  · show y < fs.dnext + 1
    rcases hp with e | e <;> rw [e] at hy
    · exact Nat.lt_succ_of_lt (h.dir W hW a y hy)
    · rcases hm _ _ _ hy with ⟨-, rfl⟩ | hy
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.dir W hW a y hy)
  · by_cases hy : y = fs.dnext
    · subst hy; rw [hnew] at hi; cases hi
    · exact h.ino W hW y g i (hd y hy ▸ hi)
  · by_cases hy : y = fs.dnext
    · subst hy; rw [hnew] at hg; cases hg
    · exact h.inj W hW y g g' i (hd y hy ▸ hg) (hd y hy ▸ hg')
  · rcases hp with e | e <;> rw [e] at ha hb
    · exact h.pinj W hW a b z ha hb
    · rcases hm _ _ _ ha with ⟨e1, e2⟩ | ha1 <;> rcases hm _ _ _ hb with ⟨e3, e4⟩ | hb1
      · exact e1.trans e3.symm
      · exact absurd (e2 ▸ h.dir W hW _ _ hb1) (Nat.lt_irrefl _)
      · exact absurd (e4 ▸ h.dir W hW _ _ ha1) (Nat.lt_irrefl _)
      · exact h.pinj W hW a b z ha1 hb1

theorem bnd_pop {o : POp} (ho : ∀ (pc : PDir), (∀ a b z, pc a = some z → pc b = some z → a = b) →
      (∀ a z, o.apply pc a = some z → ∃ a', pc a' = some z) ∧
      (∀ a b z, o.apply pc a = some z → o.apply pc b = some z → a = b))
    (h : Bnd fs) : Bnd (fs.pop o) := by
  refine ⟨fun V hV a y hy => ?_, fun V hV y g i hi => ?_, fun V hV y g g' i hg hg' => ?_,
    fun V hV a b z ha hb => ?_⟩ <;> obtain ⟨W, hW, hp, hd, hf⟩ := view_pop_rel hV
  · rcases hp with e | e <;> rw [e] at hy
    · exact h.dir W hW a y hy
    · obtain ⟨a', ha'⟩ := (ho _ (h.pinj W hW)).1 a y hy; exact h.dir W hW a' y ha'
  · exact h.ino W hW y g i (hd ▸ hi)
  · exact h.inj W hW y g g' i (hd ▸ hg) (hd ▸ hg')
  · rcases hp with e | e <;> rw [e] at ha hb
    · exact h.pinj W hW a b z ha hb
    · exact (ho _ (h.pinj W hW)).2 a b z ha hb

theorem pop_mv_ok (a b : DName) (pc : PDir) (hinj : ∀ a b z, pc a = some z → pc b = some z → a = b) :
    (∀ c z, (POp.mv a b).apply pc c = some z → ∃ c', pc c' = some z) ∧
    (∀ c c' z, (POp.mv a b).apply pc c = some z → (POp.mv a b).apply pc c' = some z → c = c') := by
  simp only [POp.apply]
  cases ha : pc a with
  | none => exact ⟨fun c z h => ⟨c, h⟩, hinj⟩
  | some x =>
    simp only
    refine ⟨fun c z h => ?_, fun c c' z h h' => ?_⟩
    · split at h
      · cases h; exact ⟨a, ha⟩
      · split at h
        · cases h
        · exact ⟨c, h⟩
    · split at h <;> split at h'
      · subst_vars; rfl
      · cases h; split at h'
        · cases h'
        · exact absurd (hinj _ _ _ ha h') (by intro e; subst e; simp_all)
      · cases h'; split at h
        · cases h
        · exact absurd (hinj _ _ _ ha h) (by intro e; subst e; simp_all)
      · split at h <;> split at h'
        · cases h
        · cases h
        · cases h'
        · exact hinj _ _ _ h h'

theorem pop_rm_ok (d : DName) (pc : PDir) (hinj : ∀ a b z, pc a = some z → pc b = some z → a = b) :
    (∀ c z, (POp.rm d).apply pc c = some z → ∃ c', pc c' = some z) ∧
    (∀ c c' z, (POp.rm d).apply pc c = some z → (POp.rm d).apply pc c' = some z → c = c') := by
  simp only [POp.apply]
  refine ⟨fun c z h => ?_, fun c c' z h h' => ?_⟩
  · split at h
    · cases h
    · exact ⟨c, h⟩
  · split at h
    · cases h
    · split at h'
      · cases h'
      · exact hinj _ _ _ h h'

/-! ## `GenInv` -/

theorem genC_eq {fs fs' : FS} (hp : fs'.pcache = fs.pcache)
    (hi : (kview fs').ino .store doneF = (kview fs).ino .store doneF)
    (hf : ∀ i, (kview fs).ino .store doneF = some i → (fs'.files i).cache = (fs.files i).cache) :
    genC fs' = genC fs := by
  unfold genC; rw [hi]
  cases h : (kview fs).ino .store doneF with
  | none => rfl
  | some i => simp only; rw [hf i h]

theorem gen_of {fs fs' : FS} (h : GenInv fs) (hn : ∀ V, IsView fs' V → ∃ W, IsView fs W ∧ V.pc = W.pc)
    (hp : fs'.pcache = fs.pcache) (hg : genC fs' = genC fs) : GenInv fs' := by
  intro V hV k hk
  obtain ⟨W, hW, e⟩ := hn V hV
  rw [hg, hp]; exact h W hW k (e ▸ hk)

theorem gen_crash {fs fs' : FS} (hc : Crash fs fs') (h : GenInv fs) : GenInv fs' := by
  rcases hc with rfl | hpl
  · exact h
  · -- after a power loss the only view is the cache
    intro V hV k hk
    have hV' : V.pc = fs'.pcache := by
      rcases hV with rfl | ⟨⟨j, -, e⟩, -, -⟩
      · rfl
      · rw [e, hpl.2.2.1, hpl.2.1]; simp [applyPOps]
    exact Or.inr ⟨k, Nat.le_refl _, Or.inl (hV' ▸ hk)⟩

theorem kino_eq {fs fs' : FS} (hp : fs'.pcache = fs.pcache)
    (hd : ∀ x, fs.pcache .store = some x → (fs'.dirs x).cache doneF = (fs.dirs x).cache doneF) :
    (kview fs').ino .store doneF = (kview fs).ino .store doneF := by
  simp only [View.ino, kview, hp]
  cases h : fs.pcache .store with
  | none => rfl
  | some x => simp only [Option.bind_some]; exact hd x h

/-- A file operation on an inode that is not the cached store's `complete`. -/
theorem gen_fileOp {i : Ino} {op : FOp} (h : GenInv fs) (hi : (kview fs).ino .store doneF ≠ some i) :
    GenInv (fileOpFS fs i op) :=
  gen_of h (fun V hV => by obtain ⟨W, hW, hp, -⟩ := view_fileOp_rel hV; exact ⟨W, hW, hp⟩) rfl
    (genC_eq rfl rfl (fun j hj => by
      simp only [fileOpFS, FS.setFile]; split
      · subst_vars; exact absurd hj hi
      · rfl))

theorem gen_syncFile {i : Ino} {b : Bytes} (hb : Persist (fs.files i).dur (fs.files i).pend b) (h : GenInv fs) :
    GenInv (syncFileFS fs i b) :=
  gen_of h (fun V hV => ⟨V, view_syncFile hb hV, rfl⟩) rfl
    (genC_eq rfl rfl (fun j _ => by simp only [syncFileFS, FS.setFile]; split <;> simp_all))

theorem gen_syncDir {x : DId} {k : Nat} (hk : k ≤ (fs.dirs x).pend.length) (h : GenInv fs) :
    GenInv (syncDirFS fs x k) :=
  gen_of h (fun V hV => ⟨V, view_syncDir hk hV, rfl⟩) rfl
    (genC_eq rfl (kino_eq rfl (fun y _ => by simp only [syncDirFS, FS.setDir]; split <;> simp_all))
      (fun _ _ => rfl))

theorem gen_syncParent {k : Nat} {Q : List POp} (hk : k ≤ fs.ppend.length) (hQ : Q = fs.ppend.drop k ∨ Q = [])
    (h : GenInv fs) : GenInv (syncParentFS fs k Q) :=
  gen_of h (fun V hV => ⟨V, view_syncParent hk hQ hV, rfl⟩) rfl rfl

/-- A directory operation that leaves the cached store's `complete` alone. -/
theorem gen_dop {x : DId} {o : DOp} (h : GenInv fs)
    (hd : fs.pcache .store = some x → o.apply (fs.dirs x).cache doneF = (fs.dirs x).cache doneF) :
    GenInv (fs.dop x o) :=
  gen_of h (fun V hV => by obtain ⟨W, hW, hp, -⟩ := view_dop_rel hV; exact ⟨W, hW, hp⟩) rfl
    (genC_eq rfl (kino_eq rfl (fun y hy => by
      simp only [FS.dop, FS.setDir]; split
      · subst_vars; exact hd hy
      · rfl)) (fun _ _ => rfl))

theorem gen_create {x : DId} {f : Name} (h : GenInv fs) (hb : Bnd fs)
    (hd : fs.pcache .store = some x → f ≠ doneF) : GenInv (createFS fs x f) := by
  refine gen_of h (fun V hV => by obtain ⟨W, hW, hp, -⟩ := view_create hV; exact ⟨W, hW, hp⟩) rfl
    (genC_eq rfl (kino_eq rfl (fun y hy => ?_)) (fun j hj => ?_))
  · simp only [createFS, FS.dop, FS.setDir]; split
    · subst_vars; simp only [DOp.apply]; rw [if_neg (Ne.symm (hd hy))]
    · rfl
  · have hlt := hb.ino _ (isView_k fs)
    simp only [View.ino, kview] at hj
    cases hs : fs.pcache .store with
    | none => rw [hs] at hj; cases hj
    | some y =>
      rw [hs] at hj; simp only [Option.bind_some] at hj
      have := hlt y doneF j hj
      simp only [createFS]; rw [if_neg (Nat.ne_of_lt this)]

theorem mk_keeps {pc : PDir} {d n : DName} {x : DId} (h : pc n ≠ none) : (POp.mk d x).apply pc n ≠ none := by
  simp only [POp.apply]; split <;> simp_all

theorem gen_mkdir {k : Nat} (h : GenInv fs) (hb : Bnd fs) : GenInv (mkdirFS fs (.stg k)) := by
  have hs' : (mkdirFS fs (.stg k)).pcache .store = fs.pcache .store := by
    simp [mkdirFS, FS.pop, POp.apply]
  have hg : genC (mkdirFS fs (.stg k)) = genC fs := by
    unfold genC; simp only [View.ino, kview]; rw [hs']
    cases hs : fs.pcache .store with
    | none => rfl
    | some y =>
      have hy : y ≠ fs.dnext := Nat.ne_of_lt (hb.dir _ (isView_k fs) _ _ hs)
      simp [mkdirFS, hy, FS.pop]
  have keep : ∀ n, fs.pcache n ≠ none → (mkdirFS fs (.stg k)).pcache n ≠ none := fun n hn => mk_keeps hn
  intro V hV j hj
  obtain ⟨W, hW, hp, -, -, -⟩ := view_mkdir hV
  rw [hg]
  have old : W.pc (.stg j) ≠ none → j ≤ genC fs ∨ ∃ i, j ≤ i ∧
      ((mkdirFS fs (.stg k)).pcache (.stg i) ≠ none ∨ (mkdirFS fs (.stg k)).pcache (.old i) ≠ none) := by
    intro hw
    rcases h W hW j hw with h1 | ⟨i, hi, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i, hi, h2.imp (keep _) (keep _)⟩
  rcases hp with e | e
  · exact old (e ▸ hj)
  · rw [e] at hj
    by_cases hjk : j = k
    · subst hjk; exact Or.inr ⟨j, Nat.le_refl _, Or.inl (by simp [mkdirFS, FS.pop, POp.apply])⟩
    · simp only [POp.apply, DName.stg.injEq, hjk, ↓reduceIte] at hj; exact old hj

/-- Removing a name, when every staging index any view names is at most the generation. -/
theorem gen_rm {d : DName} (hd : d ≠ .store) (hle : ∀ V, IsView fs V → ∀ k, V.pc (.stg k) ≠ none → k ≤ genC fs) :
    GenInv (fs.pop (.rm d)) := by
  have hg : genC (fs.pop (.rm d)) = genC fs := by
    unfold genC; simp only [View.ino, kview, FS.pop, POp.apply, Ne.symm hd, ↓reduceIte]
  intro V hV k hk
  obtain ⟨W, hW, hp, -, -⟩ := view_pop_rel hV
  rw [hg]; left
  rcases hp with e | e
  · exact hle W hW k (e ▸ hk)
  · rw [e] at hk; simp only [POp.apply] at hk; split at hk
    · exact absurd rfl hk
    · exact hle W hW k hk

/-! ## `CleanInv` -/

theorem views_powerLoss {fs fs' : FS} (hp : PowerLoss fs fs') {V : View} (h : IsView fs' V) : V = kview fs' := by
  obtain ⟨-, hpc, hpp, -, -, hd, hf⟩ := hp
  rcases h with rfl | ⟨⟨j, -, e⟩, hdc, hfc⟩
  · rfl
  · cases V with
    | mk pc dc fc =>
      simp only [kview] at e hdc hfc ⊢
      congr 1
      · rw [e, hpp, hpc]; simp [applyPOps]
      · funext x; obtain ⟨j', -, e'⟩ := hdc x; rw [e', (hd x).2.2, (hd x).2.1]; simp [applyDOps]
      · funext i; have := hfc i; rw [(hf i).2.2] at this; rw [persist_nil.1 this, (hf i).2.1]

theorem clean_crash {fs fs' : FS} (hc : Crash fs fs') (h : CleanInv fs) : CleanInv fs' := by
  rcases hc with rfl | hp
  · exact h
  · intro x io il hx _ ho hl _ _
    have hf := hp.2.2.2.2.2.2
    refine ⟨fun V hV => ?_, (hf io).2.2, (hf io).2.1.symm, (hf il).2.2, (hf il).2.1.symm⟩
    rw [views_powerLoss hp hV]; exact ⟨hx, ho, hl⟩

/-- Settledness carries over when the views keep an old view's parent and the
store's directory, and the two files are unchanged. -/
theorem settled_of {fs fs' : FS} {x : DId} {io il : Ino} (h : Settled fs x io il)
    (hv : ∀ V, IsView fs' V → ∃ W, IsView fs W ∧ (W.pc .store = some x → V.pc .store = some x) ∧
      (W.pc .store = some x → V.dc x = W.dc x))
    (ho : fs'.files io = fs.files io) (hl : fs'.files il = fs.files il) : Settled fs' x io il := by
  obtain ⟨hst, h1, h2, h3, h4⟩ := h
  refine ⟨fun V hV => ?_, ho ▸ h1, ho ▸ h2, hl ▸ h3, hl ▸ h4⟩
  obtain ⟨W, hW, hp, hd⟩ := hv V hV
  obtain ⟨e1, e2, e3⟩ := hst W hW
  exact ⟨hp e1, (hd e1) ▸ e2, (hd e1) ▸ e3⟩

theorem clean_files {fs : FS} {i : Ino} {F : File} (h : CleanInv fs)
    (hi : ∀ x, fs.pcache .store = some x → (fs.dirs x).cache dirtyF = none →
      (fs.dirs x).cache objF ≠ some i ∧ (fs.dirs x).cache logF ≠ some i)
    (hv : ∀ V, IsView (fs.setFile i F) V → ∃ W, IsView fs W ∧ V.pc = W.pc ∧ V.dc = W.dc) :
    CleanInv (fs.setFile i F) := by
  intro x io il hx hd ho hl vo vl
  have hne := hi x hx hd
  have hio : io ≠ i := fun e => hne.1 (e ▸ ho)
  have hil : il ≠ i := fun e => hne.2 (e ▸ hl)
  have fo : (fs.setFile i F).files io = fs.files io := by simp [FS.setFile, hio]
  have fl : (fs.setFile i F).files il = fs.files il := by simp [FS.setFile, hil]
  refine settled_of (h x io il hx hd ho hl (fo ▸ vo) (fl ▸ vl)) (fun V hV => ?_) fo fl
  obtain ⟨W, hW, hp, hd⟩ := hv V hV
  exact ⟨W, hW, fun e => hp ▸ e, fun _ => by rw [hd]⟩

theorem clean_fileOp {i : Ino} {op : FOp} (h : CleanInv fs)
    (hi : ∀ x, fs.pcache .store = some x → (fs.dirs x).cache dirtyF = none →
      (fs.dirs x).cache objF ≠ some i ∧ (fs.dirs x).cache logF ≠ some i) :
    CleanInv (fileOpFS fs i op) :=
  clean_files h hi (fun V hV => by obtain ⟨W, hW, hp, hd, -⟩ := view_fileOp_rel hV; exact ⟨W, hW, hp, hd⟩)

theorem clean_syncFile {i : Ino} {b : Bytes} (hb : Persist (fs.files i).dur (fs.files i).pend b) (h : CleanInv fs)
    (hi : ∀ x, fs.pcache .store = some x → (fs.dirs x).cache dirtyF = none →
      (fs.dirs x).cache objF ≠ some i ∧ (fs.dirs x).cache logF ≠ some i) :
    CleanInv (syncFileFS fs i b) :=
  clean_files h hi (fun V hV => ⟨V, view_syncFile hb hV, rfl, rfl⟩)

theorem clean_syncDir {x : DId} {k : Nat} (hk : k ≤ (fs.dirs x).pend.length) (h : CleanInv fs) :
    CleanInv (syncDirFS fs x k) := by
  intro y io il hy hd ho hl vo vl
  have hc : ∀ z, ((syncDirFS fs x k).dirs z).cache = (fs.dirs z).cache := by
    intro z; simp only [syncDirFS, FS.setDir]; split <;> simp_all
  rw [hc] at hd ho hl
  exact settled_of (h y io il hy hd ho hl vo vl) (fun V hV => ⟨V, view_syncDir hk hV, id, fun _ => rfl⟩) rfl rfl

theorem clean_syncParent {k : Nat} {Q : List POp} (hk : k ≤ fs.ppend.length) (hQ : Q = fs.ppend.drop k ∨ Q = [])
    (h : CleanInv fs) : CleanInv (syncParentFS fs k Q) := by
  intro y io il hy hd ho hl vo vl
  exact settled_of (h y io il hy hd ho hl vo vl) (fun V hV => ⟨V, view_syncParent hk hQ hV, id, fun _ => rfl⟩) rfl rfl

/-- A directory operation outside the cached store's directory. -/
theorem clean_dop_other {x : DId} {o : DOp} (h : CleanInv fs) (hx : fs.pcache .store ≠ some x) :
    CleanInv (fs.dop x o) := by
  intro y io il hy hd ho hl vo vl
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  have hc : ((fs.dop x o).dirs y).cache = (fs.dirs y).cache := by simp [FS.dop, FS.setDir, hyx]
  rw [hc] at hd ho hl
  refine settled_of (h y io il hy hd ho hl vo vl) (fun V hV => ?_) rfl rfl
  obtain ⟨W, hW, hp, hdy, -, -⟩ := view_dop_rel hV
  exact ⟨W, hW, fun e => hp ▸ e, fun _ => hdy y hyx⟩

theorem clean_create_other {x : DId} {f : Name} (h : CleanInv fs) (hb : Bnd fs) (hx : fs.pcache .store ≠ some x) :
    CleanInv (createFS fs x f) := by
  intro y io il hy hd ho hl vo vl
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  have hc : ((createFS fs x f).dirs y).cache = (fs.dirs y).cache := by simp [createFS, FS.dop, FS.setDir, hyx]
  rw [hc] at hd ho hl
  have hio : io ≠ fs.next := Nat.ne_of_lt (hb.ino _ (isView_k fs) y objF io ho)
  have hil : il ≠ fs.next := Nat.ne_of_lt (hb.ino _ (isView_k fs) y logF il hl)
  have fo : (createFS fs x f).files io = fs.files io := by simp [createFS, hio]
  have fl : (createFS fs x f).files il = fs.files il := by simp [createFS, hil]
  refine settled_of (h y io il hy hd ho hl (fo ▸ vo) (fl ▸ vl)) (fun V hV => ?_) fo fl
  obtain ⟨W, hW, hp, hdy, -, -⟩ := view_create hV
  exact ⟨W, hW, fun e => hp ▸ e, fun _ => hdy y hyx⟩

theorem clean_mkdir {d : DName} (hd : d ≠ .store) (h : CleanInv fs) (hb : Bnd fs) : CleanInv (mkdirFS fs d) := by
  have hs : (mkdirFS fs d).pcache .store = fs.pcache .store := by
    simp [mkdirFS, FS.pop, POp.apply, Ne.symm hd]
  intro y io il hy hdy ho hl vo vl
  rw [hs] at hy
  have hyn : y ≠ fs.dnext := Nat.ne_of_lt (hb.dir _ (isView_k fs) _ _ hy)
  have hc : ((mkdirFS fs d).dirs y).cache = (fs.dirs y).cache := by simp [mkdirFS, hyn]
  rw [hc] at hdy ho hl
  refine settled_of (h y io il hy hdy ho hl vo vl) (fun V hV => ?_) rfl rfl
  obtain ⟨W, hW, hp, hdd, -, -⟩ := view_mkdir hV
  refine ⟨W, hW, fun e => ?_, fun e => hdd y hyn⟩
  rcases hp with hp | hp <;> rw [hp]
  · exact e
  · simp [POp.apply, Ne.symm hd, e]

theorem clean_rm {d : DName} (hd : d ≠ .store) (h : CleanInv fs) : CleanInv (fs.pop (.rm d)) := by
  have hs : (fs.pop (.rm d)).pcache .store = fs.pcache .store := by
    simp [FS.pop, POp.apply, Ne.symm hd]
  intro y io il hy hdy ho hl vo vl
  rw [hs] at hy
  refine settled_of (h y io il hy hdy ho hl vo vl) (fun V hV => ?_) rfl rfl
  obtain ⟨W, hW, hp, hdd, -⟩ := view_pop_rel hV
  refine ⟨W, hW, fun e => ?_, fun _ => by rw [hdd]⟩
  rcases hp with hp | hp <;> rw [hp]
  · exact e
  · simp [POp.apply, Ne.symm hd, e]

end Mochi.Swap.Proof
