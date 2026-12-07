import Mochi.Swap.Proof.Boot

/-!
# Building the staging directory

From `mkdir s<n>` to its `fsyncdir`. Until `complete` is created, the staging
directory is not a source in any view, so nothing a boot reports changes. When
`complete` appears in a view, both data files are already durable and exact,
and every other staging index the view names is below `n`, so a boot from that
view takes `s<n>` and reports what recovery read.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps objF logF dirtyF valid Batch Obs)
open Mochi.Crash.Proof (GB OOK ROK PO PR readLog_nil persist_nil write_zero_nil applyDOps_snoc readLog_valid)
open Mochi.Impl (readLog frames Codec)

/-! ## The staging directory's contents -/

theorem stage_done (m : Ino) (j : Nat) :
    applyDOps ((stageOps m).take j) emptyDir doneF = if 4 ≤ j then some (m + 3) else none := by
  match j with
  | 0 | 1 | 2 | 3 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]
  | j + 4 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]

theorem stage_obj (m : Ino) (j : Nat) :
    applyDOps ((stageOps m).take j) emptyDir objF = if 2 ≤ j then some (m + 1) else none := by
  match j with
  | 0 | 1 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]
  | 2 | 3 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]
  | j + 4 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]

theorem stage_log (m : Ino) (j : Nat) :
    applyDOps ((stageOps m).take j) emptyDir logF = if 3 ≤ j then some (m + 2) else none := by
  match j with
  | 0 | 1 | 2 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]
  | 3 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]
  | j + 4 => simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]

/-- In every view the staging directory holds a prefix of its creates. -/
theorem dcx_stage {fs : FS} {x : DId} {m : Ino} {k : Nat} (hdur : (fs.dirs x).dur = emptyDir)
    (hpend : (fs.dirs x).pend = (stageOps m).take k)
    (hcache : (fs.dirs x).cache = applyDOps ((stageOps m).take k) emptyDir) {W : View} (hW : IsView fs W) :
    ∃ j, j ≤ k ∧ W.dc x = applyDOps ((stageOps m).take j) emptyDir := by
  rcases hW with rfl | ⟨-, hd, -⟩
  · exact ⟨k, Nat.le_refl _, hcache⟩
  · obtain ⟨j, -, e⟩ := hd x
    rw [hpend, hdur, List.take_take] at e
    exact ⟨min j k, Nat.min_le_right _ _, e⟩

/-! ## Views that agree on everything a boot reads -/

/-- Views that differ only in directory `x` (named only `s<n>`, a source in
neither) and in inodes only `x` names. -/
theorem obsEq_x {W V : View} {x : DId} {n : Nat} (hp : V.pc = W.pc) (hd : ∀ y, y ≠ x → V.dc y = W.dc y)
    (honly : ∀ d, W.pc d = some x → d = .stg n) (hW : ¬ hasDone W (.stg n)) (hV : ¬ hasDone V (.stg n))
    (hf : ∀ y f i, y ≠ x → W.dc y f = some i → V.fc i = W.fc i) : ObsEq W V := by
  have hino : ∀ d f, d ≠ .stg n → V.ino d f = W.ino d f := by
    intro d f hne
    simp only [View.ino, hp]
    cases h : W.pc d with
    | none => rfl
    | some y => simp only [Option.bind_some]; rw [hd y (fun e => hne (honly d (e ▸ h)))]
  refine ⟨by rw [hp], fun k => by rw [hp], fun k => ?_, fun d hrel => ?_⟩
  · by_cases hk : (DName.stg k) = .stg n
    · rw [hk]; exact ⟨fun h => absurd h hW, fun h => absurd h hV⟩
    · simp only [hasDone]; rw [hino _ _ hk]
  · have hne : d ≠ .stg n := by
      rintro rfl
      rcases hrel with h | h | ⟨_, h⟩
      · cases h
      · exact hV h
      · cases h
    have hc : ∀ f, cont V d f = cont W d f := by
      intro f; simp only [cont, hino d f hne]
      cases h : W.ino d f with
      | none => rfl
      | some i =>
        simp only []
        simp only [View.ino] at h
        cases hpd : W.pc d with
        | none => simp [hpd] at h
        | some y =>
          simp only [hpd, Option.bind_some] at h
          exact hf y f i (fun e => hne (honly d (e ▸ hpd))) h
    exact ⟨(hc _).symm, (hc _).symm⟩

/-- Views that differ in one inode, which is no name's `objects` or `log`. -/
theorem obsEq_fc {W V : View} {i : Ino} (hp : V.pc = W.pc) (hd : V.dc = W.dc)
    (hf : ∀ j, j ≠ i → V.fc j = W.fc j) (hi : ∀ d, W.ino d objF ≠ some i ∧ W.ino d logF ≠ some i) :
    ObsEq W V := by
  have hino : ∀ d f, V.ino d f = W.ino d f := by intro d f; simp [View.ino, hp, hd]
  refine ⟨by rw [hp], fun k => by rw [hp], fun k => by simp only [hasDone]; rw [hino], fun d _ => ?_⟩
  have hc : ∀ f, (f = objF ∨ f = logF) → cont V d f = cont W d f := by
    intro f hfl; simp only [cont, hino]
    cases h : W.ino d f with
    | none => rfl
    | some j =>
      simp only []
      have hne : j ≠ i := by
        intro e; subst e
        rcases hfl with rfl | rfl
        · exact (hi d).1 h
        · exact (hi d).2 h
      exact hf j hne
  exact ⟨(hc _ (Or.inl rfl)).symm, (hc _ (Or.inr rfl)).symm⟩

/-! ## `mkdir s<n>` -/

variable {p : Plat} {P Q : List Bytes → Prop} {G : GB} {F : List Bytes × List Bytes} {fs fs' : FS}
  {x : Call} {k : Ret → Ctl} {r : Ret}

theorem mk_other {pc : PDir} {d d' : DName} {y : DId} (h : d' ≠ d) : (POp.mk d y).apply pc d' = pc d' := by
  simp [POp.apply, h]

theorem obsEq_mk {W V : View} {n : Nat} {x : DId} (hWn : W.pc (.stg n) = none)
    (hp : V.pc = W.pc ∨ V.pc = (POp.mk (.stg n) x).apply W.pc) (hd : ∀ y, y ≠ x → V.dc y = W.dc y)
    (hnew : V.dc x = fun _ => none) (hf : V.fc = W.fc) (hx : ∀ d y, W.pc d = some y → y ≠ x) : ObsEq W V := by
  have hpo : ∀ d, d ≠ .stg n → V.pc d = W.pc d := by
    intro d hd; rcases hp with e | e <;> rw [e]; exact mk_other hd
  have hino : ∀ d f, d ≠ .stg n → V.ino d f = W.ino d f := by
    intro d f hne; simp only [View.ino, hpo d hne]
    cases h : W.pc d with
    | none => rfl
    | some y => simp only [Option.bind_some]; rw [hd y (hx d y h)]
  have hVn : ¬ hasDone V (.stg n) := by
    simp only [hasDone, View.ino]
    rcases hp with e | e <;> rw [e]
    · simp [hWn]
    · simp [POp.apply, hnew]
  have hWn' : ¬ hasDone W (.stg n) := by simp [hasDone, View.ino, hWn]
  refine ⟨by rw [hpo _ (by simp)], fun k => by rw [hpo _ (by simp)], fun k => ?_, fun d hrel => ?_⟩
  · by_cases hk : k = n
    · subst hk; exact ⟨fun h => absurd h hWn', fun h => absurd h hVn⟩
    · simp only [hasDone]; rw [hino _ _ (by simpa using hk)]
  · have hne : d ≠ .stg n := by
      rintro rfl
      rcases hrel with h | h | ⟨_, h⟩
      · cases h
      · exact hVn h
      · cases h
    exact ⟨by simp [cont, hino d _ hne, hf], by simp [cont, hino d _ hne, hf]⟩

theorem good_mkS {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.mkS l g co cl))
    (hn : walNext (.mkS l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, hrd, hv⟩ := hg
  rcases step_mkdir hs with ⟨rfl, hnone, rfl⟩ | ⟨hr, rfl⟩
  · have hdir : ∀ (W : View), IsView fs W → ∀ d y, W.pc d = some y → y ≠ fs.dnext :=
      fun W hW d y h => Nat.ne_of_lt (hb.dir W hW d y h)
    refine ⟨?_, bnd_mkdir hb, gen_mkdir hgen hb, clean_mkdir (by simp) hcl hb, fs.dnext, fs.next, ?_⟩
    · intro V hV o r hr
      obtain ⟨W, hW, hp, hd, hnew, hf⟩ := view_mkdir hV
      have hWn : W.pc (.stg (fresh l g)) = none := by
        cases e : W.pc (.stg (fresh l g)) with
        | none => rfl
        | some _ => exact absurd (hv W hW _ (by simp [e])) (Nat.lt_irrefl _)
      exact hok W hW o r (rep_obsEq (obsEq_mk hWn hp hd hnew hf (hdir W hW)) hr)
    · refine ⟨hrd, ⟨fun V hV j y hy => ?_, fun V hV y f i hy hi => ?_⟩, fun V hV d hd => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨W, hW, hp, -, -, -⟩ := view_mkdir hV
        rcases hp with e | e <;> rw [e] at hy
        · exact Or.inl (hv W hW j (by simp [hy]))
        · by_cases hj : j = fresh l g
          · subst hj; simp [POp.apply] at hy; exact Or.inr ⟨rfl, hy.symm⟩
          · rw [mk_other (by simpa using hj)] at hy; exact Or.inl (hv W hW j (by simp [hy]))
      · obtain ⟨W, hW, -, hd, -, -⟩ := view_mkdir hV
        rw [hd y hy] at hi; exact hb.ino W hW y f i hi
      · obtain ⟨W, hW, hp, -, -, -⟩ := view_mkdir hV
        rcases hp with e | e <;> rw [e] at hd
        · exact absurd rfl (hdir W hW d _ hd)
        · by_cases hdn : d = .stg (fresh l g)
          · exact hdn
          · rw [mk_other hdn] at hd; exact absurd rfl (hdir W hW d _ hd)
      · simp [mkdirFS, FS.pop, POp.apply]
      · simp only [mkdirFS, FS.pop]; rw [applyPOps_snoc]; simp [POp.apply]
      · simp only [mkdirFS, FS.pop, POp.apply]; rw [if_neg (by simp)]
        intro e; exact hdir _ (isView_k fs) _ _ e rfl
      · simp [mkdirFS, SDir.empty, emptyDir]; rfl
      · simp [mkdirFS, SDir.empty]
      · simp [mkdirFS, SDir.empty, applyDOps]; rfl
      · simp [mkdirFS, FS.pop]
  · dsimp only
    split
    · exact absurd rfl hr
    · exact good_stop hok hb hgen hcl

/-! ## The creates -/

theorem createFS_pcache {fs : FS} {x : DId} {f : Name} : (createFS fs x f).pcache = fs.pcache := rfl
theorem createFS_pdur {fs : FS} {x : DId} {f : Name} : (createFS fs x f).pdur = fs.pdur := rfl
theorem createFS_ppend {fs : FS} {x : DId} {f : Name} : (createFS fs x f).ppend = fs.ppend := rfl
theorem createFS_dirx {fs : FS} {x : DId} {f : Name} :
    (createFS fs x f).dirs x = ⟨(fs.dirs x).dur, (DOp.create f fs.next).apply (fs.dirs x).cache,
      (fs.dirs x).pend ++ [.create f fs.next]⟩ := by
  simp [createFS, FS.dop, FS.setDir]
theorem createFS_files {fs : FS} {x : DId} {f : Name} {i : Ino} (h : i ≠ fs.next) :
    (createFS fs x f).files i = fs.files i := by simp [createFS, h]

/-- In a view where `s<n>` holds `complete`, `s<n>` is directory `x`, which holds it. -/
theorem done_x {fs : FS} {n : Nat} {x : DId} {m : Ino} (hb : Base fs n x m) {W : View} (hW : IsView fs W)
    (h : hasDone W (.stg n)) : W.pc (.stg n) = some x ∧ W.dc x doneF ≠ none := by
  simp only [hasDone, View.ino] at h
  cases e : W.pc (.stg n) with
  | none => rw [e] at h; simp at h
  | some y =>
    rw [e] at h; simp only [Option.bind_some] at h
    rcases hb.below W hW n y e with h' | ⟨-, rfl⟩
    · exact absurd h' (Nat.lt_irrefl _)
    · exact ⟨rfl, h⟩

theorem stage_create {fs : FS} {n : Nat} {x : DId} {m : Ino} {k : Nat} {co cl : Bytes} {f : Name}
    (hk : (stageOps m)[k]? = some (.create f (m + k))) (hst : Stage P Q fs n x m k co cl) :
    Stage P Q (createFS fs x f) n x m (k + 1) co cl := by
  have htk : (stageOps m).take (k + 1) = (stageOps m).take k ++ [.create f (m + k)] := by
    rw [List.take_succ, hk]; rfl
  refine ⟨hst.ok, ⟨fun V hV j y hy => ?_, fun V hV y g i hy hi => ?_⟩, fun V hV d hd => ?_,
    hst.name, hst.full, hst.store, by rw [createFS_dirx]; exact hst.dur, ?_, ?_, ?_⟩
  · obtain ⟨W, hW, hp, -, -, -⟩ := view_create hV; exact hst.base.below W hW j y (hp ▸ hy)
  · obtain ⟨W, hW, -, hd, -, -⟩ := view_create hV; exact hst.base.inos W hW y g i hy (hd y hy ▸ hi)
  · obtain ⟨W, hW, hp, -, -, -⟩ := view_create hV; exact hst.only W hW d (hp ▸ hd)
  · rw [createFS_dirx]; simp only; rw [hst.pend, htk, hst.next]
  · rw [createFS_dirx]; simp only; rw [hst.cache, htk, applyDOps_snoc, hst.next]
  · change fs.next + 1 = m + (k + 1); rw [hst.next]; iomega

/-- A create in the staging directory before `complete`: every view reports as an old one. -/
theorem crashOK_create {fs : FS} {n : Nat} {x : DId} {m : Ino} {k : Nat} {co cl : Bytes} {f : Name}
    (hk3 : k ≤ 3) (hf : f ≠ doneF) (hst : Stage P Q fs n x m k co cl) (hok : CrashOKP P Q fs) :
    CrashOKP P Q (createFS fs x f) := by
  intro V hV o r hr
  obtain ⟨W, hW, hp, hd, hx, hfc⟩ := view_create hV
  obtain ⟨j, hj, hWx⟩ := dcx_stage hst.dur hst.pend hst.cache hW
  have hWd : W.dc x doneF = none := by rw [hWx, stage_done, if_neg (by iomega)]
  have hnW : ¬ hasDone W (.stg n) := fun h => (done_x hst.base hW h).2 hWd
  have hnV : ¬ hasDone V (.stg n) := by
    intro h
    simp only [hasDone, View.ino, hp] at h
    cases e : W.pc (.stg n) with
    | none => rw [e] at h; simp at h
    | some y =>
      rw [e] at h; simp only [Option.bind_some] at h
      rcases hst.base.below W hW n y e with h' | ⟨-, rfl⟩
      · exact absurd h' (Nat.lt_irrefl _)
      · rcases hx with e' | ⟨e', -⟩ <;> rw [e'] at h
        · exact h hWd
        · simp only [DOp.apply, if_neg (Ne.symm hf)] at h; exact h hWd
  refine hok W hW o r (rep_obsEq (obsEq_x hp hd (hst.only W hW) hnW hnV (fun y g i hy hi => ?_)) hr)
  have := hst.base.inos W hW y g i hy hi
  exact hfc i (by rw [hst.next]; iomega)

theorem good_create {l : List DName} {g : Nat} {co cl : Bytes} {k : Nat} {f : Name} {c' : Ctl}
    {fs : FS} {x : DId} {m : Ino}
    (hk : (stageOps m)[k]? = some (.create f (m + k))) (hk3 : k ≤ 3) (hf : f ≠ doneF)
    (hst : Stage P Q fs (fresh l g) x m k co cl)
    (hglob : CrashOKP P Q fs ∧ Bnd fs ∧ GenInv fs ∧ CleanInv fs)
    (hc' : ∀ fs', Stage P Q fs' (fresh l g) x m (k + 1) co cl → fs' = createFS fs x f → CtlInv P Q G F fs' c')
    {r : Ret} {fs' : FS} (hs : Step p fs (.create (.stg (fresh l g)) f) r fs') :
    (r = .ok ∧ Good P Q G F fs' c') ∨ (r ≠ .ok ∧ Good P Q G F fs' .stop) := by
  obtain ⟨hok, hb, hgen, hcl⟩ := hglob
  rcases step_create hs with ⟨rfl, y, hy, -, rfl⟩ | ⟨hr, rfl⟩
  · rw [hst.name] at hy; cases hy
    exact Or.inl ⟨rfl, crashOK_create hk3 hf hst hok, bnd_create hb, gen_create hgen hb (fun h => absurd h hst.store),
      clean_create_other hcl hb hst.store, hc' _ (stage_create hk hst) rfl⟩
  · exact Or.inr ⟨hr, good_stop hok hb hgen hcl⟩

theorem good_crD {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.crD l g co cl))
    (hn : walNext (.crD l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst⟩ := hg
  rcases good_create (k := 0) (c' := .crO l g co cl) (by simp [stageOps]) (by omega) (by decide) hst
    ⟨hok, hb, hgen, hcl⟩ (fun _ h _ => ⟨y, m, h⟩) hs with ⟨rfl, h⟩ | ⟨hr, h⟩
  · exact h
  · cases r <;> first | exact absurd rfl hr | exact h

theorem good_crO {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.crO l g co cl))
    (hn : walNext (.crO l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst⟩ := hg
  rcases good_create (k := 1) (c' := .crL l g co cl) (by simp [stageOps]) (by omega) (by decide) hst
    ⟨hok, hb, hgen, hcl⟩ (fun _ h e => ⟨y, m, h, by subst e; simp [createFS, hst.next]⟩) hs with ⟨rfl, h⟩ | ⟨hr, h⟩
  · exact h
  · cases r <;> first | exact absurd rfl hr | exact h

theorem good_crL {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.crL l g co cl))
    (hn : walNext (.crL l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo⟩ := hg
  rcases good_create (k := 2) (c' := .wrO l g co cl) (by simp [stageOps]) (by omega) (by decide) hst
    ⟨hok, hb, hgen, hcl⟩ (fun _ h e => ⟨y, m, h, by
      subst e; rw [createFS_files (by rw [hst.next]; iomega)]; exact hfo, by
      subst e; simp [createFS, hst.next]⟩) hs with ⟨rfl, h⟩ | ⟨hr, h⟩
  · exact h
  · cases r <;> first | exact absurd rfl hr | exact h

/-! ## Writes and syncs of the staging files -/

theorem stage_same {fs fs' : FS} {n : Nat} {x : DId} {m : Ino} {k : Nat} {co cl : Bytes}
    (hst : Stage P Q fs n x m k co cl) (hv : ∀ V, IsView fs' V → ∃ W, IsView fs W ∧ V.pc = W.pc ∧ V.dc = W.dc)
    (hp : fs'.pcache = fs.pcache) (hpd : fs'.pdur = fs.pdur) (hpp : fs'.ppend = fs.ppend)
    (hd : fs'.dirs = fs.dirs) (hn : fs'.next = fs.next) : Stage P Q fs' n x m k co cl := by
  refine ⟨hst.ok, ⟨fun V hV j y hy => ?_, fun V hV y g i hy hi => ?_⟩, fun V hV d hd' => ?_,
    hp ▸ hst.name, by rw [hpd, hpp]; exact hst.full, hp ▸ hst.store, hd ▸ hst.dur, hd ▸ hst.pend,
    hd ▸ hst.cache, hn ▸ hst.next⟩
  · obtain ⟨W, hW, e, -⟩ := hv V hV; exact hst.base.below W hW j y (e ▸ hy)
  · obtain ⟨W, hW, -, e⟩ := hv V hV; exact hst.base.inos W hW y g i hy (e ▸ hi)
  · obtain ⟨W, hW, e, -⟩ := hv V hV; exact hst.only W hW d (e ▸ hd')

/-- The cached store does not name any inode `≥ m`. -/
theorem store_below {fs : FS} {n : Nat} {x : DId} {m : Ino} {k : Nat} {co cl : Bytes}
    (hst : Stage P Q fs n x m k co cl) {z : DId} (hz : fs.pcache .store = some z) {f : Name} {i : Ino}
    (hi : (fs.dirs z).cache f = some i) : i < m :=
  hst.base.inos _ (isView_k fs) z f i (fun e => hst.store (e ▸ hz)) hi

theorem stage_glob_fileOp {fs : FS} {n : Nat} {x : DId} {m : Ino} {k : Nat} {co cl : Bytes} {i : Ino} {op : FOp}
    (hst : Stage P Q fs n x m k co cl) (him : m ≤ i) (hb : Bnd fs) (hgen : GenInv fs) (hcl : CleanInv fs) :
    Bnd (fileOpFS fs i op) ∧ GenInv (fileOpFS fs i op) ∧ CleanInv (fileOpFS fs i op) := by
  refine ⟨bnd_fileOp hb, gen_fileOp hgen ?_, clean_fileOp hcl ?_⟩
  · intro h
    simp only [View.ino, kview] at h
    cases hz : fs.pcache .store with
    | none => rw [hz] at h; cases h
    | some z =>
      rw [hz] at h; simp only [Option.bind_some] at h
      have := store_below hst hz h; iomega
  · intro z hz _
    exact ⟨fun h => by have := store_below hst hz h; iomega, fun h => by have := store_below hst hz h; iomega⟩

theorem stage_glob_sync {fs : FS} {n : Nat} {x : DId} {m : Ino} {k : Nat} {co cl : Bytes} {i : Ino} {b : Bytes}
    (hst : Stage P Q fs n x m k co cl) (him : m ≤ i) (hp : Persist (fs.files i).dur (fs.files i).pend b)
    (hok : CrashOKP P Q fs) (hb : Bnd fs) (hgen : GenInv fs) (hcl : CleanInv fs) :
    CrashOKP P Q (syncFileFS fs i b) ∧ Bnd (syncFileFS fs i b) ∧ GenInv (syncFileFS fs i b) ∧
      CleanInv (syncFileFS fs i b) :=
  ⟨crashOK_narrow hok (fun V hV => view_syncFile hp hV), bnd_syncFile hp hb, gen_syncFile hp hgen,
    clean_syncFile hp hcl (fun z hz _ => ⟨fun h => by have := store_below hst hz h; iomega,
      fun h => by have := store_below hst hz h; iomega⟩)⟩

/-- A write to a staging data file before `complete`: every view reports as an old one. -/
theorem crashOK_fileOp {fs : FS} {n : Nat} {x : DId} {m : Ino} {k : Nat} {co cl : Bytes} {i : Ino} {op : FOp}
    (hk3 : k ≤ 3) (hst : Stage P Q fs n x m k co cl) (him : m ≤ i) (hok : CrashOKP P Q fs) :
    CrashOKP P Q (fileOpFS fs i op) := by
  intro V hV o r hr
  obtain ⟨W, hW, hp, hd, hf, -⟩ := view_fileOp_rel hV
  obtain ⟨j, hj, hWx⟩ := dcx_stage hst.dur hst.pend hst.cache hW
  have hWd : W.dc x doneF = none := by rw [hWx, stage_done, if_neg (by iomega)]
  have hnW : ¬ hasDone W (.stg n) := fun h => (done_x hst.base hW h).2 hWd
  have hnV : ¬ hasDone V (.stg n) := by
    simp only [hasDone, View.ino, hp, hd]; exact hnW
  refine hok W hW o r (rep_obsEq (obsEq_x hp (fun y _ => by rw [hd]) (hst.only W hW) hnW hnV
    (fun y g i' hy hi => hf i' ?_)) hr)
  have := hst.base.inos W hW y g i' hy hi; iomega

theorem fileOpFS_files {fs : FS} {i j : Ino} {op : FOp} (h : j ≠ i) : (fileOpFS fs i op).files j = fs.files j := by
  simp [fileOpFS, FS.setFile, h]

theorem syncFileFS_files {fs : FS} {i j : Ino} {b : Bytes} (h : j ≠ i) : (syncFileFS fs i b).files j = fs.files j := by
  simp [syncFileFS, FS.setFile, h]

theorem stage_cache3 {fs : FS} {n : Nat} {x : DId} {m : Ino} {co cl : Bytes} (hst : Stage P Q fs n x m 3 co cl) :
    (fs.dirs x).cache objF = some (m + 1) ∧ (fs.dirs x).cache logF = some (m + 2) := by
  rw [hst.cache, stage_obj, stage_log]; simp

theorem stage_cache4 {fs : FS} {n : Nat} {x : DId} {m : Ino} {co cl : Bytes} (hst : Stage P Q fs n x m 4 co cl) :
    (fs.dirs x).cache objF = some (m + 1) ∧ (fs.dirs x).cache logF = some (m + 2) ∧
      (fs.dirs x).cache doneF = some (m + 3) := by
  rw [hst.cache, stage_obj, stage_log, stage_done]; simp

/-- A write of a whole data file into the staging directory (`wrO`, `wrL`). -/
theorem good_wr {l : List DName} {g : Nat} {co cl : Bytes} {f : Name} {d : Bytes} {i : Ino} {c' : Ctl}
    {fs : FS} {y : DId} {m : Ino}
    (hst : Stage P Q fs (fresh l g) y m 3 co cl) (hglob : CrashOKP P Q fs ∧ Bnd fs ∧ GenInv fs ∧ CleanInv fs)
    (hfi : (fs.dirs y).cache f = some i) (him : m ≤ i) (hempty : fs.files i = File.empty)
    (hc' : Stage P Q (fileOpFS fs i (.write 0 d)) (fresh l g) y m 3 co cl →
      (fileOpFS fs i (.write 0 d)).files i = ⟨[], d, [.write 0 d]⟩ → CtlInv P Q G F (fileOpFS fs i (.write 0 d)) c')
    {r : Ret} {fs' : FS} (hs : Step p fs (.write (.stg (fresh l g)) f 0 d) r fs') :
    (r = .wrote d.length ∧ Good P Q G F fs' c') ∨ ((∀ j, r ≠ .wrote j) ∧ Good P Q G F fs' .stop) := by
  obtain ⟨hok, hb, hgen, hcl⟩ := hglob
  rcases step_write hs with ⟨y', i', j, hy', hi', hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hst.name] at hy'; cases hy'; rw [hfi] at hi'; cases hi'
    obtain ⟨h2, h3, h4⟩ := stage_glob_fileOp (op := .write 0 (d.take j)) hst him hb hgen hcl
    have h1 := crashOK_fileOp (op := .write 0 (d.take j)) (Nat.le_refl _) hst him hok
    by_cases hjl : j = d.length
    · subst hjl
      left; refine ⟨by simp [writeRet], ?_⟩
      rw [List.take_length] at h1 h2 h3 h4 ⊢
      refine ⟨h1, h2, h3, h4, hc' (stage_same hst (fun V hV => by
        obtain ⟨W, hW, a, b, -⟩ := view_fileOp_rel hV; exact ⟨W, hW, a, b⟩) rfl rfl rfl rfl rfl) ?_⟩
      simp only [fileOpFS, FS.setFile, ↓reduceIte, hempty, File.empty, write_zero_nil, List.nil_append]
    · right; refine ⟨fun j' => by simp [writeRet, hjl], h1, h2, h3, h4, trivial⟩
  · exact Or.inr ⟨fun _ => by simp, good_stop hok hb hgen hcl⟩
  · exact Or.inr ⟨fun _ => by simp, good_stop hok hb hgen hcl⟩

theorem good_wrO {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.wrO l g co cl))
    (hn : walNext (.wrO l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo, hfl⟩ := hg
  rcases good_wr (c' := .syO l g co cl) hst ⟨hok, hb, hgen, hcl⟩ (stage_cache3 hst).1 (by iomega) hfo
      (fun h1 h2 => ⟨y, m, h1, h2, by rw [fileOpFS_files (by iomega)]; exact hfl⟩) hs with ⟨rfl, h⟩ | ⟨hr, h⟩
  · exact h
  · cases r <;> first | exact absurd rfl (hr _) | exact h

theorem good_wrL {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.wrL l g co cl))
    (hn : walNext (.wrL l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo, hfl⟩ := hg
  rcases good_wr (c' := .syL l g co cl) hst ⟨hok, hb, hgen, hcl⟩ (stage_cache3 hst).2 (by iomega) hfl
      (fun h1 h2 => ⟨y, m, h1, by rw [fileOpFS_files (by iomega)]; exact hfo, h2⟩) hs with ⟨rfl, h⟩ | ⟨hr, h⟩
  · exact h
  · cases r <;> first | exact absurd rfl (hr _) | exact h

/-- An `fsync` of a staging data file just written (`syO`, `syL`). -/
theorem good_sy {l : List DName} {g : Nat} {co cl : Bytes} {f : Name} {d : Bytes} {i : Ino} {c' : Ctl}
    {fs : FS} {y : DId} {m : Ino} {k : Nat}
    (hst : Stage P Q fs (fresh l g) y m k co cl) (hglob : CrashOKP P Q fs ∧ Bnd fs ∧ GenInv fs ∧ CleanInv fs)
    (hfi : (fs.dirs y).cache f = some i) (him : m ≤ i) (hfile : fs.files i = ⟨[], d, [.write 0 d]⟩)
    (hc' : Stage P Q (syncFileFS fs i d) (fresh l g) y m k co cl →
      (syncFileFS fs i d).files i = exactF d → CtlInv P Q G F (syncFileFS fs i d) c')
    {r : Ret} {fs' : FS} (hs : Step p fs (.fsync (.stg (fresh l g)) f) r fs') :
    (r = .ok ∧ Good P Q G F fs' c') ∨ (r ≠ .ok ∧ Good P Q G F fs' .stop) := by
  obtain ⟨hok, hb, hgen, hcl⟩ := hglob
  rcases step_fsync hs with ⟨y', i', b, hy', hi', hp, rfl, hr⟩ | ⟨rfl, rfl⟩
  · rw [hst.name] at hy'; cases hy'; rw [hfi] at hi'; cases hi'
    obtain ⟨h1, h2, h3, h4⟩ := stage_glob_sync hst him hp hok hb hgen hcl
    by_cases hro : r = .ok
    · subst hro
      have hb' : b = d := by rw [hr rfl, hfile]; simp [Mochi.Crash.applyOps, write_zero_nil]
      subst hb'
      refine Or.inl ⟨rfl, h1, h2, h3, h4, hc' (stage_same hst (fun V hV => ⟨V, view_syncFile hp hV, rfl, rfl⟩)
        rfl rfl rfl rfl rfl) ?_⟩
      simp [syncFileFS, FS.setFile, hfile, exactF]
    · exact Or.inr ⟨hro, h1, h2, h3, h4, trivial⟩
  · exact Or.inr ⟨by simp, good_stop hok hb hgen hcl⟩

theorem good_syO {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.syO l g co cl))
    (hn : walNext (.syO l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo, hfl⟩ := hg
  rcases good_sy (c' := .wrL l g co cl) hst ⟨hok, hb, hgen, hcl⟩ (stage_cache3 hst).1 (by iomega) hfo
      (fun h1 h2 => ⟨y, m, h1, h2, by rw [syncFileFS_files (by iomega)]; exact hfl⟩) hs with ⟨rfl, h⟩ | ⟨hr, h⟩
  · exact h
  · cases r <;> first | exact absurd rfl hr | exact h

theorem good_syL {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.syL l g co cl))
    (hn : walNext (.syL l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo, hfl⟩ := hg
  rcases good_sy (c' := .crC l g co cl) hst ⟨hok, hb, hgen, hcl⟩ (stage_cache3 hst).2 (by iomega) hfl
      (fun h1 h2 => ⟨y, m, h1, by rw [syncFileFS_files (by iomega)]; exact hfo, h2⟩) hs with ⟨rfl, h⟩ | ⟨hr, h⟩
  · exact h
  · cases r <;> first | exact absurd rfl hr | exact h

/-! ## `complete` -/

theorem fileRd_exact {fs : FS} {i : Ino} {C b : Bytes} (h : fs.files i = exactF C) (hb : FileRd fs i b) : b = C := by
  rcases hb with e | e
  · rw [e, h]; rfl
  · rw [h] at e; exact persist_nil.1 e

theorem stage_full4 (m : Ino) : (stageOps m).take 4 = stageOps m := by simp [stageOps]

theorem stage_snoc3 (m : Ino) : applyDOps (stageOps m) emptyDir =
    (DOp.create doneF (m + 3)).apply (applyDOps ((stageOps m).take 3) emptyDir) := by
  simp [stageOps, applyDOps]

theorem stage_all_obj (m : Ino) : applyDOps (stageOps m) emptyDir objF = some (m + 1) := by
  rw [← stage_full4, stage_obj]; simp

theorem stage_all_log (m : Ino) : applyDOps (stageOps m) emptyDir logF = some (m + 2) := by
  rw [← stage_full4, stage_log]; simp

theorem stage_all_done (m : Ino) : applyDOps (stageOps m) emptyDir doneF = some (m + 3) := by
  rw [← stage_full4, stage_done]; simp

theorem crashOK_done {fs : FS} {n : Nat} {x : DId} {m : Ino} {co cl : Bytes}
    (hst : Stage P Q fs n x m 3 co cl) (hfo : fs.files (m + 1) = exactF (valid co))
    (hfl : fs.files (m + 2) = exactF (valid cl)) (hok : CrashOKP P Q fs) :
    CrashOKP P Q (createFS fs x doneF) := by
  intro V hV o r hr
  obtain ⟨W, hW, hp, hd, hx, hfc⟩ := view_create hV
  obtain ⟨j, hj, hWx⟩ := dcx_stage hst.dur hst.pend hst.cache hW
  have hWd : W.dc x doneF = none := by rw [hWx, stage_done, if_neg (by iomega)]
  have hnW : ¬ hasDone W (.stg n) := fun h => (done_x hst.base hW h).2 hWd
  have hnext : fs.next = m + 3 := hst.next
  by_cases hV' : hasDone V (.stg n)
  · -- `s<n>` holds `complete` in this view: it is the full staging directory
    have hWn : W.pc (.stg n) = some x := by
      simp only [hasDone, View.ino, hp] at hV'
      cases e : W.pc (.stg n) with
      | none => rw [e] at hV'; simp at hV'
      | some y =>
        rcases hst.base.below W hW n y e with h' | ⟨-, rfl⟩
        · exact absurd h' (Nat.lt_irrefl _)
        · rfl
    have hVx : V.dc x = applyDOps (stageOps m) emptyDir := by
      have hVd : V.dc x doneF ≠ none := by simpa [hasDone, View.ino, hp, hWn] using hV'
      rcases hx with e | ⟨e, e'⟩
      · rw [e] at hVd; exact absurd hWd hVd
      · have h3 : W.dc x = applyDOps ((stageOps m).take 3) emptyDir := by
          rcases e' with e' | e'
          · rw [e', hst.cache]
          · rw [e', hst.pend, hst.dur]
        rw [e, h3, hnext, stage_snoc3]
    have hfo' : V.fc (m + 1) = valid co := by
      rw [hfc _ (by rw [hnext]; iomega)]; exact fileRd_exact hfo (isView_fc hW _)
    have hfl' : V.fc (m + 2) = valid cl := by
      rw [hfc _ (by rw [hnext]; iomega)]; exact fileRd_exact hfl (isView_fc hW _)
    by_cases hs : V.pc .store = none
    · obtain ⟨rfl, rfl⟩ := rep_stg hs hV' (fun j' hj' => by
        simp only [hasDone, View.ino, hp] at hj'
        cases e : W.pc (.stg j') with
        | none => rw [e] at hj'; simp at hj'
        | some y =>
          rcases hst.base.below W hW j' y e with h' | ⟨h', -⟩
          · exact Nat.le_of_lt h'
          · exact Nat.le_of_eq h') hr
      have e1 : cont V (.stg n) objF = valid co := by
        simp only [cont, View.ino, hp, hWn, Option.bind_some, hVx, stage_all_obj]; exact hfo'
      have e2 : cont V (.stg n) logF = valid cl := by
        simp only [cont, View.ino, hp, hWn, Option.bind_some, hVx, stage_all_log]; exact hfl'
      rw [e1, e2, readLog_valid, readLog_valid]; exact hst.ok
    · -- `.mochi` is present: the report is the old one
      obtain ⟨rfl, rfl⟩ := rep_store hs hr
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hs
      have hzx : z ≠ x := fun e => by
        have := hst.only W hW .store (by rw [← hp, hz, e]); cases this
      have hc : ∀ f, cont V .store f = cont W .store f := by
        intro f
        simp only [cont, View.ino, hz, ← hp, Option.bind_some, hd z hzx]
        rw [hp] at hz
        cases e : W.dc z f with
        | none => rfl
        | some i =>
          simp only []
          have := hst.base.inos W hW z f i hzx e
          exact hfc i (by rw [hnext]; iomega)
      rw [hc, hc]; exact hok W hW _ _ (rep_cand (.store (by rw [← hp]; exact hs)))
  · refine hok W hW o r (rep_obsEq (obsEq_x hp hd (hst.only W hW) hnW hV' (fun y g i hy hi => hfc i ?_)) hr)
    have := hst.base.inos W hW y g i hy hi; rw [hnext]; iomega

theorem good_crC {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.crC l g co cl))
    (hn : walNext (.crC l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo, hfl⟩ := hg
  rcases step_create hs with ⟨rfl, y', hy, -, rfl⟩ | ⟨hr, rfl⟩
  · rw [hst.name] at hy; cases hy
    have hst' := stage_create (f := doneF) (k := 3) (by simp [stageOps]) hst
    have hnext : fs.next = m + 3 := hst.next
    refine ⟨crashOK_done hst hfo hfl hok, bnd_create hb, gen_create hgen hb (fun h => absurd h hst.store),
      clean_create_other hcl hb hst.store, y, m, hst', ?_, ?_, ?_⟩
    · rw [createFS_files (by rw [hnext]; iomega)]; exact hfo
    · rw [createFS_files (by rw [hnext]; iomega)]; exact hfl
    · simp [createFS, hnext]
  · cases r <;> first | exact absurd rfl hr | exact good_stop hok hb hgen hcl

theorem good_wrC {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.wrC l g co cl))
    (hn : walNext (.wrC l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo, hfl, hfc⟩ := hg
  have hstop : ∀ fs₁, fs₁ = fs → Good P Q G F fs₁ .stop := fun _ e => e ▸ good_stop hok hb hgen hcl
  rcases step_write hs with ⟨y', i', j, hy', hi', hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hst.name] at hy'; cases hy'; rw [(stage_cache4 hst).2.2] at hi'; cases hi'
    obtain ⟨h2, h3, h4⟩ := stage_glob_fileOp (i := m + 3) (op := .write 0 ((Codec.encNat (fresh l g)).take j)) hst
      (by iomega) hb hgen hcl
    have h1 : CrashOKP P Q (fileOpFS fs (m + 3) (.write 0 ((Codec.encNat (fresh l g)).take j))) := by
      intro V hV o r hr
      obtain ⟨W, hW, hp, hd, hf, -⟩ := view_fileOp_rel hV
      refine hok W hW o r (rep_obsEq (obsEq_fc hp hd hf (fun d => ?_)) hr)
      simp only [View.ino]
      cases e : W.pc d with
      | none => simp
      | some z =>
        simp only [Option.bind_some]
        by_cases hz : z = y
        · subst hz
          obtain ⟨j', -, hWx⟩ := dcx_stage hst.dur hst.pend hst.cache hW
          rw [hWx, stage_obj, stage_log]
          constructor
          · split
            · simp only [ne_eq, Option.some.injEq]; iomega
            · simp
          · split
            · simp only [ne_eq, Option.some.injEq]; iomega
            · simp
        · constructor
          · intro h; have := hst.base.inos W hW z objF _ hz h; iomega
          · intro h; have := hst.base.inos W hW z logF _ hz h; iomega
    unfold writeRet; split
    · rename_i hjl; subst hjl
      rw [List.take_length] at h1 h2 h3 h4 ⊢
      refine ⟨h1, h2, h3, h4, y, m, stage_same hst (fun V hV => by
        obtain ⟨W, hW, a, b, -⟩ := view_fileOp_rel hV; exact ⟨W, hW, a, b⟩) rfl rfl rfl rfl rfl, ?_, ?_, ?_⟩
      · rw [fileOpFS_files (by iomega)]; exact hfo
      · rw [fileOpFS_files (by iomega)]; exact hfl
      · simp [fileOpFS, FS.setFile, hfc, File.empty, write_zero_nil]
    · exact ⟨h1, h2, h3, h4, trivial⟩
  · exact hstop _ rfl
  · exact hstop _ rfl

theorem good_syS {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.syS l g co cl))
    (hn : walNext (.syS l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hst, hfo, hfl, hfc⟩ := hg
  rcases step_fsyncdir hs with ⟨y', k', hy', hk', rfl, hr⟩ | ⟨rfl, rfl⟩
  · rw [hst.name] at hy'; cases hy'
    have h1 := crashOK_narrow hok (fun V hV => view_syncDir hk' hV)
    have h2 := bnd_syncDir hk' hb
    have h3 := gen_syncDir hk' hgen
    have h4 := clean_syncDir hk' hcl
    by_cases hro : r = .ok
    · subst hro
      have hk4 : k' = 4 := by simp [hr rfl, hst.pend, stageOps]
      subst hk4
      have hdir : (syncDirFS fs y 4).dirs y =
          ⟨applyDOps (stageOps m) emptyDir, applyDOps (stageOps m) emptyDir, []⟩ := by
        simp only [syncDirFS, FS.setDir, ↓reduceIte, hst.pend, hst.dur, hst.cache, stage_full4]
      have hsd : Staged P Q (syncDirFS fs y 4) (fresh l g) y m co cl :=
        ⟨hst.ok, ⟨fun V hV => hst.base.below V (view_syncDir hk' hV),
          fun V hV => hst.base.inos V (view_syncDir hk' hV)⟩, hdir, hfo, hfl, hfc, hst.next⟩
      have hrest : (∀ V, IsView (syncDirFS fs y 4) V → ∀ d, V.pc d = some y → d = .stg (fresh l g)) ∧
          (syncDirFS fs y 4).pcache (.stg (fresh l g)) = some y ∧
          applyPOps (syncDirFS fs y 4).ppend (syncDirFS fs y 4).pdur (.stg (fresh l g)) = some y ∧
          (syncDirFS fs y 4).pcache .store ≠ some y :=
        ⟨fun V hV => hst.only V (view_syncDir hk' hV), hst.name, hst.full, hst.store⟩
      show Good P Q G F (syncDirFS fs y 4)
        (if DName.store ∈ l then Ctl.mvM l g co cl else Ctl.mvS l g co cl)
      split
      · exact ⟨h1, h2, h3, h4, y, m, hsd, hrest⟩
      · exact ⟨h1, h2, h3, h4, y, m, hsd, hrest⟩
    · cases r <;> first | exact absurd rfl hro | exact ⟨h1, h2, h3, h4, trivial⟩
  · exact good_stop hok hb hgen hcl

end Mochi.Swap.Proof
