import Mochi.Swap.Proof.Stage

/-!
# The swap and the cleanup

`mvM` renames `.mochi` to `o<n>`: a view where that is persisted has no
`.mochi`, but it has the complete, durable `s<n>`, above every other staging
index, so a boot reports what recovery read. `mvS` renames `s<n>` to `.mochi`:
a view with it reports the same. After the parent's `fsync`, `.mochi` is the new
directory in every view (`Done`), which gives `CrashOKP`, `GenInv` and
`CleanInv` outright; the cleanup touches other directories only.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps objF logF dirtyF valid Batch Obs)
open Mochi.Crash.Proof (GB OOK ROK PO PR readLog_nil persist_nil readLog_valid)
open Mochi.Impl (readLog frames Codec)

variable {p : Plat} {P Q : List Bytes → Prop} {G : GB} {F : List Bytes × List Bytes} {fs fs' : FS}
  {x : Call} {k : Ret → Ctl} {r : Ret}

theorem genOf_encNat (n : Nat) : genOf (Codec.encNat n) = n := by
  have := Codec.decNat_encNat n []
  simp only [List.append_nil] at this
  simp [genOf, this]

theorem stage_all_dirty (m : Ino) : applyDOps (stageOps m) emptyDir dirtyF = some m := by
  simp [stageOps, applyDOps, DOp.apply, emptyDir, dirtyF, objF, logF, doneF]

/-- In every view the staged directory is exactly its durable contents. -/
theorem dcx_staged {fs : FS} {n : Nat} {x : DId} {m : Ino} {co cl : Bytes} (hs : Staged P Q fs n x m co cl)
    {W : View} (hW : IsView fs W) : W.dc x = applyDOps (stageOps m) emptyDir := by
  rcases hW with rfl | ⟨-, hd, -⟩
  · show (fs.dirs x).cache = _; rw [hs.dir]
  · obtain ⟨j, -, e⟩ := hd x; rw [e, hs.dir]; simp [applyDOps]

/-- A view that takes the staged directory as its source reports what recovery read. -/
theorem rep_staged {fs : FS} {n : Nat} {x : DId} {m : Ino} {co cl : Bytes} (hs : Staged P Q fs n x m co cl)
    {V W : View} (hW : IsView fs W) (hdc : V.dc x = W.dc x) (hfo : V.fc (m + 1) = W.fc (m + 1))
    (hfl : V.fc (m + 2) = W.fc (m + 2)) (d : DName) (hd : V.pc d = some x) {o r : List Bytes}
    (hr : o = readLog (cont V d objF) ∧ r = readLog (cont V d logF)) : P o ∧ Q r := by
  obtain ⟨rfl, rfl⟩ := hr
  have hx := dcx_staged hs hW
  have e1 : cont V d objF = valid co := by
    simp only [cont, View.ino, hd, Option.bind_some, hdc, hx, stage_all_obj, hfo]
    exact fileRd_exact hs.fo (isView_fc hW _)
  have e2 : cont V d logF = valid cl := by
    simp only [cont, View.ino, hd, Option.bind_some, hdc, hx, stage_all_log, hfl]
    exact fileRd_exact hs.fl (isView_fc hW _)
  rw [e1, e2, readLog_valid, readLog_valid]; exact hs.ok

theorem hasDone_staged {fs : FS} {n : Nat} {x : DId} {m : Ino} {co cl : Bytes} (hs : Staged P Q fs n x m co cl)
    {V W : View} (hW : IsView fs W) (hdc : V.dc x = W.dc x) (hd : V.pc (.stg n) = some x) :
    hasDone V (.stg n) := by
  simp [hasDone, View.ino, hd, hdc, dcx_staged hs hW, stage_all_done]

theorem mv_stg_store {pc : PDir} {a b : DName} {j : Nat} (ha : a ≠ .stg j) (hb : b ≠ .stg j) :
    (POp.mv a b).apply pc (.stg j) = pc (.stg j) := by
  cases h : pc a <;> simp [POp.apply, h, Ne.symm ha, Ne.symm hb]

theorem good_mvM {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.mvM l g co cl))
    (hn : walNext (.mvM l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hsd, honly, hname, hfull, hst⟩ := hg
  rcases step_renamedir hs with ⟨rfl, ⟨z, hz⟩, hO, rfl⟩ | ⟨hr, rfl⟩
  · have hzy : z ≠ y := fun e => hst (e ▸ hz)
    let o := POp.mv .store (.old (fresh l g))
    have hstg : ∀ (pc : PDir) j, o.apply pc (.stg j) = pc (.stg j) := fun pc j => mv_stg_store (by simp) (by simp)
    -- the views after the rename
    have hviews : ∀ V, IsView (fs.pop o) V → ∃ W, IsView fs W ∧ V.dc = W.dc ∧ V.fc = W.fc ∧
        (V.pc = W.pc ∨ (V.pc = o.apply W.pc ∧ W.pc (.stg (fresh l g)) = some y)) := by
      intro V hV
      rcases view_pop' hV with rfl | ⟨W, hW, rfl | ⟨e, rfl⟩⟩
      · exact ⟨kview fs, isView_k fs, rfl, rfl, Or.inr ⟨rfl, hname⟩⟩
      · exact ⟨V, Or.inr hW, rfl, rfl, Or.inl rfl⟩
      · exact ⟨W, Or.inr hW, rfl, rfl, Or.inr ⟨rfl, by rw [e]; exact hfull⟩⟩
    have hbelow : ∀ V, IsView (fs.pop o) V → ∀ j w, V.pc (.stg j) = some w →
        j < fresh l g ∨ (j = fresh l g ∧ w = y) := by
      intro V hV j w h
      obtain ⟨W, hW, -, -, e | ⟨e, -⟩⟩ := hviews V hV <;> rw [e] at h
      · exact hsd.base.below W hW j w h
      · rw [hstg] at h; exact hsd.base.below W hW j w h
    refine ⟨?_, bnd_pop (pop_mv_ok _ _) hb, ?_, ?_, y, m, ⟨hsd.ok, ⟨hbelow, fun V hV w f i hw hi => ?_⟩,
      hsd.dir, hsd.fo, hsd.fl, hsd.fc, hsd.next⟩, fun V hV d hd => ?_,
      by show o.apply fs.pcache _ = _; rw [hstg]; exact hname, ?_, by simp [FS.pop, o, POp.apply, hz]⟩
    · -- every view reports as an old one, or takes `s<n>`
      intro V hV o' r' hr
      obtain ⟨W, hW, hdc, hfc, e | ⟨e, hWn⟩⟩ := hviews V hV
      · have : V = W := by cases V; cases W; simp_all
        subst this; exact hok V hW o' r' hr
      · cases hWs : W.pc .store with
        | none =>
          have : V = W := by
            cases V; cases W; simp only [View.mk.injEq] at *
            refine ⟨?_, hdc, hfc⟩; rw [e]; simp [o, POp.apply, hWs]
          subst this; exact hok V hW o' r' hr
        | some w =>
          have hVs : V.pc .store = none := by rw [e]; simp [o, POp.apply, hWs]
          have hVn : V.pc (.stg (fresh l g)) = some y := by rw [e, hstg, hWn]
          have hdc' : V.dc y = W.dc y := by rw [hdc]
          exact rep_staged hsd hW hdc' (by rw [hfc]) (by rw [hfc]) _ hVn
            (rep_stg hVs (hasDone_staged hsd hW hdc' hVn) (fun j hj => by
              simp only [hasDone, View.ino] at hj
              cases e' : V.pc (.stg j) with
              | none => rw [e'] at hj; simp at hj
              | some w' =>
                rcases hbelow V hV j w' e' with h' | ⟨h', -⟩
                · exact Nat.le_of_lt h'
                · exact Nat.le_of_eq h') hr)
    · -- the generation: `.mochi` is gone, and `s<n>` is cached
      intro V hV j hj
      right; refine ⟨fresh l g, ?_, Or.inl (by show o.apply fs.pcache _ ≠ none; rw [hstg, hname]; simp)⟩
      cases e : V.pc (.stg j) with
      | none => exact absurd e hj
      | some w =>
        rcases hbelow V hV j w e with h' | ⟨h', -⟩
        · exact Nat.le_of_lt h'
        · exact Nat.le_of_eq h'
    · -- the store is gone from the cache
      intro w io il hw; simp [FS.pop, o, POp.apply, hz] at hw
    · obtain ⟨W, hW, hdc, -, -⟩ := hviews V hV
      rw [hdc] at hi; exact hsd.base.inos W hW w f i hw hi
    · obtain ⟨W, hW, -, -, e | ⟨e, -⟩⟩ := hviews V hV
      · rw [e] at hd; exact honly W hW d hd
      · rw [e] at hd
        simp only [o, POp.apply] at hd
        cases hWs : W.pc .store with
        | none => rw [hWs] at hd; exact honly W hW d hd
        | some w =>
          rw [hWs] at hd; simp only at hd
          split at hd
          · cases hd; exact absurd (honly W hW _ hWs) (by simp)
          · split at hd
            · cases hd
            · exact honly W hW d hd
    · simp only [FS.pop]; rw [applyPOps_snoc, hstg]; exact hfull
  · cases r <;> first | exact absurd rfl hr | exact good_stop hok hb hgen hcl

theorem good_mvS {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.mvS l g co cl))
    (hn : walNext (.mvS l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hsd, honly, hname, hfull, hst⟩ := hg
  rcases step_renamedir hs with ⟨rfl, -, hS, rfl⟩ | ⟨hr, rfl⟩
  · let o := POp.mv (.stg (fresh l g)) .store
    have hoy : ∀ (pc : PDir), pc (.stg (fresh l g)) = some y → o.apply pc .store = some y := by
      intro pc h; simp [o, POp.apply, h]
    have hviews : ∀ V, IsView (fs.pop o) V → ∃ W, IsView fs W ∧ V.dc = W.dc ∧ V.fc = W.fc ∧
        (V.pc = W.pc ∨ (V.pc = o.apply W.pc ∧ W.pc (.stg (fresh l g)) = some y)) := by
      intro V hV
      rcases view_pop' hV with rfl | ⟨W, hW, rfl | ⟨e, rfl⟩⟩
      · exact ⟨kview fs, isView_k fs, rfl, rfl, Or.inr ⟨rfl, hname⟩⟩
      · exact ⟨V, Or.inr hW, rfl, rfl, Or.inl rfl⟩
      · exact ⟨W, Or.inr hW, rfl, rfl, Or.inr ⟨rfl, by rw [e]; exact hfull⟩⟩
    have hostg : ∀ (pc : PDir) j w, o.apply pc (.stg j) = some w → pc (.stg j) = some w := by
      intro pc j w h
      simp only [o, POp.apply] at h
      cases e : pc (.stg (fresh l g)) with
      | none => rw [e] at h; exact h
      | some v =>
        rw [e] at h; simp only at h
        split at h
        · cases (by assumption : DName.stg j = .store)
        · split at h
          · cases h
          · exact h
    have hbelow : ∀ V, IsView (fs.pop o) V → ∀ j w, V.pc (.stg j) = some w →
        j < fresh l g ∨ (j = fresh l g ∧ w = y) := by
      intro V hV j w h
      obtain ⟨W, hW, -, -, e | ⟨e, -⟩⟩ := hviews V hV <;> rw [e] at h
      · exact hsd.base.below W hW j w h
      · exact hsd.base.below W hW j w (hostg _ _ _ h)
    have hle : ∀ V, IsView (fs.pop o) V → ∀ j, V.pc (.stg j) ≠ none → j ≤ fresh l g := by
      intro V hV j hj
      cases e : V.pc (.stg j) with
      | none => exact absurd e hj
      | some w =>
        rcases hbelow V hV j w e with h' | ⟨h', -⟩
        · exact Nat.le_of_lt h'
        · exact Nat.le_of_eq h'
    have hsto : (fs.pop o).pcache .store = some y := hoy _ hname
    have hdy : ((fs.pop o).dirs y).cache = applyDOps (stageOps m) emptyDir := by
      show (fs.dirs y).cache = _; rw [hsd.dir]
    refine ⟨?_, bnd_pop (pop_mv_ok _ _) hb, ?_, ?_, y, m, ⟨hsd.ok, ⟨hbelow, fun V hV w f i hw hi => ?_⟩,
      hsd.dir, hsd.fo, hsd.fl, hsd.fc, hsd.next⟩, fun V hV d hd => ?_, hsto, ?_⟩
    · intro V hV o' r' hr
      obtain ⟨W, hW, hdc, hfc, e | ⟨e, hWn⟩⟩ := hviews V hV
      · have : V = W := by cases V; cases W; simp_all
        subst this; exact hok V hW o' r' hr
      · have hVs : V.pc .store = some y := by rw [e]; exact hoy _ hWn
        exact rep_staged hsd hW (by rw [hdc]) (by rw [hfc]) (by rw [hfc]) _ hVs
          (rep_store (by rw [hVs]; simp) hr)
    · intro V hV j hj
      left
      rw [genC_some hsto (by rw [hdy, stage_all_done])]
      show j ≤ genOf (fs.files (m + 3)).cache
      rw [hsd.fc, genOf_encNat]
      exact hle V hV j hj
    · intro w io il hw hd
      rw [hsto] at hw; cases hw
      rw [hdy, stage_all_dirty] at hd; cases hd
    · obtain ⟨W, hW, hdc, -, -⟩ := hviews V hV
      rw [hdc] at hi; exact hsd.base.inos W hW w f i hw hi
    · obtain ⟨W, hW, -, -, e | ⟨e, -⟩⟩ := hviews V hV
      · rw [e] at hd; exact Or.inl (honly W hW d hd)
      · rw [e] at hd
        by_cases hds : d = .store
        · exact Or.inr hds
        · left
          simp only [o, POp.apply] at hd
          cases e' : W.pc (.stg (fresh l g)) with
          | none => rw [e'] at hd; exact honly W hW d hd
          | some v =>
            rw [e'] at hd; simp only [hds, ↓reduceIte] at hd
            split at hd
            · cases hd
            · exact honly W hW d hd
    · simp only [FS.pop]; rw [applyPOps_snoc]; exact hoy _ hfull
  · cases r <;> first | exact absurd rfl hr | exact good_stop hok hb hgen hcl

/-! ## After the swap -/

theorem done_good {fs : FS} {n : Nat} {y : DId} {m : Ino} {co cl : Bytes} (hd : Done P Q fs n y m co cl) :
    CrashOKP P Q fs ∧ GenInv fs ∧ CleanInv fs := by
  obtain ⟨hs, ho, hl⟩ := storeAt_k hd.at_
  refine ⟨crashOK_store hd.at_ (fun b hb => ?_) (fun b hb => ?_), fun V hV j hj => Or.inl ?_, ?_⟩
  · rw [fileRd_exact hd.fo hb, readLog_valid]; exact hd.ok.1
  · rw [fileRd_exact hd.fl hb, readLog_valid]; exact hd.ok.2
  · rw [genC_some hs hd.dc, hd.fc, genOf_encNat]; exact hd.le V hV j hj
  · intro w io il hw _ hio hil _ _
    rw [hs] at hw; cases hw
    rw [ho] at hio; cases hio; rw [hl] at hil; cases hil
    exact ⟨hd.at_, by rw [hd.fo]; rfl, by rw [hd.fo]; rfl, by rw [hd.fl]; rfl, by rw [hd.fl]; rfl⟩

theorem good_cleanNext {fs : FS} {n : Nat} {y : DId} {m : Ino} {co cl : Bytes} (hd : Done P Q fs n y m co cl)
    (hb : Bnd fs) {todo : List DName} (ht : ∀ d ∈ todo, d ≠ .store) (fls : List Name) :
    Good P Q G F fs (cleanNext todo fls co cl) := by
  obtain ⟨h1, h3, h4⟩ := done_good hd
  cases todo with
  | nil =>
    refine ⟨h1, hb, h3, h4, hd.ok, y, m + 1, m + 2, ⟨hd.at_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      first | (rw [hd.fo]; rfl) | (rw [hd.fl]; rfl)
  | cons d todo => exact ⟨h1, hb, h3, h4, n, y, m, hd, ht⟩

theorem leftovers_ne (l : List DName) (g : Nat) : ∀ d ∈ leftovers l g, d ≠ .store := by
  intro d hd
  simp only [leftovers, List.mem_append, List.mem_filter] at hd
  rcases hd with ⟨-, h⟩ | h
  · simpa using h
  · split at h
    · simp at h; subst h; simp
    · simp at h

theorem good_syP {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.syP l g co cl))
    (hn : walNext (.syP l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, y, m, hsd, honly, hsto, hfull⟩ := hg
  obtain ⟨k', Q', hk', hQ, rfl, hr⟩ := step_fsyncparent hs
  have hn' : ∀ V, IsView (syncParentFS fs k' Q') V → IsView fs V := fun V hV => view_syncParent hk' hQ hV
  have h1 := crashOK_narrow hok hn'
  have h2 := bnd_syncParent hk' hQ hb
  have h3 := gen_syncParent hk' hQ hgen
  have h4 := clean_syncParent hk' hQ hcl
  by_cases hro : r = .ok
  · subst hro
    obtain ⟨rfl, rfl⟩ := hr rfl
    have hsd' : Staged P Q (syncParentFS fs fs.ppend.length []) (fresh l g) y m co cl :=
      ⟨hsd.ok, ⟨fun V hV => hsd.base.below V (hn' V hV), fun V hV => hsd.base.inos V (hn' V hV)⟩,
        hsd.dir, hsd.fo, hsd.fl, hsd.fc, hsd.next⟩
    refine ⟨h1, h2, h3, h4, y, m, hsd.ok, fun V hV => ?_, hsd.fo, hsd.fl, hsd.fc, ?_, fun V hV j hj => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rcases hV with rfl | ⟨⟨j, -, e⟩, -, -⟩
        · exact hsto
        · rw [e]; simp only [syncParentFS, List.take_nil, List.take_length]; simpa [applyPOps] using hfull
      · rw [dcx_staged hsd' hV, stage_all_obj]
      · rw [dcx_staged hsd' hV, stage_all_log]
    · show (fs.dirs y).cache doneF = _; rw [hsd.dir]; exact stage_all_done m
    · cases e : V.pc (.stg j) with
      | none => exact absurd e hj
      | some w =>
        rcases hsd.base.below V (hn' V hV) j w e with h' | ⟨h', -⟩
        · exact Nat.le_of_lt h'
        · exact Nat.le_of_eq h'
  · cases r <;> first | exact absurd rfl hro | exact ⟨h1, h2, h3, h4, trivial⟩

theorem done_views {fs fs' : FS} {n : Nat} {y : DId} {m : Ino} {co cl : Bytes} (hd : Done P Q fs n y m co cl)
    (hv : ∀ V, IsView fs' V → ∃ W, IsView fs W ∧ (W.pc .store = some y → V.pc .store = some y) ∧
      V.dc y objF = W.dc y objF ∧ V.dc y logF = W.dc y logF ∧ (∀ j, V.pc (.stg j) ≠ none → W.pc (.stg j) ≠ none))
    (hfo : fs'.files = fs.files) (hdc : (fs'.dirs y).cache doneF = (fs.dirs y).cache doneF) :
    Done P Q fs' n y m co cl := by
  refine ⟨hd.ok, fun V hV => ?_, hfo ▸ hd.fo, hfo ▸ hd.fl, hfo ▸ hd.fc, hdc ▸ hd.dc, fun V hV j hj => ?_⟩
  · obtain ⟨W, hW, hp, hdo, hdl, -⟩ := hv V hV
    obtain ⟨e1, e2, e3⟩ := hd.at_ W hW
    exact ⟨hp e1, hdo ▸ e2, hdl ▸ e3⟩
  · obtain ⟨W, hW, -, -, -, hs⟩ := hv V hV
    exact hd.le W hW j (hs j hj)

theorem good_unD {l : List DName} {g : Nat} {co cl : Bytes} (hg : Good P Q G F fs (.unD l g co cl))
    (hn : walNext (.unD l g co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  cases hn
  obtain ⟨-, hb, -, -, y, m, hd⟩ := hg
  show Good P Q G F fs' (cleanNext (leftovers l g) leftFiles co cl)
  rcases step_unlink hs with ⟨-, y', i, hy', hi, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨hsy, -, -⟩ := storeAt_k hd.at_
    rw [hsy] at hy'; cases hy'
    have hu : ∀ (dd : Dir) f, f ≠ dirtyF → (DOp.unlink dirtyF).apply dd f = dd f := by
      intro dd f hf; simp [DOp.apply, hf]
    refine good_cleanNext (fs := fs.dop y (.unlink dirtyF)) (done_views hd (fun V hV => ?_) rfl ?_) (bnd_unlink hb)
      (leftovers_ne l g) _
    · obtain ⟨W, hW, hp, hdo, hx, hf⟩ := view_dop_rel hV
      refine ⟨W, hW, fun e => hp ▸ e, ?_, ?_, fun j h => hp ▸ h⟩ <;> rcases hx with e | e <;> rw [e]
      · exact hu _ _ (by decide)
      · exact hu _ _ (by decide)
    · simp [FS.dop, FS.setDir, DOp.apply, doneF, dirtyF]
  · exact good_cleanNext hd hb (leftovers_ne l g) _

theorem good_clean {todo : List DName} {fls : List Name} {co cl : Bytes}
    (hg : Good P Q G F fs (.clean todo fls co cl))
    (hn : walNext (.clean todo fls co cl) = .call x k) (hs : Step p fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨-, hb, -, -, n, y, m, hd, ht⟩ := hg
  obtain ⟨hsy, -, -⟩ := storeAt_k hd.at_
  match todo, fls, hn with
  | d :: todo, f :: fls, hn =>
    cases hn
    have hdn : d ≠ .store := ht d (List.mem_cons_self)
    show Good P Q G F fs' (cleanNext (d :: todo) fls co cl)
    rcases step_unlink hs with ⟨-, y', i, hy', hi, rfl⟩ | ⟨-, rfl⟩
    · have hyy : y' ≠ y := fun e => hdn (hb.pinj _ (isView_k fs) d .store y (e ▸ hy') hsy)
      refine good_cleanNext (fs := fs.dop y' (.unlink f)) (done_views hd (fun V hV => ?_) rfl ?_) (bnd_unlink hb)
        ht fls
      · obtain ⟨W, hW, hp, hdo, -, -⟩ := view_dop_rel hV
        exact ⟨W, hW, fun e => hp ▸ e, by rw [hdo y (Ne.symm hyy)], by rw [hdo y (Ne.symm hyy)], fun j h => hp ▸ h⟩
      · simp [FS.dop, FS.setDir, Ne.symm hyy]
    · exact good_cleanNext hd hb ht fls
  | d :: todo, [], hn =>
    cases hn
    have hdn : d ≠ .store := ht d (List.mem_cons_self)
    have ht' : ∀ d' ∈ todo, d' ≠ .store := fun d' h => ht d' (List.mem_cons_of_mem _ h)
    show Good P Q G F fs' (cleanNext todo leftFiles co cl)
    rcases step_rmdir hs with ⟨-, -, rfl⟩ | ⟨-, rfl⟩
    · refine good_cleanNext (fs := fs.pop (.rm d)) (done_views hd (fun V hV => ?_) rfl rfl)
        (bnd_pop (pop_rm_ok _) hb) ht' leftFiles
      obtain ⟨W, hW, hp, hdc, -⟩ := view_pop_rel hV
      refine ⟨W, hW, fun e => ?_, by rw [hdc], by rw [hdc], fun j h => ?_⟩
      · rcases hp with hp | hp <;> rw [hp]
        · exact e
        · simp [POp.apply, Ne.symm hdn, e]
      · rcases hp with hp | hp <;> rw [hp] at h
        · exact h
        · simp only [POp.apply] at h; split at h
          · exact absurd rfl h
          · exact h
    · exact good_cleanNext hd hb ht' leftFiles
  | [], _, hn => cases hn

end Mochi.Swap.Proof
