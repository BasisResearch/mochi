import Mochi.Crash.Proof.Inv

/-!
# Recovery keeps the invariant

One lemma per control state of recovery: every outcome of its system call
leads to a state satisfying `Good` (the ghost state does not change during
recovery).
-/

namespace Mochi.Crash.Proof

open Mochi.Crash
open Mochi.Impl (frames readLog readFrames readFrames_nil)

theorem readLog_nil : readLog [] = [] := by simp [readLog, readFrames_nil]

theorem crashOK_narrow {P Q : List Bytes → Prop} {fs fs' : FS} (h : CrashOKP P Q fs)
    (hn : ∀ n b, (n = objF ∨ n = logF) → Readable fs' n b → Readable fs n b) : CrashOKP P Q fs' :=
  ⟨fun b hb => h.1 b (hn _ _ (Or.inl rfl) hb), fun b hb => h.2 b (hn _ _ (Or.inr rfl) hb)⟩

theorem good_stop {P Q : List Bytes → Prop} {G : GB} {F : List Bytes × List Bytes} {fs : FS} {c : Ctl}
    (hok : CrashOKP P Q fs) (hgs : GS fs) (hrt : Root fs c) (hdi : DirtyInv fs) : Good P Q G F fs .stop :=
  ⟨hok, hgs, root_stop hrt, hdi, trivial⟩

theorem objF_mem : objF ∈ names4 := by simp [names4]
theorem logF_mem : logF ∈ names4 := by simp [names4]
theorem tmpO_mem : tmp objF ∈ names4 := by simp [names4]
theorem tmpL_mem : tmp logF ∈ names4 := by simp [names4]

/-- The cached `f.tmp` inode is named by neither file in any world. -/
theorem tmp_unreach {fs : FS} {f : Name} {j : Ino} (hgs : GS fs) (hf : f = objF ∨ f = logF)
    (hj : fs.dcache (tmp f) = some j) {n : Name} (hn : n = objF ∨ n = logF) :
    ∀ d, World fs d → d n ≠ some j := by
  intro d hd
  have hmem : n ∈ names4 := by rcases hn with rfl | rfl <;> simp [names4]
  have hne : n ≠ tmp f := by rcases hn with rfl | rfl <;> rcases hf with rfl | rfl <;> decide
  exact hgs.tmpOnly f hf j hj d hd n hmem hne

theorem crashOK_tmpFile {P Q : List Bytes → Prop} {fs : FS} {f : Name} {j : Ino} {F : File}
    (h : CrashOKP P Q fs) (hgs : GS fs) (hf : f = objF ∨ f = logF) (hj : fs.dcache (tmp f) = some j) :
    CrashOKP P Q (fs.setFile j F) :=
  crashOK_narrow h fun _ _ hn hr => (readable_setFile (tmp_unreach hgs hf hj hn)).1 hr

/-! ## `Done objects` survives the copy of `log` -/

theorem done_objF_setFile {fs : FS} {C : Bytes} {j : Ino} {F : File} (hgs : GS fs)
    (hd : Done fs objF C) (hj : fs.dcache (tmp logF) = some j) : Done (fs.setFile j F) objF C := by
  obtain ⟨i, hc, ha, hf, ht⟩ := hd
  have hij : i ≠ j := by
    rintro rfl
    exact hgs.inj _ (world_cache fs) objF objF_mem (tmp logF) tmpL_mem (Ne.symm tmpL_ne_objF) i hc hj
  exact ⟨i, hc, ha, by rw [setFile_ne hij]; exact hf, ht⟩

theorem done_objF_create {fs : FS} {C : Bytes} (hgs : GS fs) (hd : Done fs objF C) :
    Done (createFS fs (tmp logF)) objF C := by
  obtain ⟨i, hc, ha, hf, ht⟩ := hd
  have hlt := hgs.bnd _ (world_cache fs) objF i hc
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · show (DOp.create (tmp logF) fs.next).apply fs.dcache objF = some i
    rw [create_apply, if_neg (Ne.symm tmpL_ne_objF)]; exact hc
  · rw [dirAll_dop (fs := fs) (fs' := createFS fs (tmp logF)) rfl rfl, create_apply,
      if_neg (Ne.symm tmpL_ne_objF)]; exact ha
  · show (if i = fs.next then File.empty else fs.files i) = _
    rw [if_neg (Nat.ne_of_lt hlt)]; exact hf
  · show (DOp.create (tmp logF) fs.next).apply fs.dcache (tmp objF) = none
    rw [create_apply, if_neg tmpO_ne_tmpL]; exact ht

theorem done_objF_rename {fs : FS} {C : Bytes} {j : Ino} (hd : Done fs objF C)
    (hj : fs.dcache (tmp logF) = some j) (hall : dirAll fs (tmp logF) = some j) :
    Done (renameFS fs (tmp logF) logF) objF C := by
  obtain ⟨i, hc, ha, hf, ht⟩ := hd
  refine ⟨i, ?_, ?_, hf, ?_⟩
  · show (DOp.rename (tmp logF) logF).apply fs.dcache objF = some i
    rw [rename_apply_some hj, if_neg objF_ne_logF, if_neg (Ne.symm tmpL_ne_objF)]; exact hc
  · rw [dirAll_dop (fs := fs) (fs' := renameFS fs (tmp logF) logF) rfl rfl, rename_apply_some hall,
      if_neg objF_ne_logF, if_neg (Ne.symm tmpL_ne_objF)]; exact ha
  · show (DOp.rename (tmp logF) logF).apply fs.dcache (tmp objF) = none
    rw [rename_apply_some hj, if_neg tmpO_ne_logF, if_neg tmpO_ne_tmpL]; exact ht

/-- The file just renamed over `f` is `Done`. -/
theorem done_rename {fs : FS} {f : Name} {j : Ino} {C : Bytes} (hf : f = objF ∨ f = logF)
    (hj : fs.dcache (tmp f) = some j) (hall : dirAll fs (tmp f) = some j)
    (hfile : fs.files j = ⟨C, C, []⟩) : Done (renameFS fs (tmp f) f) f C := by
  have hne : f ≠ tmp f := by rcases hf with rfl | rfl <;> decide
  refine ⟨j, ?_, ?_, hfile, ?_⟩
  · show (DOp.rename (tmp f) f).apply fs.dcache f = some j
    rw [rename_apply_some hj, if_pos rfl]
  · rw [dirAll_dop (fs := fs) (fs' := renameFS fs (tmp f) f) rfl rfl, rename_apply_some hall, if_pos rfl]
  · show (DOp.rename (tmp f) f).apply fs.dcache (tmp f) = none
    rw [rename_apply_some hj, if_neg (Ne.symm hne), if_pos rfl]

/-! ## The steps -/

variable {P Q : List Bytes → Prop} {G : GB} {F : List Bytes × List Bytes} {fs fs' : FS}
  {x : Call} {k : Ret → Ctl} {r : Ret}

theorem good_readO (hg : Good P Q G F fs .readO) (hn : walNext .readO = .call x k) (hs : Step fs x r fs') :
    Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hdy⟩ := hg
  cases hn
  obtain ⟨rfl, hr⟩ := step_read hs
  rcases hr with rfl | ⟨hnone, rfl⟩ | ⟨i, hi, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · exact ⟨hok, hgs, root_of_true (root_true hrt (by simp [Early])).1 (root_true hrt (by simp [Early])).2,
      hdi, hnone, hdy⟩
  · exact ⟨hok, hgs, root_of_true (root_true hrt (by simp [Early])).1 (root_true hrt (by simp [Early])).2,
      hdi, hok.1 _ (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))), hdy⟩

theorem good_createO (hg : Good P Q G F fs .createO) (hn : walNext .createO = .call x k)
    (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hnone, hdy⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_create hs with ⟨rfl, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · exact good_stop hok hgs hrt hdi
  · have hok' : CrashOKP P Q (createFS fs objF) := crashOK_narrow hok fun n b _ hr => by
      rcases readable_create hgs hr with h | ⟨rfl, rfl⟩
      · exact h
      · exact Or.inr (Or.inl ⟨hnone, rfl⟩)
    have hdy' : (createFS fs objF).dcache dirtyF ≠ none := by
      rw [createFS_dcache_other (Ne.symm objF_ne_dirty)]; exact hdy
    refine ⟨hok', gs_create hgs, root_of_true hrc hrd, dirtyInv_present hdy', ?_, hdy'⟩
    show P (readLog [])
    exact hok.1 [] (Or.inr (Or.inl ⟨hnone, rfl⟩))

theorem good_readL {co : Bytes} (hg : Good P Q G F fs (.readL co)) (hn : walNext (.readL co) = .call x k)
    (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hco, hdy⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  obtain ⟨rfl, hr⟩ := step_read hs
  rcases hr with rfl | ⟨hnone, rfl⟩ | ⟨i, hi, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · exact ⟨hok, hgs, root_of_true hrc hrd, hdi, hco, hnone, hdy⟩
  · exact ⟨hok, hgs, root_of_true hrc hrd, hdi,
      ⟨hco, hok.2 _ (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))⟩, Or.inl rfl, hdy⟩

theorem good_createL {co : Bytes} (hg : Good P Q G F fs (.createL co))
    (hn : walNext (.createL co) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hco, hnone, hdy⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_create hs with ⟨rfl, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · exact good_stop hok hgs hrt hdi
  · have hok' : CrashOKP P Q (createFS fs logF) := crashOK_narrow hok fun n b _ hr => by
      rcases readable_create hgs hr with h | ⟨rfl, rfl⟩
      · exact h
      · exact Or.inr (Or.inl ⟨hnone, rfl⟩)
    have hdy' : (createFS fs logF).dcache dirtyF ≠ none := by
      rw [createFS_dcache_other (Ne.symm logF_ne_dirty)]; exact hdy
    refine ⟨hok', gs_create hgs, root_of_true hrc hrd, dirtyInv_present hdy', ⟨hco, ?_⟩, Or.inl rfl, hdy'⟩
    show Q (readLog [])
    exact hok.2 [] (Or.inr (Or.inl ⟨hnone, rfl⟩))

theorem copying_f {fs : FS} {f : Name} {co cl : Bytes} (h : Copying P Q fs f co cl) :
    f = objF ∨ f = logF := by
  rcases h.2.1 with rfl | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem good_mkTmp {f : Name} {co cl : Bytes} (hg : Good P Q G F fs (.mkTmp f co cl))
    (hn : walNext (.mkTmp f co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hcp⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  have hf := copying_f hcp
  cases hn
  rcases step_create hs with ⟨rfl, rfl | ⟨hex, rfl⟩⟩ | ⟨hnone, rfl, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hex
    exact ⟨hok, hgs, root_of_true hrc hrd, hdi, hcp, j, hj⟩
  · have hok' : CrashOKP P Q (createFS fs (tmp f)) := crashOK_narrow hok fun n b hn' hr => by
      rcases readable_create hgs hr with h | ⟨rfl, -⟩
      · exact h
      · exfalso; rcases hn' with h | h <;> rcases hf with rfl | rfl <;> revert h <;> decide
    have hdy' : (createFS fs (tmp f)).dcache dirtyF ≠ none := by
      rw [createFS_dcache_other (Ne.symm (tmp_ne_dirty hf))]; exact hcp.2.2
    refine ⟨hok', gs_create hgs, root_of_true hrc hrd, dirtyInv_present hdy', ⟨hcp.1, ?_, hdy'⟩,
      fs.next, ?_, ?_, ?_⟩
    · rcases hcp.2.1 with h | ⟨h, hd⟩
      · exact Or.inl h
      · subst h; exact Or.inr ⟨rfl, done_objF_create hgs hd⟩
    · show (DOp.create (tmp f) fs.next).apply fs.dcache (tmp f) = some fs.next
      rw [create_apply, if_pos rfl]
    · show (if fs.next = fs.next then File.empty else _).cache = []
      rw [if_pos rfl]; rfl
    · show applyOps (if fs.next = fs.next then File.empty else _).pend
        (if fs.next = fs.next then File.empty else fs.files fs.next).dur = []
      rw [if_pos rfl]; rfl

/-- `Copying` survives a change to the `.tmp` file. -/
theorem copying_setFile {fs : FS} {f : Name} {co cl : Bytes} {j : Ino} {Fl : File} (hgs : GS fs)
    (hcp : Copying P Q fs f co cl) (hj : fs.dcache (tmp f) = some j) :
    Copying P Q (fs.setFile j Fl) f co cl := by
  refine ⟨hcp.1, ?_, hcp.2.2⟩
  rcases hcp.2.1 with h | ⟨h, hd⟩
  · exact Or.inl h
  · subst h; exact Or.inr ⟨rfl, done_objF_setFile hgs hd hj⟩

theorem good_clearTmp {f : Name} {co cl : Bytes} (hg : Good P Q G F fs (.clearTmp f co cl))
    (hn : walNext (.clearTmp f co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hcp, j, hj⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  have hf := copying_f hcp
  cases hn
  rcases step_trunc hs with ⟨rfl, hne⟩ | ⟨i, hi, rfl, rfl⟩
  · cases r <;> first | exact absurd rfl hne | exact good_stop hok hgs hrt hdi
  · rw [hj] at hi; cases hi
    refine ⟨crashOK_tmpFile hok hgs hf hj, gs_setFile hgs, root_of_true hrc hrd, dirtyInv_present hcp.2.2,
      copying_setFile hgs hcp hj, j, hj, ?_, ?_⟩
    · rw [setFile_eq]; simp [FOp.apply]
    · rw [setFile_eq]; simp [applyOps_snoc, FOp.apply]

theorem good_writeTmp {f : Name} {co cl : Bytes} (hg : Good P Q G F fs (.writeTmp f co cl))
    (hn : walNext (.writeTmp f co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hcp, j, hj, hcache, hdur⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  have hf := copying_f hcp
  cases hn
  rcases step_write hs with ⟨rfl, rfl | rfl⟩ | ⟨i, m, hi, hm, rfl, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · exact good_stop hok hgs hrt hdi
  · rw [hj] at hi; cases hi
    generalize hd : valid (if f = objF then co else cl) = d at hm
    have hok' := crashOK_tmpFile (F := { fs.files j with
      cache := (FOp.write 0 (d.take m)).apply (fs.files j).cache,
      pend := (fs.files j).pend ++ [.write 0 (d.take m)] }) hok hgs hf hj
    by_cases hfull : m = d.length
    · rw [writeRet, if_pos hfull]
      refine ⟨hok', gs_setFile hgs, root_of_true hrc hrd, dirtyInv_present hcp.2.2,
        copying_setFile hgs hcp hj, j, hj, ?_, ?_⟩
      · rw [setFile_eq]; simp only [hcache, hfull, List.take_length, write_zero_nil, src, hd]
      · rw [setFile_eq]; simp only [applyOps_snoc, hdur, hfull, List.take_length, write_zero_nil, src, hd]
    · rw [writeRet, if_neg hfull]
      exact good_stop hok' (gs_setFile hgs) (root_of_true (c := .stop) hrc hrd) (dirtyInv_present hcp.2.2)

theorem good_syncTmp {f : Name} {co cl : Bytes} (hg : Good P Q G F fs (.syncTmp f co cl))
    (hn : walNext (.syncTmp f co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hcp, j, hj, hcache, hdur⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  have hf := copying_f hcp
  cases hn
  rcases step_fsync hs with ⟨rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, b, -, rfl⟩⟩
  · exact good_stop hok hgs hrt hdi
  · rw [hj] at hi; cases hi
    refine ⟨crashOK_tmpFile hok hgs hf hj, gs_setFile hgs, root_of_true hrc hrd, dirtyInv_present hcp.2.2,
      copying_setFile hgs hcp hj, j, hj, ?_⟩
    rw [setFile_eq, hdur]; show (⟨_, _, []⟩ : File) = _; rw [hcache]
  · rw [hj] at hi; cases hi
    exact good_stop (crashOK_tmpFile hok hgs hf hj) (gs_setFile hgs) (root_of_true (c := .stop) hrc hrd)
      (dirtyInv_present hcp.2.2)

theorem good_renameTmp {f : Name} {co cl : Bytes} (hg : Good P Q G F fs (.renameTmp f co cl))
    (hn : walNext (.renameTmp f co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hcp, j, hj, hfile⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  have hf := copying_f hcp
  cases hn
  rcases step_rename hs with ⟨rfl, hne⟩ | ⟨-, rfl, rfl⟩
  · cases r <;> first | exact absurd rfl hne | exact good_stop hok hgs hrt hdi
  have hall := hgs.tmpAll f hf j hj
  have hok' : CrashOKP P Q (renameFS fs (tmp f) f) := by
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rcases readable_rename hj hall hfile (by rcases hf with rfl | rfl <;> decide) hb with h | ⟨he, rfl⟩
      · exact hok.1 b h
      · subst he; rw [readLog_valid]; simpa [src] using hcp.1.1
    · rcases readable_rename hj hall hfile (by rcases hf with rfl | rfl <;> decide) hb with h | ⟨he, rfl⟩
      · exact hok.2 b h
      · rw [← he, readLog_valid]; simpa [src, objF_ne_logF.symm] using hcp.1.2
  have hgs' := gs_rename hf hgs
  have hdy' : (renameFS fs (tmp f) f).dcache dirtyF ≠ none := by
    rw [renameFS_dcache_other (Ne.symm (tmp_ne_dirty hf))
      (by rcases hf with rfl | rfl <;> decide)]; exact hcp.2.2
  show Good P Q G F (renameFS fs (tmp f) f) (if f = objF then .mkTmp logF co cl else .syncDir co cl)
  rcases hcp.2.1 with rfl | ⟨rfl, hd⟩
  · rw [if_pos rfl]
    refine ⟨hok', hgs', root_of_true hrc hrd, dirtyInv_present hdy', ⟨hcp.1, Or.inr ⟨rfl, ?_⟩, hdy'⟩⟩
    simpa [src] using done_rename (Or.inl rfl) hj hall hfile
  · rw [if_neg (Ne.symm objF_ne_logF)]
    refine ⟨hok', hgs', root_of_true hrc hrd, dirtyInv_present hdy', hcp.1, done_objF_rename hd hj hall,
      ?_, hdy'⟩
    simpa [src, objF_ne_logF.symm] using done_rename (Or.inr rfl) hj hall hfile

theorem good_syncDir {co cl : Bytes} (hg : Good P Q G F fs (.syncDir co cl))
    (hn : walNext (.syncDir co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hrd, ⟨io, hco, hao, hfo, hto⟩, ⟨il, hcl, hal, hfl, htl⟩, hdy⟩ := hg
  obtain ⟨hrc, hrd'⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_fsyncdir hs with ⟨rfl, rfl⟩ | ⟨rfl, k₀, -, rfl⟩
  · refine ⟨crashOK_narrow hok fun _ _ _ h => readable_syncdir h, gs_syncdir hgs, root_of_true hrc hrd',
      dirtyInv_present hdy, hrd, rfl, ⟨io, hao, hco, hfo⟩, ⟨il, hal, hcl, hfl⟩⟩
  · exact good_stop (crashOK_narrow hok fun _ _ _ h => readable_syncdirFail h)
      (gs_syncdirFail hgs hto htl) (root_of_true (c := .stop) hrc hrd') (dirtyInv_present hdy)

/-- Removing the marker after recovery: the store is clean. -/
theorem good_unmark {co cl : Bytes} (hg : Good P Q G F fs (.unmark co cl))
    (hn : walNext (.unmark co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hrd, hp, hDO, hDL⟩ := hg
  obtain ⟨hrc, hrd'⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_unlink hs with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩
  · exact ⟨hok, hgs, root_of_true hrc hrd', hdi, hrd, quiet_nil hp, hDO, hDL⟩
  · have hq : Quiet (unlinkFS fs dirtyF) := quiet_snoc (quiet_nil hp) unlink_dirty_off
    have hDO' := durable_unlink objF_ne_dirty hDO
    have hDL' := durable_unlink logF_ne_dirty hDL
    refine ⟨crashOK_narrow hok fun n b hn' hr => readable_unlink ?_ hr, gs_unlink dirtyF_not_mem hgs,
      root_of_true hrc hrd', dirtyInv_of hrd' hq hDO' hDL', hrd, hq, hDO', hDL'⟩
    rcases hn' with rfl | rfl
    · exact objF_ne_dirty
    · exact logF_ne_dirty

end Mochi.Crash.Proof
