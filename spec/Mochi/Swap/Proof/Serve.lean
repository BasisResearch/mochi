import Mochi.Swap.Proof.Swap

/-!
# Serving keeps the invariant

As `Mochi.Crash.Proof.Serve`. While serving, `.mochi` is the same directory in
every view, with the same two inodes (`StoreAt`), so `CrashOKP` is a statement
about what each of the two inodes can hold (`FileRd`, `crashOK_store`,
`fileOK_of_crashOK`), and the ghost-state reasoning is the old one.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps objF logF dirtyF valid Batch Obs)
open Mochi.Crash.Proof (GB OOK ROK PO PR readLog_nil persist_nil readLog_valid persist_snoc persist_full
  write_end applyOps_snoc applyOps_nil frames_append ackLast ackLast_snoc ook_snoc0 rok_snoc0 ook_full rok_full
  po_snoc0 pr_snoc0 po_tail pr_tail po_full pr_full persist_write_end prefix_take proj)
open Mochi.Impl (readLog frames Codec readLog_frames)

variable {p : Plat} {G : GB} {F : List Bytes × List Bytes} {fs fs' : FS} {x : Call} {k : Ret → Ctl} {r : Ret}

/-! ## Inodes and views while serving -/

theorem fileRd_fileOp {fs : FS} {i j : Ino} {op : FOp} {b : Bytes} (h : FileRd (fileOpFS fs i op) j b) :
    (j ≠ i → FileRd fs j b) ∧
    (j = i → b = op.apply (fs.files i).cache ∨ Persist (fs.files i).dur ((fs.files i).pend ++ [op]) b) := by
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · simpa [FileRd, fileOpFS, FS.setFile, hj] using h
  · subst hj; simpa [FileRd, fileOpFS, FS.setFile] using h

theorem fileRd_sync {fs : FS} {i j : Ino} {b0 b : Bytes} (hb0 : Persist (fs.files i).dur (fs.files i).pend b0)
    (h : FileRd (syncFileFS fs i b0) j b) : FileRd fs j b := by
  by_cases hj : j = i
  · subst hj
    simp only [FileRd, syncFileFS, FS.setFile, ↓reduceIte] at h
    rcases h with e | e
    · exact Or.inl e
    · exact Or.inr (persist_nil.1 e ▸ hb0)
  · simpa [FileRd, syncFileFS, FS.setFile, hj] using h

theorem storeAt_fileOp {fs : FS} {y : DId} {io il i : Ino} {op : FOp} (h : StoreAt fs y io il) :
    StoreAt (fileOpFS fs i op) y io il := by
  intro V hV; obtain ⟨W, hW, hp, hd, -, -⟩ := view_fileOp_rel hV; rw [hp, hd]; exact h W hW

theorem storeAt_sync {fs : FS} {y : DId} {io il i : Ino} {b : Bytes}
    (hb : Persist (fs.files i).dur (fs.files i).pend b) (h : StoreAt fs y io il) :
    StoreAt (syncFileFS fs i b) y io il :=
  fun V hV => h V (view_syncFile hb hV)

theorem store_inos {fs : FS} {y : DId} {io il : Ino} (hb : Bnd fs) (h : StoreAt fs y io il) :
    (kview fs).ino .store doneF ≠ some io ∧ (kview fs).ino .store doneF ≠ some il := by
  obtain ⟨hs, ho, hl⟩ := storeAt_k h
  have hk : ∀ i, (kview fs).ino .store doneF = some i → (fs.dirs y).cache doneF = some i := by
    intro i e; simpa [View.ino, kview, hs] using e
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := hb.inj _ (isView_k fs) y doneF objF io (hk _ e) ho; exact absurd this (by decide)
  · have := hb.inj _ (isView_k fs) y doneF logF il (hk _ e) hl; exact absurd this (by decide)

/-- With the marker present the clean-store premise fails. -/
theorem clean_marked {fs : FS} (h : fs.ents .store dirtyF ≠ none) : CleanInv fs := by
  intro y io il hy hd
  exact absurd (by simp [FS.ents, hy, hd]) h

theorem serve_glob_fileOp {fs : FS} {y : DId} {io il i : Ino} {op : FOp} (hi : i = io ∨ i = il)
    (hst : StoreAt fs y io il) (hdy : fs.ents .store dirtyF ≠ none) (hb : Bnd fs) (hgen : GenInv fs) :
    Bnd (fileOpFS fs i op) ∧ GenInv (fileOpFS fs i op) ∧ CleanInv (fileOpFS fs i op) := by
  refine ⟨bnd_fileOp hb, gen_fileOp hgen ?_, clean_marked (by simpa [FS.ents, fileOpFS, FS.setFile] using hdy)⟩
  rcases hi with rfl | rfl
  · exact (store_inos hb hst).1
  · exact (store_inos hb hst).2

theorem serve_glob_sync {fs : FS} {i : Ino} {b : Bytes}
    (hp : Persist (fs.files i).dur (fs.files i).pend b) (hdy : fs.ents .store dirtyF ≠ none) (hb : Bnd fs)
    (hgen : GenInv fs) : Bnd (syncFileFS fs i b) ∧ GenInv (syncFileFS fs i b) ∧ CleanInv (syncFileFS fs i b) :=
  ⟨bnd_syncFile hp hb, gen_syncFile hp hgen, clean_marked (by simpa [FS.ents, syncFileFS, FS.setFile] using hdy)⟩

/-! ## The marker -/

theorem storeAt_dop {fs : FS} {y z : DId} {io il : Ino} {o : DOp} (h : StoreAt fs y io il)
    (ho : ∀ (d : Dir), o.apply d objF = d objF ∧ o.apply d logF = d logF) : StoreAt (fs.dop z o) y io il := by
  intro V hV
  obtain ⟨W, hW, hp, hd, hx, -⟩ := view_dop_rel hV
  obtain ⟨e1, e2, e3⟩ := h W hW
  refine ⟨hp ▸ e1, ?_, ?_⟩ <;> by_cases hyz : y = z
  · subst hyz; rcases hx with e | e <;> rw [e]
    · exact e2
    · rw [(ho _).1]; exact e2
  · rw [hd y hyz]; exact e2
  · subst hyz; rcases hx with e | e <;> rw [e]
    · exact e3
    · rw [(ho _).2]; exact e3
  · rw [hd y hyz]; exact e3

theorem storeAt_create {fs : FS} {y z : DId} {io il : Ino} {f : Name} (hf : f ≠ objF ∧ f ≠ logF)
    (h : StoreAt fs y io il) : StoreAt (createFS fs z f) y io il := by
  intro V hV
  obtain ⟨W, hW, hp, hd, hx, -⟩ := view_create hV
  obtain ⟨e1, e2, e3⟩ := h W hW
  have hc : ∀ (d : Dir), (DOp.create f fs.next).apply d objF = d objF ∧ (DOp.create f fs.next).apply d logF = d logF := by
    intro d; simp [DOp.apply, Ne.symm hf.1, Ne.symm hf.2]
  refine ⟨hp ▸ e1, ?_, ?_⟩ <;> by_cases hyz : y = z
  · subst hyz; rcases hx with e | ⟨e, -⟩ <;> rw [e]
    · exact e2
    · rw [(hc _).1]; exact e2
  · rw [hd y hyz]; exact e2
  · subst hyz; rcases hx with e | ⟨e, -⟩ <;> rw [e]
    · exact e3
    · rw [(hc _).2]; exact e3
  · rw [hd y hyz]; exact e3

theorem serving_files {G₀ : GB} {fs fs' : FS} {Os Rs : List Bytes} (h : Serving G₀ F fs Os Rs)
    (hst : ∀ y io il, StoreAt fs y io il → StoreAt fs' y io il)
    (hf : ∀ y io il, StoreAt fs y io il → fs'.files io = fs.files io ∧ fs'.files il = fs.files il) :
    Serving G₀ F fs' Os Rs := by
  obtain ⟨y, io, il, hs, hne, ho, hl, h1, h2, h3, h4⟩ := h
  obtain ⟨fo, fl⟩ := hf y io il hs
  exact ⟨y, io, il, hst y io il hs, hne, fo ▸ ho, fl ▸ hl, h1, h2, h3, h4⟩

/-- `CrashOKP` for a new file system with the same store and the same two files. -/
theorem crashOK_sameFiles {P Q : List Bytes → Prop} {fs fs' : FS} {y : DId} {io il : Ino}
    (hs : StoreAt fs y io il) (hs' : StoreAt fs' y io il) (hne : io ≠ il) (hok : CrashOKP P Q fs)
    (hfo : fs'.files io = fs.files io) (hfl : fs'.files il = fs.files il) : CrashOKP P Q fs' := by
  obtain ⟨hP, hQ⟩ := fileOK_of_crashOK hs hne hok
  exact crashOK_store hs' (fun b hb => hP b (by simpa [FileRd, hfo] using hb))
    (fun b hb => hQ b (by simpa [FileRd, hfl] using hb))

theorem good_markB {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.markB lo ll b))
    (hn : walNext (.markB lo ll b) = .call x k) (hs : Step p fs x r fs') : GoodT G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, G₀, Os, Rs, hG, hsv, hlo, hll⟩ := hg
  obtain ⟨y, io, il, hst, hne, ho, hl, -⟩ := id hsv
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  rcases step_create3 hs with ⟨rfl, y', hy', hd, rfl⟩ | ⟨rfl, rfl, hex⟩ | ⟨rfl, rfl⟩
  · rw [hsy] at hy'; cases hy'
    have hnio : io ≠ fs.next := Nat.ne_of_lt (hb.ino _ (isView_k fs) y objF io hio)
    have hnil : il ≠ fs.next := Nat.ne_of_lt (hb.ino _ (isView_k fs) y logF il hil)
    have hst' := storeAt_create (z := y) (f := dirtyF) (by decide) hst
    have hfiles : ∀ y' io' il', StoreAt fs y' io' il' →
        (createFS fs y dirtyF).files io' = fs.files io' ∧ (createFS fs y dirtyF).files il' = fs.files il' := by
      intro y' io' il' h'
      obtain ⟨e1, e2, e3⟩ := storeAt_k h'
      rw [hsy] at e1; cases e1
      exact ⟨createFS_files (Nat.ne_of_lt (hb.ino _ (isView_k fs) _ objF io' e2)),
        createFS_files (Nat.ne_of_lt (hb.ino _ (isView_k fs) _ logF il' e3))⟩
    refine ⟨crashOK_sameFiles hst hst' hne hok (createFS_files hnio) (createFS_files hnil), bnd_create hb,
      gen_create hgen hb (fun _ => by decide), clean_marked ?_, G₀, Os, Rs, hG,
      serving_files hsv (fun _ _ _ h => storeAt_create (by decide) h) hfiles, hlo, hll, ?_⟩
    · simp [FS.ents, hsy, createFS, FS.dop, FS.setDir, DOp.apply]
    · simp [FS.ents, hsy, createFS, FS.dop, FS.setDir, DOp.apply]
  · exact ⟨hok, hb, hgen, hcl, G₀, Os, Rs, hG, hsv, hlo, hll, hex⟩
  · exact good_stop hok hb hgen hcl

theorem good_unmarkB {lo ll : Nat} (hg : GoodT G F fs (.unmarkB lo ll))
    (hn : walNext (.unmarkB lo ll) = .call x k) (hs : Step p fs x r fs') : GoodT G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, Os, Rs, hsv, hlo, hll⟩ := hg
  obtain ⟨y, io, il, hst, hne, ho, hl, hO, hR, hfO, hfR⟩ := hsv
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  show GoodT G F fs' (.serve lo ll)
  rcases step_unlink hs with ⟨-, y', i, hy', hi, rfl⟩ | ⟨-, rfl⟩
  · rw [hsy] at hy'; cases hy'
    have hu : ∀ (d : Dir), (DOp.unlink dirtyF).apply d objF = d objF ∧ (DOp.unlink dirtyF).apply d logF = d logF := by
      intro d; simp [DOp.apply, objF, logF, dirtyF]
    have hst' := storeAt_dop (z := y) hst hu
    refine ⟨crashOK_sameFiles hst hst' hne hok rfl rfl, bnd_unlink hb,
      gen_dop hgen (fun _ => by simp [DOp.apply, doneF, dirtyF]), ?_, Os, Rs,
      ⟨y, io, il, hst', hne, ho, hl, hO, hR, hfO, hfR⟩, hlo, hll⟩
    intro y' io' il' hy'' _ hio' hil' _ _
    have e1 : (fs.dop y (.unlink dirtyF)).pcache .store = some y := hsy
    rw [e1] at hy''; cases hy''
    have : ((fs.dop y (.unlink dirtyF)).dirs y).cache = (DOp.unlink dirtyF).apply (fs.dirs y).cache := by
      simp [FS.dop, FS.setDir]
    rw [this, (hu _).1, hio] at hio'; cases hio'
    rw [this, (hu _).2, hil] at hil'; cases hil'
    exact ⟨hst', by rw [show (fs.dop y _).files = fs.files from rfl, ho]; rfl,
      by rw [show (fs.dop y _).files = fs.files from rfl, ho]; rfl,
      by rw [show (fs.dop y _).files = fs.files from rfl, hl]; rfl,
      by rw [show (fs.dop y _).files = fs.files from rfl, hl]; rfl⟩
  · exact ⟨hok, hb, hgen, hcl, Os, Rs, ⟨y, io, il, hst, hne, ho, hl, hO, hR, hfO, hfR⟩, hlo, hll⟩

/-! ## Appends and syncs -/

theorem fileOp_exact_append {fs : FS} {i : Ino} {C t : Bytes} (h : fs.files i = exactF C) :
    (fileOpFS fs i (.write (fs.files i).cache.length t)).files i = ⟨C, C ++ t, [.write C.length t]⟩ := by
  simp [fileOpFS, FS.setFile, h, exactF, write_end]

theorem ents_fileOp {fs : FS} {i : Ino} {op : FOp} {d : DName} {f : Name} :
    (fileOpFS fs i op).ents d f = fs.ents d f := rfl

theorem ents_sync {fs : FS} {i : Ino} {b : Bytes} {d : DName} {f : Name} :
    (syncFileFS fs i b).ents d f = fs.ents d f := rfl

/-- What a view can hold in a file being appended to: its old bytes and a prefix of the new ones. -/
theorem fileRd_append {fs : FS} {i : Ino} {C t b : Bytes} (h : fs.files i = exactF C)
    (hb : FileRd (fileOpFS fs i (.write (fs.files i).cache.length t)) i b) : ∃ m, b = C ++ t.take m := by
  rcases (fileRd_fileOp hb).2 rfl with e | e
  · refine ⟨t.length, ?_⟩; rw [e, h]; simp [exactF, write_end]
  · rw [h] at e; simp only [exactF, List.nil_append] at e
    obtain ⟨m, -, rfl⟩ := persist_write_end e; exact ⟨m, rfl⟩

theorem good_appendO {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.appendO lo ll b))
    (hn : walNext (.appendO lo ll b) = .call x k) (hs : Step p fs x r fs') : GoodT G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, G₀, Os, Rs, rfl, hsv, rfl, rfl, hdy⟩ := hg
  obtain ⟨y, io, il, hst, hne, ho, hl, hO, hR, hfO, hfR⟩ := hsv
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  obtain ⟨hP0, hQ0⟩ := fileOK_of_crashOK hst hne hok
  -- the repair state, for any file system with the same store and `io` above `frames Os`
  have hrep : ∀ fs₁ : FS, CrashOKP (PO (G₀ ++ [(b, false, false)]) F) (PR (G₀ ++ [(b, false, false)]) F) fs₁ →
      Bnd fs₁ → GenInv fs₁ → CleanInv fs₁ → StoreAt fs₁ y io il → fs₁.files il = exactF (frames Rs) →
      fs₁.ents .store dirtyF ≠ none → (frames Os).IsPrefix (fs₁.files io).cache →
      (frames Os).IsPrefix (applyOps (fs₁.files io).pend (fs₁.files io).dur) →
      GoodT (G₀ ++ [(b, false, false)]) F fs₁ (.repairTrunc objF (frames Os).length (frames Os).length (frames Rs).length) :=
    fun fs₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      ⟨h1, h2, h3, h4, G₀, b, Os, Rs, y, io, il, h5, hne, hO, hR, hfO, hfR, h7,
        Or.inl ⟨rfl, rfl, h6, rfl, rfl, rfl, h8, h9⟩⟩
  rcases step_append hs with ⟨y', i, j, hy', hi, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hsy] at hy'; cases hy'; rw [hio] at hi; cases hi
    have hfile := fileOp_exact_append (t := (frames b.objs).take j) ho
    obtain ⟨g2, g3, g4⟩ := serve_glob_fileOp (op := .write (fs.files io).cache.length ((frames b.objs).take j))
      (Or.inl rfl) hst hdy hb hgen
    have hst' := storeAt_fileOp (i := io) (op := .write (fs.files io).cache.length ((frames b.objs).take j)) hst
    have hok' : CrashOKP (PO (G₀ ++ [(b, false, false)]) F) (PR (G₀ ++ [(b, false, false)]) F)
        (fileOpFS fs io (.write (fs.files io).cache.length ((frames b.objs).take j))) := by
      refine crashOK_store hst' (fun b' hb' => ?_) (fun b' hb' => hQ0 b' ((fileRd_fileOp hb').1 (Ne.symm hne)))
      obtain ⟨m, rfl⟩ := fileRd_append ho hb'
      rw [List.take_take]; exact po_tail hO hfO _
    have hl' : (fileOpFS fs io (.write (fs.files io).cache.length ((frames b.objs).take j))).files il =
        exactF (frames Rs) := by rw [fileOpFS_files (Ne.symm hne)]; exact hl
    unfold writeRet; split
    · rename_i hfull; subst hfull
      rw [List.take_length] at hfile hok' g2 g3 g4 hst' hl' ⊢
      exact ⟨hok', g2, g3, g4, G₀, Os, Rs, y, io, il, rfl, hst', hne, hO, hR, hl', hfile, rfl, rfl, hfO, hfR, hdy⟩
    · exact hrep _ hok' g2 g3 g4 hst' hl' hdy (by rw [hfile]; exact List.prefix_append _ _)
        (by rw [hfile]; simp [Mochi.Crash.applyOps, write_end])
  · exact hrep _ hok hb hgen hcl hst hl hdy (by rw [ho]; exact List.prefix_refl _)
      (by rw [ho]; exact List.prefix_refl _)
  · exact hrep _ hok hb hgen hcl hst hl hdy (by rw [ho]; exact List.prefix_refl _)
      (by rw [ho]; exact List.prefix_refl _)

theorem good_appendL {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.appendL lo ll b))
    (hn : walNext (.appendL lo ll b) = .call x k) (hs : Step p fs x r fs') : GoodT G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, G₀, Os, Rs, y, io, il, rfl, hst, hne, hO, hR, ho, hl, rfl, rfl, hfO, hfR, hdy⟩ := hg
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  obtain ⟨hP0, hQ0⟩ := fileOK_of_crashOK hst hne hok
  have hrep : ∀ fs₁ : FS, CrashOKP (PO (G₀ ++ [(b, false, true)]) F) (PR (G₀ ++ [(b, false, true)]) F) fs₁ →
      Bnd fs₁ → GenInv fs₁ → CleanInv fs₁ → StoreAt fs₁ y io il → fs₁.files io = exactF (frames (Os ++ b.objs)) →
      fs₁.ents .store dirtyF ≠ none → (frames Rs).IsPrefix (fs₁.files il).cache →
      (frames Rs).IsPrefix (applyOps (fs₁.files il).pend (fs₁.files il).dur) →
      GoodT (G₀ ++ [(b, false, true)]) F fs₁
        (.repairTrunc logF (frames Rs).length (frames (Os ++ b.objs)).length (frames Rs).length) :=
    fun fs₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      ⟨h1, h2, h3, h4, G₀, b, Os, Rs, y, io, il, h5, hne, hO, hR, hfO, hfR, h7,
        Or.inr ⟨rfl, rfl, h6, rfl, rfl, rfl, h8, h9⟩⟩
  rcases step_append hs with ⟨y', i, j, hy', hi, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hsy] at hy'; cases hy'; rw [hil] at hi; cases hi
    have hfile := fileOp_exact_append (t := (frames b.recs).take j) hl
    obtain ⟨g2, g3, g4⟩ := serve_glob_fileOp (op := .write (fs.files il).cache.length ((frames b.recs).take j))
      (Or.inr rfl) hst hdy hb hgen
    have hst' := storeAt_fileOp (i := il) (op := .write (fs.files il).cache.length ((frames b.recs).take j)) hst
    have hok' : CrashOKP (PO (G₀ ++ [(b, false, true)]) F) (PR (G₀ ++ [(b, false, true)]) F)
        (fileOpFS fs il (.write (fs.files il).cache.length ((frames b.recs).take j))) := by
      refine crashOK_store hst' (fun b' hb' => hP0 b' ((fileRd_fileOp hb').1 hne)) (fun b' hb' => ?_)
      obtain ⟨m, rfl⟩ := fileRd_append hl hb'
      rw [List.take_take]; exact pr_tail hR hfR _
    have ho' : (fileOpFS fs il (.write (fs.files il).cache.length ((frames b.recs).take j))).files io =
        exactF (frames (Os ++ b.objs)) := by rw [fileOpFS_files hne]; exact ho
    unfold writeRet; split
    · rename_i hfull; subst hfull
      rw [List.take_length] at hfile hok' g2 g3 g4 hst' ho' ⊢
      exact ⟨hok', g2, g3, g4, G₀, Os, Rs, y, io, il, rfl, hst', hne, hO, hR, ho', hfile, rfl, rfl, hfO, hfR, hdy⟩
    · exact hrep _ hok' g2 g3 g4 hst' ho' hdy (by rw [hfile]; exact List.prefix_append _ _)
        (by rw [hfile]; simp [Mochi.Crash.applyOps, write_end])
  · exact hrep _ hok hb hgen hcl hst ho hdy (by rw [hl]; exact List.prefix_refl _)
      (by rw [hl]; exact List.prefix_refl _)
  · exact hrep _ hok hb hgen hcl hst ho hdy (by rw [hl]; exact List.prefix_refl _)
      (by rw [hl]; exact List.prefix_refl _)

theorem po_frames {G : GB} {Os : List Bytes} (h : OOK G Os) (hf : F.1 <+: Os) : PO G F (readLog (frames Os)) := by
  rw [readLog_frames]; exact ⟨h, hf⟩

theorem pr_frames {G : GB} {Rs : List Bytes} (h : ROK G Rs) (hf : F.2 <+: Rs) : PR G F (readLog (frames Rs)) := by
  rw [readLog_frames]; exact ⟨h, hf⟩

theorem sync_appended {fs : FS} {i : Ino} {C t : Bytes} (h : fs.files i = ⟨C, C ++ t, [.write C.length t]⟩) :
    applyOps (fs.files i).pend (fs.files i).dur = C ++ t := by
  rw [h]; simp [Mochi.Crash.applyOps, write_end]

theorem good_syncO {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.syncO lo ll b))
    (hn : walNext (.syncO lo ll b) = .call x k) (hs : Step p fs x r fs') :
    ∃ G', proj G' = proj G ∧ GoodT G' F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, G₀, Os, Rs, y, io, il, rfl, hst, hne, hO, hR, hl, ho, rfl, rfl, hfO, hfR, hdy⟩ := hg
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  have hrep : ∀ fs₁ : FS, CrashOKP (PO (G₀ ++ [(b, false, false)]) F) (PR (G₀ ++ [(b, false, false)]) F) fs₁ →
      Bnd fs₁ → GenInv fs₁ → CleanInv fs₁ → StoreAt fs₁ y io il → fs₁.files il = exactF (frames Rs) →
      fs₁.ents .store dirtyF ≠ none → (frames Os).IsPrefix (fs₁.files io).cache →
      (frames Os).IsPrefix (applyOps (fs₁.files io).pend (fs₁.files io).dur) →
      GoodT (G₀ ++ [(b, false, false)]) F fs₁ (.repairTrunc objF (frames Os).length (frames Os).length (frames Rs).length) :=
    fun fs₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      ⟨h1, h2, h3, h4, G₀, b, Os, Rs, y, io, il, h5, hne, hO, hR, hfO, hfR, h7,
        Or.inl ⟨rfl, rfl, h6, rfl, rfl, rfl, h8, h9⟩⟩
  rcases step_fsync hs with ⟨y', i, b0, hy', hi, hp, rfl, hr⟩ | ⟨rfl, rfl⟩
  · rw [hsy] at hy'; cases hy'; rw [hio] at hi; cases hi
    obtain ⟨g2, g3, g4⟩ := serve_glob_sync hp hdy hb hgen
    have hst' := storeAt_sync hp hst
    have hl' : (syncFileFS fs io b0).files il = exactF (frames Rs) := by rw [syncFileFS_files (Ne.symm hne)]; exact hl
    by_cases hro : r = .ok
    · subst hro
      have hb0 : b0 = frames (Os ++ b.objs) := by rw [hr rfl, sync_appended ho, frames_append]
      subst hb0
      have hio' : (syncFileFS fs io (frames (Os ++ b.objs))).files io = exactF (frames (Os ++ b.objs)) := by
        simp [syncFileFS, FS.setFile, ho, exactF, frames_append]
      refine ⟨G₀ ++ [(b, false, true)], by simp [Mochi.Crash.Proof.proj], ?_⟩
      refine ⟨crashOK_store hst' (fun b' hb' => ?_) (fun b' hb' => ?_), g2, g3, g4, G₀, Os, Rs, y, io, il, rfl, hst',
        hne, hO, hR, hio', hl', by simp [frames_append], rfl, hfO, hfR, hdy⟩
      · rw [fileRd_exact hio' hb', readLog_frames]; exact po_full hO hfO
      · rw [fileRd_exact hl' hb']; exact pr_frames (rok_snoc0 hR) hfR
    · refine ⟨_, rfl, ?_⟩
      have hok' := crashOK_narrow hok (fun V hV => view_syncFile hp hV)
      have h8 : (frames Os).IsPrefix ((syncFileFS fs io b0).files io).cache := by
        simp [syncFileFS, FS.setFile, ho]
      have h9 : (frames Os).IsPrefix (applyOps ((syncFileFS fs io b0).files io).pend ((syncFileFS fs io b0).files io).dur) := by
        simp only [syncFileFS, FS.setFile, ↓reduceIte, Mochi.Crash.applyOps, List.foldl_nil]
        rw [ho] at hp; obtain ⟨m, -, rfl⟩ := persist_write_end hp; exact List.prefix_append _ _
      cases r <;> first | exact absurd rfl hro | exact hrep _ hok' g2 g3 g4 hst' hl' hdy h8 h9
  · exact ⟨_, rfl, hrep _ hok hb hgen hcl hst hl hdy (by rw [ho]; exact List.prefix_append _ _)
      (by rw [sync_appended ho]; exact List.prefix_append _ _)⟩

theorem good_syncL {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.syncL lo ll b))
    (hn : walNext (.syncL lo ll b) = .call x k) (hs : Step p fs x r fs') : GoodT G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, G₀, Os, Rs, y, io, il, rfl, hst, hne, hO, hR, ho, hl, rfl, rfl, hfO, hfR, hdy⟩ := hg
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  have hrep : ∀ fs₁ : FS, CrashOKP (PO (G₀ ++ [(b, false, true)]) F) (PR (G₀ ++ [(b, false, true)]) F) fs₁ →
      Bnd fs₁ → GenInv fs₁ → CleanInv fs₁ → StoreAt fs₁ y io il → fs₁.files io = exactF (frames (Os ++ b.objs)) →
      fs₁.ents .store dirtyF ≠ none → (frames Rs).IsPrefix (fs₁.files il).cache →
      (frames Rs).IsPrefix (applyOps (fs₁.files il).pend (fs₁.files il).dur) →
      GoodT (G₀ ++ [(b, false, true)]) F fs₁
        (.repairTrunc logF (frames Rs).length (frames (Os ++ b.objs)).length (frames Rs).length) :=
    fun fs₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      ⟨h1, h2, h3, h4, G₀, b, Os, Rs, y, io, il, h5, hne, hO, hR, hfO, hfR, h7,
        Or.inr ⟨rfl, rfl, h6, rfl, rfl, rfl, h8, h9⟩⟩
  rcases step_fsync hs with ⟨y', i, b0, hy', hi, hp, rfl, hr⟩ | ⟨rfl, rfl⟩
  · rw [hsy] at hy'; cases hy'; rw [hil] at hi; cases hi
    obtain ⟨g2, g3, g4⟩ := serve_glob_sync hp hdy hb hgen
    have hst' := storeAt_sync hp hst
    have ho' : (syncFileFS fs il b0).files io = exactF (frames (Os ++ b.objs)) := by
      rw [syncFileFS_files hne]; exact ho
    by_cases hro : r = .ok
    · subst hro
      have hb0 : b0 = frames (Rs ++ b.recs) := by rw [hr rfl, sync_appended hl, frames_append]
      subst hb0
      have hil' : (syncFileFS fs il (frames (Rs ++ b.recs))).files il = exactF (frames (Rs ++ b.recs)) := by
        simp [syncFileFS, FS.setFile, hl, exactF, frames_append]
      refine ⟨crashOK_store hst' (fun b' hb' => ?_) (fun b' hb' => ?_), g2, g3, g4, G₀, Os, Rs, y, io, il, rfl, hst',
        hne, hO, hR, ho', hil', rfl, rfl, hfO, hfR, hdy⟩
      · rw [fileRd_exact ho' hb', readLog_frames]; exact po_full hO hfO
      · rw [fileRd_exact hil' hb', readLog_frames]; exact pr_full hR hfR
    · have hok' := crashOK_narrow hok (fun V hV => view_syncFile hp hV)
      have h8 : (frames Rs).IsPrefix ((syncFileFS fs il b0).files il).cache := by
        simp [syncFileFS, FS.setFile, hl]
      have h9 : (frames Rs).IsPrefix (applyOps ((syncFileFS fs il b0).files il).pend ((syncFileFS fs il b0).files il).dur) := by
        simp only [syncFileFS, FS.setFile, ↓reduceIte, Mochi.Crash.applyOps, List.foldl_nil]
        rw [hl] at hp; obtain ⟨m, -, rfl⟩ := persist_write_end hp; exact List.prefix_append _ _
      cases r <;> first | exact absurd rfl hro | exact hrep _ hok' g2 g3 g4 hst' ho' hdy h8 h9
  · exact hrep _ hok hb hgen hcl hst ho hdy (by rw [hl]; exact List.prefix_append _ _)
      (by rw [sync_appended hl]; exact List.prefix_append _ _)

/-! ## Repair -/

/-- What a view can hold in a file just truncated back to `C`. -/
theorem fileRd_trunc {fs : FS} {i : Ino} {n : Nat} {C b : Bytes} (hc : (fs.files i).cache.take n = C)
    (hd : (applyOps (fs.files i).pend (fs.files i).dur).take n = C) (hb : FileRd (fileOpFS fs i (.trunc n)) i b) :
    b = C ∨ Persist (fs.files i).dur (fs.files i).pend b := by
  rcases (fileRd_fileOp hb).2 rfl with e | e
  · left; rw [e]; exact hc
  · rcases persist_snoc e with h | h | ⟨_, _, _, he, -, -⟩
    · exact Or.inr h
    · left; rw [h]; exact hd
    · cases he

theorem good_repairTrunc {f : Name} {n lo ll : Nat} (hg : GoodT G F fs (.repairTrunc f n lo ll))
    (hn : walNext (.repairTrunc f n lo ll) = .call x k) (hs : Step p fs x r fs') : GoodT G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, G₀, b, Os, Rs, y, io, il, hst, hne, hO, hR, hfO, hfR, hdy, hcase⟩ := hg
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  obtain ⟨hP0, hQ0⟩ := fileOK_of_crashOK hst hne hok
  rcases step_trunc hs with ⟨y', i, hy', hi, rfl, rfl⟩ | ⟨hr, rfl⟩
  · rw [hsy] at hy'
    cases hy'
    rcases hcase with ⟨rfl, rfl, hl, rfl, rfl, rfl, hpc, hpd⟩ | ⟨rfl, rfl, ho, rfl, rfl, rfl, hpc, hpd⟩
    · rw [hio] at hi; cases hi
      obtain ⟨g2, g3, g4⟩ := serve_glob_fileOp (op := .trunc (frames Os).length) (Or.inl rfl) hst hdy hb hgen
      have hst' := storeAt_fileOp (i := io) (op := .trunc (frames Os).length) hst
      refine ⟨crashOK_store hst' (fun b' hb' => ?_) (fun b' hb' => hQ0 b' ((fileRd_fileOp hb').1 (Ne.symm hne))),
        g2, g3, g4, G₀, b, Os, Rs, y, io, il, hst', hne, hO, hR, hfO, hfR, hdy,
        Or.inl ⟨rfl, rfl, by rw [fileOpFS_files (Ne.symm hne)]; exact hl, rfl, rfl, ?_, ?_⟩⟩
      · rcases fileRd_trunc (prefix_take hpc) (prefix_take hpd) hb' with rfl | h
        · exact po_frames (ook_snoc0 hO) hfO
        · exact hP0 b' (Or.inr h)
      · simp [fileOpFS, FS.setFile, FOp.apply, prefix_take hpc]
      · simp only [fileOpFS, FS.setFile, ↓reduceIte]; rw [applyOps_snoc]; exact prefix_take hpd
    · rw [hil] at hi; cases hi
      obtain ⟨g2, g3, g4⟩ := serve_glob_fileOp (op := .trunc (frames Rs).length) (Or.inr rfl) hst hdy hb hgen
      have hst' := storeAt_fileOp (i := il) (op := .trunc (frames Rs).length) hst
      refine ⟨crashOK_store hst' (fun b' hb' => hP0 b' ((fileRd_fileOp hb').1 hne)) (fun b' hb' => ?_),
        g2, g3, g4, G₀, b, Os, Rs, y, io, il, hst', hne, hO, hR, hfO, hfR, hdy,
        Or.inr ⟨rfl, rfl, by rw [fileOpFS_files hne]; exact ho, rfl, rfl, ?_, ?_⟩⟩
      · rcases fileRd_trunc (prefix_take hpc) (prefix_take hpd) hb' with rfl | h
        · exact pr_frames (rok_snoc0 hR) hfR
        · exact hQ0 b' (Or.inr h)
      · simp [fileOpFS, FS.setFile, FOp.apply, prefix_take hpc]
      · simp only [fileOpFS, FS.setFile, ↓reduceIte]; rw [applyOps_snoc]; exact prefix_take hpd
  · cases r <;> first | exact absurd rfl hr | exact good_stop hok hb hgen hcl

theorem good_repairSync {f : Name} {lo ll : Nat} (hg : GoodT G F fs (.repairSync f lo ll))
    (hn : walNext (.repairSync f lo ll) = .call x k) (hs : Step p fs x r fs') : GoodT G F fs' (k r) := by
  cases hn
  obtain ⟨hok, hb, hgen, hcl, G₀, b, Os, Rs, y, io, il, hst, hne, hO, hR, hfO, hfR, hdy, hcase⟩ := hg
  obtain ⟨hsy, hio, hil⟩ := storeAt_k hst
  rcases step_fsync hs with ⟨y', i, b0, hy', hi, hp, rfl, hr⟩ | ⟨rfl, rfl⟩
  · rw [hsy] at hy'; cases hy'
    obtain ⟨g2, g3, g4⟩ := serve_glob_sync hp hdy hb hgen
    have hok' := crashOK_narrow hok (fun V hV => view_syncFile hp hV)
    have hst' := storeAt_sync hp hst
    by_cases hro : r = .ok
    · subst hro
      rcases hcase with ⟨rfl, rfl, hl, rfl, rfl, hc, hd⟩ | ⟨rfl, rfl, ho, rfl, rfl, hc, hd⟩
      · rw [hio] at hi; cases hi
        refine ⟨hok', g2, g3, g4, Os, Rs, ⟨y, io, il, hst', hne, ?_, by rw [syncFileFS_files (Ne.symm hne)]; exact hl,
          ook_snoc0 hO, rok_snoc0 hR, hfO, hfR⟩, rfl, rfl⟩
        simp only [syncFileFS, FS.setFile, ↓reduceIte, exactF]; rw [hr rfl, hd, hc]
      · rw [hil] at hi; cases hi
        refine ⟨hok', g2, g3, g4, Os ++ b.objs, Rs, ⟨y, io, il, hst', hne, by rw [syncFileFS_files hne]; exact ho, ?_,
          ook_full hO, rok_snoc0 hR, hfO.trans (List.prefix_append _ _), hfR⟩, rfl, rfl⟩
        simp only [syncFileFS, FS.setFile, ↓reduceIte, exactF]; rw [hr rfl, hd, hc]
    · cases r <;> first | exact absurd rfl hro | exact ⟨hok', g2, g3, g4, trivial⟩
  · exact good_stop hok hb hgen hcl

/-! ## Emissions, input, crashes -/

theorem settled_ne {fs : FS} {y : DId} {io il : Ino} (hb : Bnd fs) (h : StoreAt fs y io il) : io ≠ il := by
  obtain ⟨-, ho, hl⟩ := storeAt_k h
  intro e; subst e
  exact absurd (hb.inj _ (isView_k fs) y objF logF io ho hl) (by decide)

theorem valid_frames (c : Bytes) : valid c = frames (readLog c) := rfl

/-- After recovery reports, the floor rises to what it reported. -/
theorem good_recovered {co cl : Bytes} (hg : GoodT G F fs (.recovered co cl)) :
    GoodT G (readLog co, readLog cl) fs (.serve (valid co).length (valid cl).length) := by
  obtain ⟨hok, hb, hgen, hcl, ⟨ho, hr⟩, y, io, il, ⟨hst, hpo, hdo, hpl, hdl⟩, hco, hcl'⟩ := hg
  have hne := settled_ne hb hst
  have fo : fs.files io = exactF (frames (readLog co)) := by
    rw [← valid_frames, ← hco]; cases e : fs.files io; simp_all [exactF]
  have fl : fs.files il = exactF (frames (readLog cl)) := by
    rw [← valid_frames, ← hcl']; cases e : fs.files il; simp_all [exactF]
  refine ⟨crashOK_store hst (fun b hb' => ?_) (fun b hb' => ?_), hb, hgen, hcl, readLog co, readLog cl,
    ⟨y, io, il, hst, hne, fo, fl, ho.1, hr.1, List.prefix_refl _, List.prefix_refl _⟩, rfl, rfl⟩
  · rw [fileRd_exact fo hb', readLog_frames]; exact ⟨ho.1, List.prefix_refl _⟩
  · rw [fileRd_exact fl hb', readLog_frames]; exact ⟨hr.1, List.prefix_refl _⟩

/-- The fast path reports a clean store; the floor rises to it. -/
theorem good_fastRec {co cl : Bytes} (hg : GoodT G F fs (.fastRec co cl)) :
    GoodT G (readLog co, readLog cl) fs (.serve co.length cl.length) := by
  obtain ⟨hok, hb, hgen, hcl, ⟨ho, hr⟩, ⟨y, io, il, ⟨hst, hpo, hdo, hpl, hdl⟩, hco, hcl'⟩, hvo, hvl⟩ := hg
  have hne := settled_ne hb hst
  have fo : fs.files io = exactF (frames (readLog co)) := by
    rw [← valid_frames, hvo, ← hco]; cases e : fs.files io; simp_all [exactF]
  have fl : fs.files il = exactF (frames (readLog cl)) := by
    rw [← valid_frames, hvl, ← hcl']; cases e : fs.files il; simp_all [exactF]
  refine ⟨crashOK_store hst (fun b hb' => ?_) (fun b hb' => ?_), hb, hgen, hcl, readLog co, readLog cl,
    ⟨y, io, il, hst, hne, fo, fl, ho.1, hr.1, List.prefix_refl _, List.prefix_refl _⟩,
    by rw [← valid_frames, hvo], by rw [← valid_frames, hvl]⟩
  · rw [fileRd_exact fo hb', readLog_frames]; exact ⟨ho.1, List.prefix_refl _⟩
  · rw [fileRd_exact fl hb', readLog_frames]; exact ⟨hr.1, List.prefix_refl _⟩

theorem good_begin {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.begin lo ll b)) :
    GoodT (G ++ [(b, false, false)]) F fs (.markB lo ll b) := by
  obtain ⟨hok, hb, hgen, hcl, Os, Rs, hsv, rfl, rfl⟩ := hg
  exact ⟨crashOK_mono hok (fun _ h => po_snoc0 h) (fun _ h => pr_snoc0 h), hb, hgen, hcl, G, Os, Rs, rfl, hsv,
    rfl, rfl⟩

theorem good_ack {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.ack lo ll b)) :
    ∃ G₀, G = G₀ ++ [(b, false, true)] ∧
      GoodT (ackLast G) F fs (.unmarkB lo (ll + (frames b.recs).length)) := by
  obtain ⟨hok, hb, hgen, hcl, G₀, Os, Rs, y, io, il, rfl, hst, hne, hO, hR, ho, hl, rfl, rfl, hfO, hfR, -⟩ := hg
  refine ⟨G₀, rfl, ?_⟩
  rw [ackLast_snoc]
  refine ⟨crashOK_store hst (fun b' hb' => ?_) (fun b' hb' => ?_), hb, hgen, hcl, Os ++ b.objs, Rs ++ b.recs,
    ⟨y, io, il, hst, hne, ho, hl, ook_full hO, rok_full hR, hfO.trans (List.prefix_append _ _),
      hfR.trans (List.prefix_append _ _)⟩, rfl, by simp [frames_append]⟩
  · rw [fileRd_exact ho hb', readLog_frames]; exact po_full hO hfO
  · rw [fileRd_exact hl hb', readLog_frames]; exact pr_full hR hfR

theorem good_crash {P Q : List Bytes → Prop} {c : Ctl} (hg : Good P Q G F fs c) (hc : Crash fs fs') :
    Good P Q G F fs' .bootO :=
  ⟨crashOK_narrow hg.1 (fun _ hV => view_crash hc hV), bnd_crash hg.2.1 hc, gen_crash hc hg.2.2.1,
    clean_crash hc hg.2.2.2.1, trivial⟩

theorem views_empty {V : View} (h : IsView FS.empty V) : V.pc = (fun _ => none) ∧ ∀ y, V.dc y = (fun _ => none) := by
  rcases h with rfl | ⟨⟨k, -, e⟩, hd, -⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨by rw [e]; simp [FS.empty, applyPOps], fun y => ?_⟩
    obtain ⟨j, -, e'⟩ := hd y; rw [e']; simp [FS.empty, SDir.empty, applyDOps]

theorem good_init : GoodT [] ([], []) FS.empty .bootO := by
  refine ⟨fun V hV o r hr => ?_, ⟨fun V hV d y h => ?_, fun V hV y f i h => ?_, fun V hV y f g i h => ?_,
    fun V hV a b y h => ?_⟩, fun V hV k h => ?_, fun y io il h => ?_, trivial⟩
  · obtain ⟨hp, -⟩ := views_empty hV
    obtain ⟨d, hc, rfl, rfl⟩ := hr
    have hn : ∀ d', V.pc d' = none := fun d' => by rw [hp]
    cases hc with
    | store h => exact absurd (hn _) h
    | stg _ hd _ => exact absurd (by simp [hasDone, View.ino, hn]) hd
    | old _ _ h => exact absurd (hn _) h
    | none => simp only [srcC, readLog_nil]; exact ⟨⟨.nil, List.nil_prefix⟩, ⟨.nil, List.nil_prefix⟩⟩
  · rw [(views_empty hV).1] at h; cases h
  · rw [(views_empty hV).2] at h; cases h
  · rw [(views_empty hV).2] at h; cases h
  · rw [(views_empty hV).1] at h; cases h
  · rw [(views_empty hV).1] at h; exact absurd rfl h
  · simp [FS.empty] at h

end Mochi.Swap.Proof
