import Mochi.Crash.Proof.Boot

/-!
# Serving keeps the invariant

One lemma per control state of serving, and the lemmas for emissions,
input and crashes. The ghost state changes in three places:

* `begin b` appends `b` (not acknowledged, objects not durable);
* a successful `fsync` of the objects marks the last batch's objects durable;
* `ack` marks the last batch acknowledged.
-/

namespace Mochi.Crash.Proof

open Mochi.Crash
open Mochi.Impl (frames readLog readLog_frames readLog_append)

/-! ## Bytes and the ghost state -/

theorem applyOps_single (o : FOp) (b : Bytes) : applyOps [o] b = o.apply b := rfl

theorem persist_write_end {C d b : Bytes} (h : Persist C [FOp.write C.length d] b) :
    ∃ m, m ≤ d.length ∧ b = C ++ d.take m := by
  rcases persist_snoc (ops := []) (by simpa using h) with h | h | ⟨off, d', j, he, hj, hb⟩
  · exact ⟨0, Nat.zero_le _, by rw [persist_nil.1 h]; simp⟩
  · exact ⟨d.length, Nat.le_refl _, by rw [h, applyOps_nil, write_end, List.take_length]⟩
  · cases he
    exact ⟨j, Nat.le_of_lt hj, by rw [hb, applyOps_nil, write_end]⟩

theorem ook_snoc0 {G : GB} {os : List Bytes} {b : Batch} (h : OOK G os) :
    OOK (G ++ [(b, false, false)]) os := by
  have := OOK.snoc (b := b) (a := false) (d := false) (q := 0) h (Nat.zero_le _) (by simp)
  simpa using this

theorem rok_snoc0 {G : GB} {rs : List Bytes} {b : Batch} {d : Bool} (h : ROK G rs) :
    ROK (G ++ [(b, false, d)]) rs := by
  have := ROK.snoc (b := b) (a := false) (d := d) (p := 0) h (Nat.zero_le _) (by simp) (by simp)
  simpa using this

theorem ook_full {G : GB} {os : List Bytes} {b : Batch} {a d : Bool} (h : OOK G os) :
    OOK (G ++ [(b, a, d)]) (os ++ b.objs) := by
  have := OOK.snoc (b := b) (a := a) (d := d) (q := b.objs.length) h (Nat.le_refl _) (fun _ => rfl)
  simpa using this

theorem rok_full {G : GB} {rs : List Bytes} {b : Batch} {a : Bool} (h : ROK G rs) :
    ROK (G ++ [(b, a, true)]) (rs ++ b.recs) := by
  have := ROK.snoc (b := b) (a := a) (d := true) (p := b.recs.length) h (Nat.le_refl _)
    (fun _ => rfl) (fun _ => rfl)
  simpa using this

/-- A torn tail of a batch's objects is allowed while they are not durable. -/
theorem ook_tail {G : GB} {Os : List Bytes} {b : Batch} (h : OOK G Os) (m : Nat) :
    OOK (G ++ [(b, false, false)]) (readLog (frames Os ++ (frames b.objs).take m)) := by
  obtain ⟨q, hq, he, -⟩ := Proof.readLog_take Os b.objs m
  rw [he]
  exact OOK.snoc h hq (by simp)

/-- A torn tail of a batch's records is allowed once its objects are durable. -/
theorem rok_tail {G : GB} {Rs : List Bytes} {b : Batch} (h : ROK G Rs) (m : Nat) :
    ROK (G ++ [(b, false, true)]) (readLog (frames Rs ++ (frames b.recs).take m)) := by
  obtain ⟨q, hq, he, -⟩ := Proof.readLog_take Rs b.recs m
  rw [he]
  exact ROK.snoc h hq (by simp) (fun _ => rfl)

theorem proj_snoc (G : GB) (x : Batch × Bool × Bool) : proj (G ++ [x]) = proj G ++ [(x.1, x.2.1)] := by
  simp [proj]

theorem proj_ackLast (G : GB) (x : Batch × Bool × Bool) :
    proj (ackLast (G ++ [x])) = markLast (proj (G ++ [x])) := by
  rw [ackLast_snoc, proj_snoc, proj_snoc, markLast_snoc]

/-! ## With the floor -/

theorem po_snoc0 {G : GB} {F : List Bytes × List Bytes} {os : List Bytes} {b : Batch} (h : PO G F os) :
    PO (G ++ [(b, false, false)]) F os := ⟨ook_snoc0 h.1, h.2⟩

theorem pr_snoc0 {G : GB} {F : List Bytes × List Bytes} {rs : List Bytes} {b : Batch} {d : Bool}
    (h : PR G F rs) : PR (G ++ [(b, false, d)]) F rs := ⟨rok_snoc0 h.1, h.2⟩

theorem po_tail {G : GB} {F : List Bytes × List Bytes} {Os : List Bytes} {b : Batch} (h : OOK G Os)
    (hf : F.1 <+: Os) (m : Nat) :
    PO (G ++ [(b, false, false)]) F (readLog (frames Os ++ (frames b.objs).take m)) := by
  refine ⟨ook_tail h m, ?_⟩
  obtain ⟨q, -, he, -⟩ := Proof.readLog_take Os b.objs m
  rw [he]; exact hf.trans (List.prefix_append _ _)

theorem pr_tail {G : GB} {F : List Bytes × List Bytes} {Rs : List Bytes} {b : Batch} (h : ROK G Rs)
    (hf : F.2 <+: Rs) (m : Nat) :
    PR (G ++ [(b, false, true)]) F (readLog (frames Rs ++ (frames b.recs).take m)) := by
  refine ⟨rok_tail h m, ?_⟩
  obtain ⟨q, -, he, -⟩ := Proof.readLog_take Rs b.recs m
  rw [he]; exact hf.trans (List.prefix_append _ _)

theorem po_full {G : GB} {F : List Bytes × List Bytes} {Os : List Bytes} {b : Batch} {a d : Bool}
    (h : OOK G Os) (hf : F.1 <+: Os) : PO (G ++ [(b, a, d)]) F (Os ++ b.objs) :=
  ⟨ook_full h, hf.trans (List.prefix_append _ _)⟩

theorem pr_full {G : GB} {F : List Bytes × List Bytes} {Rs : List Bytes} {b : Batch} {a : Bool}
    (h : ROK G Rs) (hf : F.2 <+: Rs) : PR (G ++ [(b, a, true)]) F (Rs ++ b.recs) :=
  ⟨rok_full h, hf.trans (List.prefix_append _ _)⟩

/-- The ghost state and floor of T10. -/
abbrev GoodT (G : GB) (F : List Bytes × List Bytes) (fs : FS) (c : Ctl) : Prop :=
  Good (PO G F) (PR G F) G F fs c

/-! ## Two files in a single world -/

theorem durable_ne {fs : FS} {f g : Name} {C : Bytes} {i : Ino} (hgs : GS fs) (hf : f ∈ names4)
    (hg : g ∈ names4) (hfg : f ≠ g) (hci : fs.dcache f = some i) (hd : Durable fs g C) {F : File} :
    Durable (fs.setFile i F) g C := by
  obtain ⟨j, hdj, hcj, hfj⟩ := hd
  have hij : j ≠ i := by
    rintro rfl; exact hgs.inj _ (world_cache fs) f hf g hg hfg j hci hcj
  exact ⟨j, hdj, hcj, by rw [setFile_ne hij]; exact hfj⟩

theorem readable_other {fs : FS} {f g : Name} {i : Ino} {F : File} (hgs : GS fs) (hq : Quiet fs)
    (hd : fs.ddur f = some i) (hc : fs.dcache f = some i) (hf : f ∈ names4) (hg : g ∈ names4)
    (hfg : f ≠ g) {b : Bytes} (h : Readable (fs.setFile i F) g b) : Readable fs g b :=
  (readable_setFile (single_other hgs hq hd hc hf hg hfg)).1 h

theorem readable_setFile_single {fs : FS} {f : Name} {i : Ino} {F : File} (hr : fs.rdur = true)
    (hq : Quiet fs) (hf : f ∈ names4) (hd : fs.ddur f = some i) (hc : fs.dcache f = some i) {b : Bytes}
    (h : Readable (fs.setFile i F) f b) : b = F.cache ∨ Persist F.dur F.pend b := by
  have := (readable_single (fs := fs.setFile i F) hr hq hf hd hc).1 h
  rwa [setFile_eq] at this

/-! ## The steps -/

variable {G : GB} {F : List Bytes × List Bytes} {fs fs' : FS} {x : Call} {k : Ret → Ctl} {r : Ret}

theorem good_appendO {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.appendO lo ll b))
    (hn : walNext (.appendO lo ll b) = .call x k) (hs : Step fs x r fs') : GoodT G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, -, G₀, Os, Rs, rfl, ⟨hO, hR, hq, ⟨io, hdo, hco, hfo⟩, hDL, hfO, hfR⟩, rfl, rfl, hdy⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  have hrep : ∀ fs₁ : FS, CrashOK (G₀ ++ [(b, false, false)]) F fs₁ → GS fs₁ → fs₁.rcache = true →
      fs₁.rdur = true → Quiet fs₁ → fs₁.dcache dirtyF ≠ none →
      fs₁.ddur objF = some io → fs₁.dcache objF = some io → Durable fs₁ logF (frames Rs) →
      (frames Os).IsPrefix (fs₁.files io).cache →
      (frames Os).IsPrefix (applyOps (fs₁.files io).pend (fs₁.files io).dur) →
      GoodT (G₀ ++ [(b, false, false)]) F fs₁ (.repairTrunc objF (frames Os).length (frames Os).length (frames Rs).length) :=
    fun fs₁ h1 h2 hc1 hd1 h3 hy h4 h5 h6 h7 h8 =>
      ⟨h1, h2, root_of_true hc1 hd1, dirtyInv_present hy, G₀, b, Os, Rs, io, hO, hR, h3, h4, h5, hfO, hfR, hy,
        Or.inl ⟨rfl, rfl, h6, rfl, rfl, rfl, h7, h8⟩⟩
  rcases step_append hs with ⟨rfl, rfl | rfl⟩ | ⟨i, m, hi, hm, rfl, rfl⟩
  · exact hrep _ hok hgs hrc hrd hq hdy hdo hco hDL (by rw [hfo]; exact List.prefix_refl _) (by rw [hfo]; exact List.prefix_refl _)
  · exact hrep _ hok hgs hrc hrd hq hdy hdo hco hDL (by rw [hfo]; exact List.prefix_refl _) (by rw [hfo]; exact List.prefix_refl _)
  rw [hco] at hi; cases hi
  have hfile : (fs.files io) = ⟨frames Os, frames Os, []⟩ := hfo
  let Fl : File := { fs.files io with
    cache := (FOp.write (fs.files io).cache.length ((frames b.objs).take m)).apply (fs.files io).cache,
    pend := (fs.files io).pend ++ [.write (fs.files io).cache.length ((frames b.objs).take m)] }
  have hFc : Fl.cache = frames Os ++ (frames b.objs).take m := by
    simp only [Fl, hfile, write_end]
  have hFp : Fl.pend = [.write (frames Os).length ((frames b.objs).take m)] := by simp [Fl, hfile]
  have hFd : Fl.dur = frames Os := by simp [Fl, hfile]
  have hok' : CrashOK (G₀ ++ [(b, false, false)]) F (fs.setFile io Fl) := by
    refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
    · rcases readable_setFile_single hrd hq objF_mem hdo hco hb with rfl | hpb
      · rw [hFc]; exact po_tail hO hfO m
      · rw [hFp, hFd] at hpb
        obtain ⟨m', -, rfl⟩ := persist_write_end hpb
        rw [List.take_take]; exact po_tail hO hfO _
    · exact hok.2 b' (readable_other hgs hq hdo hco objF_mem logF_mem objF_ne_logF hb)
  have hgs' := gs_setFile (f := Fl) (i := io) hgs
  have hDL' := durable_ne hgs objF_mem logF_mem objF_ne_logF hco hDL (F := Fl)
  unfold writeRet
  split
  · rename_i hfull
    refine ⟨hok', hgs', root_of_true hrc hrd, dirtyInv_present hdy, G₀, Os, Rs, io, rfl, hO, hR, hq, hDL',
      hdo, hco, ?_, rfl, rfl, hfO, hfR, hdy⟩
    rw [setFile_eq]
    show (⟨Fl.dur, Fl.cache, Fl.pend⟩ : File) = _
    rw [hFd, hFc, hFp, hfull, List.take_length]
  · exact hrep _ hok' hgs' hrc hrd hq hdy hdo hco hDL' (by rw [setFile_eq, hFc]; exact List.prefix_append _ _)
      (by rw [setFile_eq, hFp, hFd]; simp only [applyOps, List.foldl_cons, List.foldl_nil, write_end]; exact List.prefix_append _ _)

theorem good_syncO {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.syncO lo ll b))
    (hn : walNext (.syncO lo ll b) = .call x k) (hs : Step fs x r fs') :
    ∃ G', proj G' = proj G ∧ GoodT G' F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, -, G₀, Os, Rs, io, rfl, hO, hR, hq, hDL, hdo, hco, hfo, rfl, rfl, hfO, hfR, hdy⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  have hrep : ∀ fs₁ : FS, CrashOK (G₀ ++ [(b, false, false)]) F fs₁ → GS fs₁ → fs₁.rcache = true →
      fs₁.rdur = true → Quiet fs₁ → fs₁.dcache dirtyF ≠ none →
      fs₁.ddur objF = some io → fs₁.dcache objF = some io → Durable fs₁ logF (frames Rs) →
      (frames Os).IsPrefix (fs₁.files io).cache →
      (frames Os).IsPrefix (applyOps (fs₁.files io).pend (fs₁.files io).dur) →
      GoodT (G₀ ++ [(b, false, false)]) F fs₁ (.repairTrunc objF (frames Os).length (frames Os).length (frames Rs).length) :=
    fun fs₁ h1 h2 hc1 hd1 h3 hy h4 h5 h6 h7 h8 =>
      ⟨h1, h2, root_of_true hc1 hd1, dirtyInv_present hy, G₀, b, Os, Rs, io, hO, hR, h3, h4, h5, hfO, hfR, hy,
        Or.inl ⟨rfl, rfl, h6, rfl, rfl, rfl, h7, h8⟩⟩
  rcases step_fsync hs with ⟨rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, x₀, hx, rfl⟩⟩
  · refine ⟨_, rfl, hrep _ hok hgs hrc hrd hq hdy hdo hco hDL ?_ ?_⟩
    · rw [hfo]; exact List.prefix_append _ _
    · rw [hfo]; simp only [applyOps, List.foldl_cons, List.foldl_nil, write_end]; exact List.prefix_append _ _
  · rw [hco] at hi; cases hi
    have hdur : applyOps (fs.files io).pend (fs.files io).dur = frames (Os ++ b.objs) := by
      rw [hfo]; simp [applyOps, List.foldl_cons, List.foldl_nil, write_end, frames_append]
    let Fl : File := { fs.files io with dur := applyOps (fs.files io).pend (fs.files io).dur, pend := [] }
    have hF : Fl = ⟨frames (Os ++ b.objs), frames (Os ++ b.objs), []⟩ := by
      simp only [Fl, hdur]; rw [hfo]; simp [frames_append]
    have hDO : Durable (fs.setFile io Fl) objF (frames (Os ++ b.objs)) :=
      ⟨io, hdo, hco, by rw [setFile_eq, hF]⟩
    have hDL' := durable_ne hgs objF_mem logF_mem objF_ne_logF hco hDL (F := Fl)
    refine ⟨G₀ ++ [(b, false, true)], by simp [proj_snoc], ?_, gs_setFile hgs, root_of_true hrc hrd,
      dirtyInv_present hdy, G₀, Os, Rs, rfl, hO, hR, hq, hDO, hDL', by simp [frames_append], rfl, hfO, hfR, hdy⟩
    refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
    · rw [readable_durable (fs := fs.setFile io Fl) hrd hq objF_mem hDO hb, readLog_frames]; exact po_full hO hfO
    · have := readable_durable hrd hq logF_mem hDL
        (readable_other hgs hq hdo hco objF_mem logF_mem objF_ne_logF hb)
      rw [this, readLog_frames]; exact ⟨rok_snoc0 hR, hfR⟩
  · rw [hco] at hi; cases hi
    obtain ⟨m, -, rfl⟩ : ∃ m, m ≤ (frames b.objs).length ∧ x₀ = frames Os ++ (frames b.objs).take m := by
      rw [hfo] at hx; exact persist_write_end hx
    refine ⟨_, rfl, hrep _ (crashOK_narrow hok fun _ _ _ h => readable_sync hx h) (gs_setFile hgs) hrc hrd hq
      hdy hdo hco (durable_ne hgs objF_mem logF_mem objF_ne_logF hco hDL) ?_ ?_⟩
    · rw [setFile_eq]; show (frames Os).IsPrefix (fs.files io).cache; rw [hfo]; exact List.prefix_append _ _
    · rw [setFile_eq]; exact List.prefix_append _ _

theorem good_appendL {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.appendL lo ll b))
    (hn : walNext (.appendL lo ll b) = .call x k) (hs : Step fs x r fs') : GoodT G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, -, G₀, Os, Rs, rfl, hO, hR, hq, hDO, ⟨il, hdl, hcl, hfl⟩, rfl, rfl, hfO, hfR, hdy⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  have hrep : ∀ fs₁ : FS, CrashOK (G₀ ++ [(b, false, true)]) F fs₁ → GS fs₁ → fs₁.rcache = true →
      fs₁.rdur = true → Quiet fs₁ → fs₁.dcache dirtyF ≠ none →
      fs₁.ddur logF = some il → fs₁.dcache logF = some il → Durable fs₁ objF (frames (Os ++ b.objs)) →
      (frames Rs).IsPrefix (fs₁.files il).cache →
      (frames Rs).IsPrefix (applyOps (fs₁.files il).pend (fs₁.files il).dur) →
      GoodT (G₀ ++ [(b, false, true)]) F fs₁
        (.repairTrunc logF (frames Rs).length (frames (Os ++ b.objs)).length (frames Rs).length) :=
    fun fs₁ h1 h2 hc1 hd1 h3 hy h4 h5 h6 h7 h8 =>
      ⟨h1, h2, root_of_true hc1 hd1, dirtyInv_present hy, G₀, b, Os, Rs, il, hO, hR, h3, h4, h5, hfO, hfR, hy,
        Or.inr ⟨rfl, rfl, h6, rfl, rfl, rfl, h7, h8⟩⟩
  rcases step_append hs with ⟨rfl, rfl | rfl⟩ | ⟨i, m, hi, hm, rfl, rfl⟩
  · exact hrep _ hok hgs hrc hrd hq hdy hdl hcl hDO (by rw [hfl]; exact List.prefix_refl _) (by rw [hfl]; exact List.prefix_refl _)
  · exact hrep _ hok hgs hrc hrd hq hdy hdl hcl hDO (by rw [hfl]; exact List.prefix_refl _) (by rw [hfl]; exact List.prefix_refl _)
  rw [hcl] at hi; cases hi
  have hfile : (fs.files il) = ⟨frames Rs, frames Rs, []⟩ := hfl
  let Fl : File := { fs.files il with
    cache := (FOp.write (fs.files il).cache.length ((frames b.recs).take m)).apply (fs.files il).cache,
    pend := (fs.files il).pend ++ [.write (fs.files il).cache.length ((frames b.recs).take m)] }
  have hFc : Fl.cache = frames Rs ++ (frames b.recs).take m := by simp only [Fl, hfile, write_end]
  have hFp : Fl.pend = [.write (frames Rs).length ((frames b.recs).take m)] := by simp [Fl, hfile]
  have hFd : Fl.dur = frames Rs := by simp [Fl, hfile]
  have hok' : CrashOK (G₀ ++ [(b, false, true)]) F (fs.setFile il Fl) := by
    refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
    · exact hok.1 b' (readable_other hgs hq hdl hcl logF_mem objF_mem objF_ne_logF.symm hb)
    · rcases readable_setFile_single hrd hq logF_mem hdl hcl hb with rfl | hpb
      · rw [hFc]; exact pr_tail hR hfR m
      · rw [hFp, hFd] at hpb
        obtain ⟨m', -, rfl⟩ := persist_write_end hpb
        rw [List.take_take]; exact pr_tail hR hfR _
  have hgs' := gs_setFile (f := Fl) (i := il) hgs
  have hDO' := durable_ne hgs logF_mem objF_mem objF_ne_logF.symm hcl hDO (F := Fl)
  unfold writeRet
  split
  · rename_i hfull
    refine ⟨hok', hgs', root_of_true hrc hrd, dirtyInv_present hdy, G₀, Os, Rs, il, rfl, hO, hR, hq, hDO',
      hdl, hcl, ?_, rfl, rfl, hfO, hfR, hdy⟩
    rw [setFile_eq]
    show (⟨Fl.dur, Fl.cache, Fl.pend⟩ : File) = _
    rw [hFd, hFc, hFp, hfull, List.take_length]
  · exact hrep _ hok' hgs' hrc hrd hq hdy hdl hcl hDO' (by rw [setFile_eq, hFc]; exact List.prefix_append _ _)
      (by rw [setFile_eq, hFp, hFd]; simp only [applyOps, List.foldl_cons, List.foldl_nil, write_end]; exact List.prefix_append _ _)

theorem good_syncL {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.syncL lo ll b))
    (hn : walNext (.syncL lo ll b) = .call x k) (hs : Step fs x r fs') : GoodT G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, -, G₀, Os, Rs, il, rfl, hO, hR, hq, hDO, hdl, hcl, hfl, rfl, rfl, hfO, hfR, hdy⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  have hrep : ∀ fs₁ : FS, CrashOK (G₀ ++ [(b, false, true)]) F fs₁ → GS fs₁ → fs₁.rcache = true →
      fs₁.rdur = true → Quiet fs₁ → fs₁.dcache dirtyF ≠ none →
      fs₁.ddur logF = some il → fs₁.dcache logF = some il → Durable fs₁ objF (frames (Os ++ b.objs)) →
      (frames Rs).IsPrefix (fs₁.files il).cache →
      (frames Rs).IsPrefix (applyOps (fs₁.files il).pend (fs₁.files il).dur) →
      GoodT (G₀ ++ [(b, false, true)]) F fs₁
        (.repairTrunc logF (frames Rs).length (frames (Os ++ b.objs)).length (frames Rs).length) :=
    fun fs₁ h1 h2 hc1 hd1 h3 hy h4 h5 h6 h7 h8 =>
      ⟨h1, h2, root_of_true hc1 hd1, dirtyInv_present hy, G₀, b, Os, Rs, il, hO, hR, h3, h4, h5, hfO, hfR, hy,
        Or.inr ⟨rfl, rfl, h6, rfl, rfl, rfl, h7, h8⟩⟩
  rcases step_fsync hs with ⟨rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, x₀, hx, rfl⟩⟩
  · refine hrep _ hok hgs hrc hrd hq hdy hdl hcl hDO ?_ ?_
    · rw [hfl]; exact List.prefix_append _ _
    · rw [hfl]; simp only [applyOps, List.foldl_cons, List.foldl_nil, write_end]; exact List.prefix_append _ _
  · rw [hcl] at hi; cases hi
    let Fl : File := { fs.files il with dur := applyOps (fs.files il).pend (fs.files il).dur, pend := [] }
    have hF : Fl = ⟨frames (Rs ++ b.recs), frames (Rs ++ b.recs), []⟩ := by
      simp only [Fl]; rw [hfl]; simp [applyOps, List.foldl_cons, List.foldl_nil, write_end, frames_append]
    refine ⟨crashOK_narrow hok fun _ _ _ h => readable_sync (persist_full _ _) h, gs_setFile hgs,
      root_of_true hrc hrd, dirtyInv_present hdy,
      G₀, Os, Rs, rfl, hO, hR, hq, durable_ne hgs logF_mem objF_mem objF_ne_logF.symm hcl hDO,
      ⟨il, hdl, hcl, by rw [setFile_eq]; exact hF⟩, rfl, rfl, hfO, hfR, hdy⟩
  · rw [hcl] at hi; cases hi
    obtain ⟨m, -, rfl⟩ : ∃ m, m ≤ (frames b.recs).length ∧ x₀ = frames Rs ++ (frames b.recs).take m := by
      rw [hfl] at hx; exact persist_write_end hx
    refine hrep _ (crashOK_narrow hok fun _ _ _ h => readable_sync hx h) (gs_setFile hgs) hrc hrd hq hdy hdl hcl
      (durable_ne hgs logF_mem objF_mem objF_ne_logF.symm hcl hDO) ?_ ?_
    · rw [setFile_eq]; show (frames Rs).IsPrefix (fs.files il).cache; rw [hfl]; exact List.prefix_append _ _
    · rw [setFile_eq]; exact List.prefix_append _ _

theorem prefix_take {l p : Bytes} (h : p.IsPrefix l) : l.take p.length = p := by
  obtain ⟨t, rfl⟩ := h; simp

theorem good_repairTrunc {f : Name} {n lo ll : Nat} (hg : GoodT G F fs (.repairTrunc f n lo ll))
    (hn : walNext (.repairTrunc f n lo ll) = .call x k) (hs : Step fs x r fs') : GoodT G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, G₀, b, Os, Rs, i, hO, hR, hq, hdf, hcf, hfO, hfR, hdy, hcase⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_trunc hs with ⟨rfl, hne⟩ | ⟨i', hi, rfl, rfl⟩
  · cases r <;> first | exact absurd rfl hne | exact good_stop hok hgs hrt hdi
  rw [hcf] at hi; cases hi
  let Fl : File := { fs.files i with
    cache := (FOp.trunc n).apply (fs.files i).cache
    pend := (fs.files i).pend ++ [FOp.trunc n] }
  have hpers : ∀ b', Persist Fl.dur Fl.pend b' →
      Persist (fs.files i).dur (fs.files i).pend b' ∨ b' = (applyOps (fs.files i).pend (fs.files i).dur).take n := by
    intro b' hb'
    rcases persist_snoc hb' with h | h | ⟨_, _, _, he, -, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · cases he
  have hgs' := gs_setFile (f := Fl) (i := i) hgs
  rcases hcase with ⟨rfl, rfl, hDL, rfl, rfl, rfl, hpc, hpd⟩ | ⟨rfl, rfl, hDO, rfl, rfl, rfl, hpc, hpd⟩
  · have hFc : Fl.cache = frames Os := prefix_take hpc
    have hFd : applyOps Fl.pend Fl.dur = frames Os := by
      show applyOps ((fs.files i).pend ++ [.trunc _]) (fs.files i).dur = _
      rw [applyOps_snoc]; exact prefix_take hpd
    refine ⟨⟨fun b' hb => ?_, fun b' hb => ?_⟩, hgs', root_of_true hrc hrd, dirtyInv_present hdy,
      G₀, b, Os, Rs, i, hO, hR, hq, hdf, hcf, hfO, hfR, hdy,
      Or.inl ⟨rfl, rfl, durable_ne hgs objF_mem logF_mem objF_ne_logF hcf hDL, rfl, rfl,
        by rw [setFile_eq]; exact hFc, by rw [setFile_eq]; exact hFd⟩⟩
    · rcases readable_setFile_single hrd hq objF_mem hdf hcf hb with rfl | hpb
      · rw [hFc, readLog_frames]; exact ⟨ook_snoc0 hO, hfO⟩
      · rcases hpers b' hpb with h | rfl
        · exact hok.1 b' ((readable_single hrd hq objF_mem hdf hcf).2 (Or.inr h))
        · rw [prefix_take hpd, readLog_frames]; exact ⟨ook_snoc0 hO, hfO⟩
    · exact hok.2 b' (readable_other hgs hq hdf hcf objF_mem logF_mem objF_ne_logF hb)
  · have hFc : Fl.cache = frames Rs := prefix_take hpc
    have hFd : applyOps Fl.pend Fl.dur = frames Rs := by
      show applyOps ((fs.files i).pend ++ [.trunc _]) (fs.files i).dur = _
      rw [applyOps_snoc]; exact prefix_take hpd
    refine ⟨⟨fun b' hb => ?_, fun b' hb => ?_⟩, hgs', root_of_true hrc hrd, dirtyInv_present hdy,
      G₀, b, Os, Rs, i, hO, hR, hq, hdf, hcf, hfO, hfR, hdy,
      Or.inr ⟨rfl, rfl, durable_ne hgs logF_mem objF_mem objF_ne_logF.symm hcf hDO, rfl, rfl,
        by rw [setFile_eq]; exact hFc, by rw [setFile_eq]; exact hFd⟩⟩
    · exact hok.1 b' (readable_other hgs hq hdf hcf logF_mem objF_mem objF_ne_logF.symm hb)
    · rcases readable_setFile_single hrd hq logF_mem hdf hcf hb with rfl | hpb
      · rw [hFc, readLog_frames]; exact ⟨rok_snoc0 hR, hfR⟩
      · rcases hpers b' hpb with h | rfl
        · exact hok.2 b' ((readable_single hrd hq logF_mem hdf hcf).2 (Or.inr h))
        · rw [prefix_take hpd, readLog_frames]; exact ⟨rok_snoc0 hR, hfR⟩

theorem good_repairSync {f : Name} {lo ll : Nat} (hg : GoodT G F fs (.repairSync f lo ll))
    (hn : walNext (.repairSync f lo ll) = .call x k) (hs : Step fs x r fs') : GoodT G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, G₀, b, Os, Rs, i, hO, hR, hq, hdf, hcf, hfO, hfR, hdy, hcase⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_fsync hs with ⟨rfl, rfl⟩ | ⟨i', hi, ⟨rfl, rfl⟩ | ⟨rfl, x₀, hx, rfl⟩⟩
  · exact good_stop hok hgs hrt hdi
  · rw [hcf] at hi; cases hi
    have hok' := crashOK_narrow hok fun _ _ _ h => readable_sync (i := i) (persist_full _ _) h
    rcases hcase with ⟨rfl, rfl, hDL, rfl, rfl, hc, hd⟩ | ⟨rfl, rfl, hDO, rfl, rfl, hc, hd⟩
    · refine ⟨hok', gs_setFile hgs, root_of_true hrc hrd, dirtyInv_present hdy, Os, Rs,
        ⟨ook_snoc0 hO, rok_snoc0 hR, hq, ⟨i, hdf, hcf, ?_⟩,
        durable_ne hgs objF_mem logF_mem objF_ne_logF hcf hDL, hfO, hfR⟩, rfl, rfl⟩
      rw [setFile_eq]; show (⟨_, _, []⟩ : File) = _; rw [hd, hc]
    · refine ⟨hok', gs_setFile hgs, root_of_true hrc hrd, dirtyInv_present hdy, Os ++ b.objs, Rs,
        ⟨ook_full hO, rok_snoc0 hR, hq,
        durable_ne hgs logF_mem objF_mem objF_ne_logF.symm hcf hDO, ⟨i, hdf, hcf, ?_⟩,
        hfO.trans (List.prefix_append _ _), hfR⟩, rfl, rfl⟩
      rw [setFile_eq]; show (⟨_, _, []⟩ : File) = _; rw [hd, hc]
  · rw [hcf] at hi; cases hi
    exact good_stop (crashOK_narrow hok fun _ _ _ h => readable_sync hx h) (gs_setFile hgs)
      (root_of_true (c := .stop) hrc hrd) (dirtyInv_present hdy)

/-- Serving's marker steps: create it before a change, remove it after. -/
theorem serving_createDirty {fs : FS} {Os Rs : List Bytes} {G : GB} (hgs : GS fs)
    (h : Serving G F fs Os Rs) : Serving G F (createFS fs dirtyF) Os Rs := by
  obtain ⟨hO, hR, hq, hDO, hDL, hfO, hfR⟩ := h
  exact ⟨hO, hR, quiet_snoc hq (create_dirty_off _), durable_createDirty hgs objF_ne_dirty hDO,
    durable_createDirty hgs logF_ne_dirty hDL, hfO, hfR⟩

theorem serving_unlinkDirty {fs : FS} {Os Rs : List Bytes} {G : GB} (h : Serving G F fs Os Rs) :
    Serving G F (unlinkFS fs dirtyF) Os Rs := by
  obtain ⟨hO, hR, hq, hDO, hDL, hfO, hfR⟩ := h
  exact ⟨hO, hR, quiet_snoc hq unlink_dirty_off, durable_unlink objF_ne_dirty hDO,
    durable_unlink logF_ne_dirty hDL, hfO, hfR⟩

theorem good_markB {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.markB lo ll b))
    (hn : walNext (.markB lo ll b) = .call x k) (hs : Step fs x r fs') : GoodT G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, G₀, Os, Rs, rfl, hsv, rfl, rfl⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_create hs with ⟨rfl, rfl | ⟨hex, rfl⟩⟩ | ⟨-, rfl, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · exact ⟨hok, hgs, root_of_true hrc hrd, dirtyInv_present hex, G₀, Os, Rs, rfl, hsv, rfl, rfl, hex⟩
  · have hdy : (createFS fs dirtyF).dcache dirtyF ≠ none := by
      show (DOp.create dirtyF fs.next).apply fs.dcache dirtyF ≠ none
      rw [create_apply, if_pos rfl]; simp
    refine ⟨crashOK_narrow hok fun n b hn' hr => ?_, gs_create hgs, root_of_true hrc hrd,
      dirtyInv_present hdy, G₀, Os, Rs, rfl, serving_createDirty hgs hsv, rfl, rfl, hdy⟩
    rcases readable_create hgs hr with h | ⟨rfl, -⟩
    · exact h
    · exfalso; rcases hn' with h | h <;> revert h <;> decide

theorem good_unmarkB {lo ll : Nat} (hg : GoodT G F fs (.unmarkB lo ll))
    (hn : walNext (.unmarkB lo ll) = .call x k) (hs : Step fs x r fs') : GoodT G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, Os, Rs, hsv, rfl, rfl⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  cases hn
  rcases step_unlink hs with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩
  · exact ⟨hok, hgs, root_of_true hrc hrd, hdi, Os, Rs, hsv, rfl, rfl⟩
  · have hsv' := serving_unlinkDirty hsv
    refine ⟨crashOK_narrow hok fun n b hn' hr => readable_unlink ?_ hr, gs_unlink dirtyF_not_mem hgs,
      root_of_true hrc hrd, dirtyInv_of hrd hsv'.2.2.1 hsv'.2.2.2.1 hsv'.2.2.2.2.1, Os, Rs, hsv', rfl, rfl⟩
    rcases hn' with rfl | rfl
    · exact objF_ne_dirty
    · exact logF_ne_dirty

/-! ## Emissions, input, crashes -/

/-- After recovery reports, the floor rises to what it reported. -/
theorem good_recovered {co cl : Bytes} (hg : GoodT G F fs (.recovered co cl)) :
    GoodT G (readLog co, readLog cl) fs (.serve (valid co).length (valid cl).length) := by
  obtain ⟨hok, hgs, hrt, hdi, ⟨ho, hr⟩, hq, hDO, hDL⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, hgs, root_of_true hrc hrd, hdi, readLog co, readLog cl,
    ⟨ho.1, hr.1, hq, hDO, hDL, List.prefix_refl _, List.prefix_refl _⟩, rfl, rfl⟩
  · rw [readable_durable hrd hq objF_mem hDO hb, readLog_valid]; exact ⟨ho.1, List.prefix_refl _⟩
  · rw [readable_durable hrd hq logF_mem hDL hb, readLog_valid]; exact ⟨hr.1, List.prefix_refl _⟩

/-- The fast path reports a clean store; the floor rises to it. -/
theorem good_fastRec {co cl : Bytes} (hg : GoodT G F fs (.fastRec co cl)) :
    GoodT G (readLog co, readLog cl) fs (.serve co.length cl.length) := by
  obtain ⟨hok, hgs, hrt, hdi, ⟨ho, hr⟩, hq, hDO, hDL, hvo, hvl⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  have hfo : frames (readLog co) = co := hvo
  have hfl : frames (readLog cl) = cl := hvl
  refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, hgs, root_of_true hrc hrd, hdi, readLog co, readLog cl,
    ⟨ho.1, hr.1, hq, by rw [hfo]; exact hDO, by rw [hfl]; exact hDL, List.prefix_refl _, List.prefix_refl _⟩,
    by rw [hfo], by rw [hfl]⟩
  · rw [readable_durable hrd hq objF_mem hDO hb]; exact ⟨ho.1, List.prefix_refl _⟩
  · rw [readable_durable hrd hq logF_mem hDL hb]; exact ⟨hr.1, List.prefix_refl _⟩

theorem good_begin {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.begin lo ll b)) :
    GoodT (G ++ [(b, false, false)]) F fs (.markB lo ll b) := by
  obtain ⟨hok, hgs, hrt, hdi, Os, Rs, hsv, rfl, rfl⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  exact ⟨⟨fun b' hb => po_snoc0 (hok.1 b' hb), fun b' hb => pr_snoc0 (hok.2 b' hb)⟩, hgs,
    root_of_true hrc hrd, hdi, G, Os, Rs, rfl, hsv, rfl, rfl⟩

theorem good_ack {lo ll : Nat} {b : Batch} (hg : GoodT G F fs (.ack lo ll b)) :
    ∃ G₀, G = G₀ ++ [(b, false, true)] ∧
      GoodT (ackLast G) F fs (.unmarkB lo (ll + (frames b.recs).length)) := by
  obtain ⟨hok, hgs, hrt, hdi, G₀, Os, Rs, rfl, hO, hR, hq, hDO, hDL, rfl, rfl, hfO, hfR, -⟩ := hg
  obtain ⟨hrc, hrd⟩ := root_true hrt (by simp [Early])
  refine ⟨G₀, rfl, ?_⟩
  rw [ackLast_snoc]
  refine ⟨⟨fun b' hb => ?_, fun b' hb => ?_⟩, hgs, root_of_true hrc hrd, hdi, Os ++ b.objs, Rs ++ b.recs,
    ⟨ook_full hO, rok_full hR, hq, hDO, hDL, hfO.trans (List.prefix_append _ _),
      hfR.trans (List.prefix_append _ _)⟩, rfl, by simp [frames_append]⟩
  · rw [readable_durable hrd hq objF_mem hDO hb, readLog_frames]; exact po_full hO hfO
  · rw [readable_durable hrd hq logF_mem hDL hb, readLog_frames]; exact pr_full hR hfR

theorem root_crash {fs fs' : FS} {c : Ctl} (hc : Crash fs fs') (h : Root fs c) : Root fs' .bootO := by
  rcases hc with rfl | hp
  · exact root_pre h trivial
  obtain ⟨-, hrc, -, hcd, hpend, -, hoff, -⟩ := hp
  refine ⟨fun h0 => ?_, fun h1 => Or.inl (by rw [← hrc]; exact h1), Or.inr trivial, Or.inr trivial⟩
  have h0' : fs'.rdur = false := by rw [← hrc]; exact h0
  intro d hd n
  rw [world_powerLoss hcd hpend hd, hoff h0']

theorem dirtyInv_crash {fs fs' : FS} (hc : Crash fs fs') (h : DirtyInv fs) : DirtyInv fs' := by
  rcases hc with rfl | hp
  · exact h
  obtain ⟨-, hrc, -, hcd, hpend, -, hoff, hon⟩ := hp
  intro _ io il hio hil _ _
  cases hr : fs'.rdur with
  | false => rw [hcd, hoff hr] at hio; cases hio
  | true =>
    obtain ⟨-, hf⟩ := hon hr
    have hq : Quiet fs' := quiet_nil hpend
    refine ⟨rfl, hq, ⟨io, by rw [← hcd]; exact hio, hio, ?_⟩, ⟨il, by rw [← hcd]; exact hil, hil, ?_⟩⟩
    · obtain ⟨-, h1, h2⟩ := hf io; rw [show fs'.files io = ⟨_, _, _⟩ from rfl, h2]; simp [h1]
    · obtain ⟨-, h1, h2⟩ := hf il; rw [show fs'.files il = ⟨_, _, _⟩ from rfl, h2]; simp [h1]

theorem good_crash {P Q : List Bytes → Prop} {c : Ctl} (hg : Good P Q G F fs c) (hc : Crash fs fs') :
    Good P Q G F fs' .bootO :=
  ⟨crashOK_narrow hg.1 fun _ _ _ h => readable_crash hc h, gs_crash hc hg.2.1, root_crash hc hg.2.2.1,
    dirtyInv_crash hc hg.2.2.2.1, trivial⟩

theorem good_init : GoodT [] ([], []) FS.empty .bootO := by
  refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, gs_empty, ⟨fun _ d hd n => ?_, (fun h => by cases h),
    Or.inr trivial, Or.inr trivial⟩, (fun _ io _ hio => by cases hio), trivial⟩
  · rw [readable_empty hb, readLog_nil]; exact ⟨.nil, List.nil_prefix⟩
  · rw [readable_empty hb, readLog_nil]; exact ⟨.nil, List.nil_prefix⟩
  · rcases hd with rfl | ⟨k, rfl⟩
    · rfl
    · simp [dirAt, FS.empty, applyDOps]

end Mochi.Crash.Proof
