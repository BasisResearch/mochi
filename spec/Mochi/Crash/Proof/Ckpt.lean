import Mochi.Crash.Ckpt
import Mochi.Crash.Proof.Inv

/-!
# The head checkpoint: proofs

* `ckpt_atomic_false`: `ckpt_atomic` as stated is false. `Clean` allows a
  state whose `next` is already `head`'s inode: the first `create head.tmp`
  then reuses it and empties `head`. (`head.tmp` hard-linked to `head` breaks
  it the same way, through the truncate.)
* `ckpt_atomic_wf`: the statement holds from a clean state that is also
  `CkWF`: every cached name's inode is below `next`, and `head.tmp` is not
  linked to `head`. `ckpt_atomic` cannot import this file (it imports
  `Ckpt.lean`), so moving the statement next to its proof, with the extra
  hypothesis, is left to the lead (as `t10` moved to `Main.lean`).

`ckpt_live` is proved in place in `Ckpt.lean`.

Invariant (`CkInv`), over the worlds of `World.lean`:

* `CkGS`: in every world, every inode is below `next` and `head.tmp`, `head`
  name different inodes; the cached `head.tmp` inode is under `head` in no
  world, and is what `head.tmp` names after a successful `fsyncdir`;
* `HeadOK`: a read of `head` now, and in every world every content it could
  have after a crash, is the initial one or a begun string;
* `CtlOK`: the bytes of the cached `head.tmp` through truncate, write and
  `fsync`; at the rename the inode is durable and holds the bytes; at the
  `fsyncdir`, no `head.tmp` in the cache.
-/

namespace Mochi.Crash.Proof

open Mochi.Crash

/-! ## The statement is false as written -/

/-- `head` is inode 0 and `next` is 0: clean, but `create` will reuse the inode. -/
def badFS : FS :=
  { ddur := fun n => if n = headF then some 0 else none,
    dcache := fun n => if n = headF then some 0 else none,
    dpend := [], files := fun _ => ⟨[1], [1], []⟩, next := 0,
    rdur := true, rcache := true, rpend := false }

theorem badFS_clean : Clean badFS := ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem tmp_ne_head : tmp headF ≠ headF := by decide

theorem ckpt_atomic_false : ¬ ∀ (fs₀ : FS), Clean fs₀ → ∀ (os : List CkObs) (cfg : CkCtl × FS),
    Exec ckNode (ckNode.boot, fs₀) os cfg →
    (readName cfg.2 headF = readName fs₀ headF ∨ ∃ b ∈ begun os, readName cfg.2 headF = some b) ∧
    ∀ fs', Crash cfg.2 fs' →
      readName fs' headF = readName fs₀ headF ∨ ∃ b ∈ begun os, readName fs' headF = some b := by
  intro H
  have hn : badFS.dcache (tmp headF) = none := by simp [badFS, tmp_ne_head]
  have he : Exec ckNode (ckNode.boot, badFS) [.begin [2]] (.step [2] .write, createFS badFS (tmp headF)) :=
    .recv (v := [2]) rfl (.emit rfl (.call rfl (Step.create hn) .refl))
  have := (H badFS badFS_clean _ _ he).1
  simp [readName, createFS, badFS, begun, create_apply, File.empty, headF, tmp] at this

/-! ## Good contents -/

def CkGood (fs₀ : FS) (B : List Bytes) (v : Option Bytes) : Prop :=
  v = readName fs₀ headF ∨ ∃ b ∈ B, v = some b

theorem good_mono {fs₀ : FS} {B C : List Bytes} {v : Option Bytes} (h : CkGood fs₀ B v) :
    CkGood fs₀ (B ++ C) v := by
  rcases h with h | ⟨b, hb, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, List.mem_append_left _ hb, h⟩

theorem begun_append (h : List CkObs) (o : CkObs) : begun (h ++ [o]) = begun h ++ begun [o] := by
  simp [begun, List.filterMap_append]

/-! ## The invariant -/

/-- What `ckpt_atomic` needs of the initial state beyond `Clean`. -/

structure CkGS (fs : FS) : Prop where
  bnd : ∀ d, World fs d → ∀ n i, d n = some i → i < fs.next
  inj : ∀ d, World fs d → ∀ i, d (tmp headF) = some i → d headF ≠ some i
  tmpOnly : ∀ j, fs.dcache (tmp headF) = some j → ∀ d, World fs d → d headF ≠ some j
  tmpAll : ∀ j, fs.dcache (tmp headF) = some j → dirAll fs (tmp headF) = some j
  /-- The store directory is durable (a power loss keeps it). -/
  dir : fs.rdur = true

def HeadOK (G : Option Bytes → Prop) (fs : FS) : Prop :=
  G (readName fs headF) ∧ ∀ k, (dirAt fs k headF = none → G none) ∧
    ∀ i, dirAt fs k headF = some i → ∀ x, Persist (fs.files i).dur (fs.files i).pend x → G (some x)

def CtlOK (B : List Bytes) : CkCtl → FS → Prop
  | .step b .mk, _ => b ∈ B
  | .step b .clear, _ => b ∈ B
  | .step b .write, fs => b ∈ B ∧ ∃ j, fs.dcache (tmp headF) = some j ∧
      applyOps (fs.files j).pend (fs.files j).dur = [] ∧ (fs.files j).cache = []
  | .step b .sync, fs => b ∈ B ∧ ∃ j, fs.dcache (tmp headF) = some j ∧
      applyOps (fs.files j).pend (fs.files j).dur = b ∧ (fs.files j).cache = b
  | .step b .rename, fs => b ∈ B ∧ ∃ j, fs.dcache (tmp headF) = some j ∧
      (fs.files j).dur = b ∧ (fs.files j).pend = [] ∧ (fs.files j).cache = b
  | .step _ .syncDir, fs => fs.dcache (tmp headF) = none
  | _, _ => True

def CkInv (fs₀ : FS) (c : CkCtl) (fs : FS) (h : List CkObs) : Prop :=
  CkGS fs ∧ HeadOK (CkGood fs₀ (begun h)) fs ∧ CtlOK (begun h) c fs

theorem headOK_mono {G G' : Option Bytes → Prop} (hg : ∀ v, G v → G' v) {fs : FS} (h : HeadOK G fs) :
    HeadOK G' fs :=
  ⟨hg _ h.1, fun k => ⟨fun hn => hg _ ((h.2 k).1 hn), fun i hi x hx => hg _ ((h.2 k).2 i hi x hx)⟩⟩

theorem ctlOK_mono {B C : List Bytes} {c : CkCtl} {fs : FS} (h : CtlOK B c fs) : CtlOK (B ++ C) c fs := by
  match c, h with
  | .idle, _ | .begin _, _ | .report _, _ | .stop, _ => trivial
  | .step b .mk, h => exact List.mem_append_left _ h
  | .step b .clear, h => exact List.mem_append_left _ h
  | .step b .write, ⟨h1, h2⟩ => exact ⟨List.mem_append_left _ h1, h2⟩
  | .step b .sync, ⟨h1, h2⟩ => exact ⟨List.mem_append_left _ h1, h2⟩
  | .step b .rename, ⟨h1, h2⟩ => exact ⟨List.mem_append_left _ h1, h2⟩
  | .step b .syncDir, h => exact h

/-! ## Changing the cached `head.tmp` inode -/

theorem ckgs_setFile {fs : FS} {i : Ino} {f : File} (h : CkGS fs) : CkGS (fs.setFile i f) :=
  ⟨h.bnd, h.inj, h.tmpOnly, h.tmpAll, h.dir⟩

theorem headOK_setFile {G : Option Bytes → Prop} {fs : FS} {j : Ino} {f : File}
    (hj : ∀ d, World fs d → d headF ≠ some j) (h : HeadOK G fs) : HeadOK G (fs.setFile j f) := by
  refine ⟨?_, fun k => ⟨(h.2 k).1, fun i hi x hx => ?_⟩⟩
  · have := h.1
    unfold readName at this ⊢
    change G ((fs.dcache headF).map fun i => ((fs.setFile j f).files i).cache)
    cases hc : fs.dcache headF with
    | none => rw [hc] at this; exact this
    | some i =>
      rw [hc] at this
      have hij : i ≠ j := by rintro rfl; exact hj _ (world_cache fs) hc
      simpa [setFile_ne hij] using this
  · have hij : i ≠ j := by rintro rfl; exact hj _ (world_at fs k) hi
    rw [setFile_ne hij] at hx
    exact (h.2 k).2 i hi x hx

/-! ## Creating `head.tmp` -/

theorem ckgs_create {fs : FS} (h : CkGS fs) : CkGS (createFS fs (tmp headF)) := by
  have hlt : ∀ d₀, World fs d₀ → ∀ n i, d₀ n = some i → i ≠ fs.next :=
    fun d₀ hd n i hi => Nat.ne_of_lt (h.bnd d₀ hd n i hi)
  have hH : ∀ d₀ : Dir, (DOp.create (tmp headF) fs.next).apply d₀ headF = d₀ headF := by
    intro d₀; rw [create_apply, if_neg (Ne.symm tmp_ne_head)]
  have hT : ∀ d₀ : Dir, (DOp.create (tmp headF) fs.next).apply d₀ (tmp headF) = some fs.next := by
    intro d₀; rw [create_apply, if_pos rfl]
  refine ⟨?_, ?_, ?_, ?_, h.dir⟩
  · intro d hd n i hi
    show i < fs.next + 1
    obtain ⟨d₀, hd₀, he | he⟩ := world_create hd <;> subst d
    · exact Nat.lt_succ_of_lt (h.bnd d₀ hd₀ n i hi)
    · rw [create_apply] at hi
      split at hi
      · cases hi; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.bnd d₀ hd₀ n i hi)
  · intro d hd i hi hh
    obtain ⟨d₀, hd₀, he | he⟩ := world_create hd <;> subst d
    · exact h.inj d₀ hd₀ i hi hh
    · rw [hT] at hi; cases hi; rw [hH] at hh; exact hlt d₀ hd₀ _ _ hh rfl
  · intro j hj d hd hh
    change (DOp.create (tmp headF) fs.next).apply fs.dcache (tmp headF) = some j at hj
    rw [hT] at hj; cases hj
    obtain ⟨d₀, hd₀, he | he⟩ := world_create hd <;> subst d
    · exact hlt d₀ hd₀ _ _ hh rfl
    · rw [hH] at hh; exact hlt d₀ hd₀ _ _ hh rfl
  · intro j hj
    change (DOp.create (tmp headF) fs.next).apply fs.dcache (tmp headF) = some j at hj
    rw [hT] at hj
    rw [dirAll_dop (fs := fs) (fs' := createFS fs (tmp headF)) rfl rfl, hT]; exact hj

/-- `HeadOK` carries over when `head` names the same inodes, which keep their files. -/
theorem headOK_of {G : Option Bytes → Prop} {fs fs' : FS} (h : HeadOK G fs)
    (hc : fs'.dcache headF = fs.dcache headF)
    (hw : ∀ k, ∃ k', dirAt fs' k headF = dirAt fs k' headF)
    (hf : ∀ d, World fs d → ∀ i, d headF = some i → fs'.files i = fs.files i) : HeadOK G fs' := by
  refine ⟨?_, fun k => ?_⟩
  · have := h.1
    unfold readName at this ⊢
    rw [hc]
    cases he : fs.dcache headF with
    | none => rw [he] at this; exact this
    | some i => rw [he] at this; simpa [hf _ (world_cache fs) i he] using this
  · obtain ⟨k', hk⟩ := hw k
    rw [hk]
    refine ⟨(h.2 k').1, fun i hi x hx => ?_⟩
    rw [hf _ (world_at fs k') i hi] at hx
    exact (h.2 k').2 i hi x hx

theorem headOK_create {G : Option Bytes → Prop} {fs : FS} (hg : CkGS fs) (h : HeadOK G fs) :
    HeadOK G (createFS fs (tmp headF)) := by
  have hH : ∀ d₀ : Dir, (DOp.create (tmp headF) fs.next).apply d₀ headF = d₀ headF := by
    intro d₀; rw [create_apply, if_neg (Ne.symm tmp_ne_head)]
  refine headOK_of h (hH _) (fun k => ?_) (fun d hd i hi => ?_)
  · rcases dirAt_snoc fs (DOp.create (tmp headF) fs.next) k with ⟨-, he⟩ | he
    · exact ⟨k, by
        change applyDOps ((fs.dpend ++ [DOp.create (tmp headF) fs.next]).take k) fs.ddur headF = _
        rw [he]⟩
    · refine ⟨fs.dpend.length, ?_⟩
      change applyDOps ((fs.dpend ++ [DOp.create (tmp headF) fs.next]).take k) fs.ddur headF = _
      rw [he, hH]; simp [dirAll, dirAt, List.take_length]
  · show (if i = fs.next then File.empty else fs.files i) = _
    rw [if_neg (Nat.ne_of_lt (hg.bnd d hd _ _ hi))]

/-! ## Renaming `head.tmp` over `head` -/

theorem ckgs_rename {fs : FS} (h : CkGS fs) :
    CkGS (renameFS fs (tmp headF) headF) := by
  have hT : ∀ d₀ : Dir, (DOp.rename (tmp headF) headF).apply d₀ (tmp headF) = none := by
    intro d₀
    cases ha : d₀ (tmp headF) with
    | none => rw [rename_apply_none ha, ha]
    | some j => rw [rename_apply_some ha, if_neg tmp_ne_head, if_pos rfl]
  have hcT : (renameFS fs (tmp headF) headF).dcache (tmp headF) = none := hT _
  refine ⟨?_, ?_, ?_, ?_, h.dir⟩
  · intro d hd n i hi
    show i < fs.next
    obtain ⟨d₀, hd₀, he | he⟩ := world_rename hd <;> subst d
    · exact h.bnd d₀ hd₀ n i hi
    · cases ha : d₀ (tmp headF) with
      | none => rw [rename_apply_none ha] at hi; exact h.bnd d₀ hd₀ n i hi
      | some j' =>
        rw [rename_apply_some ha] at hi
        split at hi
        · cases hi; exact h.bnd d₀ hd₀ _ _ ha
        · split at hi
          · cases hi
          · exact h.bnd d₀ hd₀ n i hi
  · intro d hd i hi hh
    obtain ⟨d₀, hd₀, he | he⟩ := world_rename hd <;> subst d
    · exact h.inj d₀ hd₀ i hi hh
    · rw [hT] at hi; cases hi
  · intro j' hj'; rw [hcT] at hj'; cases hj'
  · intro j' hj'; rw [hcT] at hj'; cases hj'

theorem headOK_rename {G : Option Bytes → Prop} {fs : FS} {j : Ino} {b : Bytes} (hg : CkGS fs)
    (hj : fs.dcache (tmp headF) = some j) (hd : (fs.files j).dur = b) (hp : (fs.files j).pend = [])
    (hc : (fs.files j).cache = b) (hb : G (some b)) (h : HeadOK G fs) :
    HeadOK G (renameFS fs (tmp headF) headF) := by
  refine ⟨?_, fun k => ?_⟩
  · show G (((DOp.rename (tmp headF) headF).apply fs.dcache headF).map fun i => (fs.files i).cache)
    rw [rename_apply_some hj, if_pos rfl]; simpa [hc] using hb
  · have hk : dirAt (renameFS fs (tmp headF) headF) k =
        applyDOps ((fs.dpend ++ [DOp.rename (tmp headF) headF]).take k) fs.ddur := rfl
    rcases dirAt_snoc fs (DOp.rename (tmp headF) headF) k with ⟨-, he⟩ | he
    · rw [hk, he]
      exact ⟨(h.2 k).1, fun i hi x hx => (h.2 k).2 i hi x hx⟩
    · rw [hk, he]
      have hH : (DOp.rename (tmp headF) headF).apply (dirAll fs) headF = some j := by
        rw [rename_apply_some (hg.tmpAll j hj), if_pos rfl]
      rw [hH]
      refine ⟨fun hn => absurd hn (by simp), fun i hi x hx => ?_⟩
      cases hi
      change Persist (fs.files j).dur (fs.files j).pend x at hx
      rw [hp, persist_nil] at hx
      rw [hx, hd]; exact hb

/-! ## `fsyncdir`, with no cached `head.tmp` -/

theorem ckgs_syncdir {fs : FS} {k₀ : Nat} (hT : fs.dcache (tmp headF) = none) (h : CkGS fs) :
    CkGS { fs with ddur := dirAt fs k₀, dpend := [] } := by
  have hw : ∀ d, World { fs with ddur := dirAt fs k₀, dpend := [] } d → World fs d :=
    fun d => world_narrow (fs := fs) (fs' := { fs with ddur := dirAt fs k₀, dpend := [] }) (Or.inl rfl)
      (fun k => ⟨k₀, by simp [dirAt, applyDOps]⟩)
  refine ⟨fun d hd => h.bnd d (hw d hd), fun d hd => h.inj d (hw d hd), ?_, ?_, h.dir⟩
  · intro j hj; change fs.dcache _ = _ at hj; rw [hT] at hj; cases hj
  · intro j hj; change fs.dcache _ = _ at hj; rw [hT] at hj; cases hj

theorem headOK_syncdir {G : Option Bytes → Prop} {fs : FS} {k₀ : Nat} (h : HeadOK G fs) :
    HeadOK G { fs with ddur := dirAt fs k₀, dpend := [] } := by
  have he : ∀ k, dirAt { fs with ddur := dirAt fs k₀, dpend := [] } k = dirAt fs k₀ := by
    intro k; simp [dirAt, applyDOps]
  refine ⟨h.1, fun k => ?_⟩
  rw [he]; exact h.2 k₀

/-! ## Crashes -/

theorem ckinv_powerLoss {G : Option Bytes → Prop} {fs fs' : FS} (hp : PowerLoss fs fs') (hg : CkGS fs)
    (h : HeadOK G fs) : CkGS fs' ∧ HeadOK G fs' := by
  obtain ⟨hr, -, -, hc, hpend, hnext, -, hsome⟩ := hp
  have hr' : fs'.rdur = true := by rcases hr with hr | hr <;> simp [hr, hg.dir]
  obtain ⟨⟨k₀, -, hd⟩, hf⟩ := hsome hr'
  have hdur : fs'.ddur = dirAt fs k₀ := hd
  have hw : ∀ d, World fs' d → d = dirAt fs k₀ := fun d hd' => by
    rw [world_powerLoss hc hpend hd', hdur]
  have hat : ∀ k, dirAt fs' k = dirAt fs k₀ := fun k => hw _ (world_at fs' k)
  refine ⟨⟨fun d hd' n i hi => ?_, fun d hd' => ?_, ?_, ?_, hr'⟩, ?_, fun k => ?_⟩
  · rw [hnext]; rw [hw d hd'] at hi; exact hg.bnd _ (world_at fs k₀) n i hi
  · rw [hw d hd']; exact hg.inj _ (world_at fs k₀)
  · intro j hj d hd' hh
    rw [hc, hdur] at hj; rw [hw d hd'] at hh
    exact hg.inj _ (world_at fs k₀) j hj hh
  · intro j hj
    have : dirAll fs' = fs'.ddur := by simp [dirAll, hpend, applyDOps]
    rw [this, ← hc]; exact hj
  · show G ((fs'.dcache headF).map fun i => (fs'.files i).cache)
    rw [hc, hdur]
    cases he : dirAt fs k₀ headF with
    | none => exact (h.2 k₀).1 he
    | some i =>
      show G (some (fs'.files i).cache)
      rw [(hf i).2.1]; exact (h.2 k₀).2 i he _ (hf i).1
  · rw [hat]
    refine ⟨(h.2 k₀).1, fun i hi x hx => ?_⟩
    rw [(hf i).2.2, persist_nil] at hx
    rw [hx]; exact (h.2 k₀).2 i hi _ (hf i).1

/-! ## Each call -/

theorem ckinv_call {fs₀ : FS} (c : CkCtl) (fs : FS) (h : List CkObs) (x : Call) (k : Ret → CkCtl)
    (r : Ret) (fs' : FS) (hi : CkInv fs₀ c fs h) (hn : ckNext c = .call x k) (hs : Step fs x r fs') :
    CkInv fs₀ (k r) fs' h := by
  obtain ⟨hg, hh, hc⟩ := hi
  -- a step that only changes the cached `head.tmp` inode keeps the global parts
  have hfile : ∀ j f, fs.dcache (tmp headF) = some j →
      CkGS (fs.setFile j f) ∧ HeadOK (CkGood fs₀ (begun h)) (fs.setFile j f) :=
    fun j f hj => ⟨ckgs_setFile hg, headOK_setFile (hg.tmpOnly j hj) hh⟩
  match c, hn, hc with
  | .idle, hn, _ => simp [ckNext] at hn
  | .begin _, hn, _ => simp [ckNext] at hn
  | .report _, hn, _ => simp [ckNext] at hn
  | .stop, hn, _ => simp [ckNext] at hn
  | .step b .mk, hn, hc =>
    simp only [ckNext, Act.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
    rcases step_create hs with ⟨rfl, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨hg, hh, trivial⟩
    · exact ⟨hg, hh, hc⟩
    · refine ⟨ckgs_create hg, headOK_create hg hh, hc, fs.next, ?_, ?_, ?_⟩
      · show (DOp.create (tmp headF) fs.next).apply fs.dcache (tmp headF) = _
        rw [create_apply, if_pos rfl]
      · simp [File.empty, applyOps]
      · simp [File.empty]
  | .step b .clear, hn, hc =>
    simp only [ckNext, Act.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
    rcases step_trunc hs with ⟨rfl, hr⟩ | ⟨j, hj, rfl, rfl⟩
    · refine ⟨hg, hh, ?_⟩; cases r <;> first | exact absurd rfl hr | trivial
    · obtain ⟨h1, h2⟩ := hfile j _ hj
      refine ⟨h1, h2, hc, j, hj, ?_, ?_⟩
      · rw [setFile_eq, applyOps_snoc]; simp [FOp.apply]
      · rw [setFile_eq]; simp [FOp.apply]
  | .step b .write, hn, ⟨hb, j₀, hj₀, hp₀, hc₀⟩ =>
    simp only [ckNext, Act.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
    rcases step_write hs with ⟨rfl, rfl | rfl⟩ | ⟨j, n, hj, hn, rfl, rfl⟩
    · exact ⟨hg, hh, trivial⟩
    · exact ⟨hg, hh, trivial⟩
    · rw [hj₀] at hj; cases hj
      obtain ⟨h1, h2⟩ := hfile j₀ { fs.files j₀ with
          cache := (FOp.write 0 (b.take n)).apply (fs.files j₀).cache,
          pend := (fs.files j₀).pend ++ [.write 0 (b.take n)] } hj₀
      unfold writeRet
      by_cases hl : n = b.length
      · subst hl; rw [if_pos rfl]
        refine ⟨h1, h2, hb, j₀, hj₀, ?_, ?_⟩
        · rw [setFile_eq]; simp only; rw [applyOps_snoc, hp₀, List.take_length, write_zero_nil]
        · rw [setFile_eq]; simp only; rw [hc₀, List.take_length, write_zero_nil]
      · rw [if_neg hl]; exact ⟨h1, h2, trivial⟩
  | .step b .sync, hn, ⟨hb, j₀, hj₀, hp₀, hc₀⟩ =>
    simp only [ckNext, Act.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
    rcases step_fsync hs with ⟨rfl, rfl⟩ | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, x, -, rfl⟩⟩
    · exact ⟨hg, hh, trivial⟩
    · obtain ⟨h1, h2⟩ := hfile j _ hj
      rw [hj₀] at hj; cases hj
      refine ⟨h1, h2, hb, j₀, hj₀, ?_, ?_, ?_⟩ <;> rw [setFile_eq]
      · exact hp₀
      · exact hc₀
    · obtain ⟨h1, h2⟩ := hfile j _ hj
      exact ⟨h1, h2, trivial⟩
  | .step b .rename, hn, ⟨hb, j₀, hj₀, hd₀, hp₀, hc₀⟩ =>
    simp only [ckNext, Act.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
    rcases step_rename hs with ⟨rfl, hr⟩ | ⟨-, rfl, rfl⟩
    · refine ⟨hg, hh, ?_⟩; cases r <;> first | exact absurd rfl hr | trivial
    · refine ⟨ckgs_rename hg, headOK_rename hg hj₀ hd₀ hp₀ hc₀ (Or.inr ⟨b, hb, rfl⟩) hh, ?_⟩
      show (DOp.rename (tmp headF) headF).apply fs.dcache (tmp headF) = none
      rw [rename_apply_some hj₀, if_neg tmp_ne_head, if_pos rfl]
  | .step b .syncDir, hn, hT =>
    simp only [ckNext, Act.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
    rcases step_fsyncdir hs with ⟨rfl, rfl⟩ | ⟨rfl, k₀, -, rfl⟩
    · have e : applyDOps fs.dpend fs.ddur = dirAt fs fs.dpend.length := by
        simp [dirAt, List.take_length]
      rw [e]; exact ⟨ckgs_syncdir hT hg, headOK_syncdir hh, trivial⟩
    · exact ⟨ckgs_syncdir hT hg, headOK_syncdir hh, trivial⟩

/-! ## The theorem, from a well-formed clean state -/

theorem ckinv_init {fs₀ : FS} (h₀ : Clean fs₀) (hw : CkWF fs₀) : CkInv fs₀ ckNode.boot fs₀ [] := by
  obtain ⟨hp, hcd, hf⟩ := h₀
  have hat : ∀ k, dirAt fs₀ k = fs₀.dcache := by intro k; simp [dirAt, hp, applyDOps, hcd]
  have hW : ∀ d, World fs₀ d → d = fs₀.dcache := by
    rintro d (rfl | ⟨k, rfl⟩)
    · rfl
    · exact hat k
  refine ⟨⟨fun d hd => by rw [hW d hd]; exact hw.bnd, fun d hd => by rw [hW d hd]; exact hw.sep,
    fun j hj d hd => by rw [hW d hd]; exact hw.sep j hj, fun j hj => ?_, hw.dir⟩, ⟨Or.inl rfl, fun k => ?_⟩, trivial⟩
  · have : dirAll fs₀ = fs₀.dcache := by simp [dirAll, hp, applyDOps, hcd]
    rw [this]; exact hj
  · rw [hat]
    refine ⟨fun hn => Or.inl (by simp [readName, hn]), fun i hi x hx => Or.inl ?_⟩
    rw [(hf i).1, persist_nil] at hx
    simp [readName, hi, hx, (hf i).2]

theorem ckinv_recv {fs₀ : FS} (c : CkCtl) (fs : FS) (h : List CkObs) (k : Bytes → CkCtl) (v : Bytes)
    (hi : CkInv fs₀ c fs h) (hn : ckNext c = .recv k) : CkInv fs₀ (k v) fs h := by
  obtain ⟨hg, hh, -⟩ := hi
  match c, hn with
  | .idle, hn => simp only [ckNext, Act.recv.injEq] at hn; subst hn; exact ⟨hg, hh, trivial⟩
  | .begin _, hn => simp [ckNext] at hn
  | .step _ s, hn => cases s <;> simp [ckNext] at hn
  | .report _, hn => simp [ckNext] at hn
  | .stop, hn => simp [ckNext] at hn

theorem ckinv_emit {fs₀ : FS} (c : CkCtl) (fs : FS) (h : List CkObs) (o : CkObs) (k : CkCtl)
    (hi : CkInv fs₀ c fs h) (hn : ckNext c = .emit o k) : CkInv fs₀ k fs (h ++ [o]) := by
  obtain ⟨hg, hh, -⟩ := hi
  unfold CkInv; rw [begun_append]
  refine ⟨hg, headOK_mono (fun v hv => good_mono hv) hh, ?_⟩
  match c, hn with
  | .idle, hn => simp [ckNext] at hn
  | .begin b, hn =>
    simp only [ckNext, Act.emit.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
    exact List.mem_append_right _ (by simp [begun])
  | .step _ s, hn => cases s <;> simp [ckNext] at hn
  | .report _, hn =>
    simp only [ckNext, Act.emit.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; trivial
  | .stop, hn => simp [ckNext] at hn

theorem ckinv_crash {fs₀ : FS} (c : CkCtl) (fs : FS) (h : List CkObs) (fs' : FS)
    (hi : CkInv fs₀ c fs h) (hcr : Crash fs fs') : CkInv fs₀ CkCtl.idle fs' h := by
  obtain ⟨hg, hh, -⟩ := hi
  rcases hcr with rfl | hp
  · exact ⟨hg, hh, trivial⟩
  · obtain ⟨h1, h2⟩ := ckinv_powerLoss hp hg hh
    exact ⟨h1, h2, trivial⟩

theorem ckpt_atomic_wf {fs₀ : FS} (h₀ : Clean fs₀) (hw : CkWF fs₀) {os : List CkObs} {cfg : CkCtl × FS}
    (he : Exec ckNode (ckNode.boot, fs₀) os cfg) :
    (readName cfg.2 headF = readName fs₀ headF ∨ ∃ b ∈ begun os, readName cfg.2 headF = some b) ∧
    ∀ fs', Crash cfg.2 fs' →
      readName fs' headF = readName fs₀ headF ∨ ∃ b ∈ begun os, readName fs' headF = some b := by
  have hI := crash_adequacy ckNode (CkInv fs₀) ckinv_call ckinv_recv ckinv_emit ckinv_crash
    he [] (ckinv_init h₀ hw)
  simp only [List.nil_append] at hI
  obtain ⟨hg, hh, -⟩ := hI
  refine ⟨hh.1, fun fs' hcr => ?_⟩
  rcases hcr with rfl | hp
  · exact hh.1
  · exact (ckinv_powerLoss hp hg hh).2.1

end Mochi.Crash.Proof
