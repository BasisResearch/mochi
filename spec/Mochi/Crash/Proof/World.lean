import Mochi.Crash.Proof.Frames
import Mochi.Crash.Proof.Basic

/-!
# Crash worlds and what recovery can read

A *world* is a directory a crash can leave: the cached one (a kill), or the
durable one with a prefix of the pending directory operations applied (a power
loss). `Readable fs n b`: after some crash from `fs`, the file named `n` holds
`b` (`[]` if there is none). Every crash only narrows what is readable
(`readable_crash`), and so do `fsync` and `fsyncdir`, whether they succeed or
fail.

`GS` is the protocol's invariant about the directory, true in every state:

* in every world, the four names map to distinct inodes, all below `next`;
* the inode a cached `f.tmp` names is under no other of the four names in any
  world;
* a cached `f.tmp` name is in the directory a successful `fsyncdir` would make
  durable.
-/

namespace Mochi.Crash.Proof

open Mochi.Crash

/-- The directory after persisting the first `k` pending operations. -/
def dirAt (fs : FS) (k : Nat) : Dir := applyDOps (fs.dpend.take k) fs.ddur

/-- The directory a successful `fsyncdir` would make durable. -/
def dirAll (fs : FS) : Dir := applyDOps fs.dpend fs.ddur

def World (fs : FS) (d : Dir) : Prop := d = fs.dcache ∨ ∃ k, d = dirAt fs k

theorem world_cache (fs : FS) : World fs fs.dcache := Or.inl rfl

theorem world_at (fs : FS) (k : Nat) : World fs (dirAt fs k) := Or.inr ⟨k, rfl⟩

theorem world_all (fs : FS) : World fs (dirAll fs) :=
  Or.inr ⟨fs.dpend.length, by simp [dirAt, dirAll, List.take_length]⟩

def RdIn (fs : FS) (n : Name) (b : Bytes) : Prop :=
  (fs.dcache n = none ∧ b = []) ∨ (∃ i, fs.dcache n = some i ∧ b = (fs.files i).cache) ∨
  ∃ k, (dirAt fs k n = none ∧ b = []) ∨
    (∃ i, dirAt fs k n = some i ∧ Persist (fs.files i).dur (fs.files i).pend b)

def names4 : List Name := [objF, logF, tmp objF, tmp logF]

structure GS (fs : FS) : Prop where
  inj : ∀ d, World fs d → ∀ a ∈ names4, ∀ b ∈ names4, a ≠ b → ∀ i, d a = some i → d b ≠ some i
  bnd : ∀ d, World fs d → ∀ n i, d n = some i → i < fs.next
  tmpOnly : ∀ g, g = objF ∨ g = logF → ∀ j, fs.dcache (tmp g) = some j →
    ∀ d, World fs d → ∀ n ∈ names4, n ≠ tmp g → d n ≠ some j
  tmpAll : ∀ g, g = objF ∨ g = logF → ∀ j, fs.dcache (tmp g) = some j → dirAll fs (tmp g) = some j

/-! ## Names -/

theorem objF_ne_logF : objF ≠ logF := by decide
theorem tmpO_ne_objF : tmp objF ≠ objF := by decide
theorem tmpO_ne_logF : tmp objF ≠ logF := by decide
theorem tmpL_ne_objF : tmp logF ≠ objF := by decide
theorem tmpL_ne_logF : tmp logF ≠ logF := by decide
theorem tmpO_ne_tmpL : tmp objF ≠ tmp logF := by decide

theorem mem_names4 {n : Name} : n ∈ names4 ↔ n = objF ∨ n = logF ∨ n = tmp objF ∨ n = tmp logF := by
  simp [names4]

/-! ## The empty file system -/

theorem gs_empty : GS FS.empty := by
  have hw : ∀ d, World FS.empty d → d = fun _ => none := by
    rintro d (rfl | ⟨k, rfl⟩)
    · rfl
    · funext n; simp [dirAt, FS.empty, applyDOps]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd; rw [hw d hd]; simp
  · intro d hd; rw [hw d hd]; simp
  · intro g _ j hj; simp [FS.empty] at hj
  · intro g _ j hj; simp [FS.empty] at hj

theorem rdIn_empty {n : Name} {b : Bytes} (h : RdIn FS.empty n b) : b = [] := by
  rcases h with ⟨-, rfl⟩ | ⟨i, hi, -⟩ | ⟨k, ⟨-, rfl⟩ | ⟨i, hi, -⟩⟩
  · rfl
  · simp [FS.empty] at hi
  · rfl
  · simp [dirAt, FS.empty, applyDOps] at hi

/-! ## Steps that do not touch the directory -/

theorem world_setFile {fs : FS} {i : Ino} {f : File} {d : Dir} :
    World (fs.setFile i f) d ↔ World fs d := Iff.rfl

theorem gs_setFile {fs : FS} {i : Ino} {f : File} (h : GS fs) : GS (fs.setFile i f) :=
  ⟨h.inj, h.bnd, h.tmpOnly, h.tmpAll⟩

theorem setFile_ne {fs : FS} {i j : Ino} {f : File} (h : j ≠ i) : (fs.setFile i f).files j = fs.files j := by
  simp [setFile_files, h]

theorem setFile_eq {fs : FS} {i : Ino} {f : File} : (fs.setFile i f).files i = f := by
  simp [setFile_files]

/-- Changing a file that no world names `n` by leaves `n` readable as before. -/
theorem rdIn_setFile {fs : FS} {j : Ino} {f : File} {n : Name} {b : Bytes}
    (hj : ∀ d, World fs d → d n ≠ some j) :
    RdIn (fs.setFile j f) n b ↔ RdIn fs n b := by
  have hc : ∀ i, fs.dcache n = some i → (fs.setFile j f).files i = fs.files i := by
    intro i hi; exact setFile_ne (by rintro rfl; exact hj _ (world_cache fs) hi)
  have hw : ∀ k i, dirAt fs k n = some i → (fs.setFile j f).files i = fs.files i := by
    intro k i hi; exact setFile_ne (by rintro rfl; exact hj _ (world_at fs k) hi)
  unfold RdIn
  constructor
  · rintro (h | ⟨i, hi, rfl⟩ | ⟨k, h | ⟨i, hi, hp⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi, by rw [hc i hi]⟩)
    · exact Or.inr (Or.inr ⟨k, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨k, Or.inr ⟨i, hi, by rw [← hw k i hi]; exact hp⟩⟩)
  · rintro (h | ⟨i, hi, rfl⟩ | ⟨k, h | ⟨i, hi, hp⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi, by rw [hc i hi]⟩)
    · exact Or.inr (Or.inr ⟨k, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨k, Or.inr ⟨i, hi, by rw [hw k i hi]; exact hp⟩⟩)

/-- An `fsync` (successful or not) of inode `i`: what is readable only narrows. -/
theorem rdIn_sync {fs : FS} {i : Ino} {x : Bytes} {n : Name} {b : Bytes}
    (hx : Persist (fs.files i).dur (fs.files i).pend x)
    (h : RdIn (fs.setFile i { fs.files i with dur := x, pend := [] }) n b) :
    RdIn fs n b := by
  rcases h with h | ⟨i', hi, rfl⟩ | ⟨k, h | ⟨i', hi, hp⟩⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨i', hi, ?_⟩)
    rw [setFile_files]; split <;> simp_all
  · exact Or.inr (Or.inr ⟨k, Or.inl h⟩)
  · refine Or.inr (Or.inr ⟨k, Or.inr ⟨i', hi, ?_⟩⟩)
    rw [setFile_files] at hp
    split at hp
    · subst i'; rw [persist_nil.1 hp]; exact hx
    · exact hp

/-! ## The directory -/

theorem dirAt_snoc (fs : FS) (o : DOp) (k : Nat) :
    (k ≤ fs.dpend.length ∧ applyDOps ((fs.dpend ++ [o]).take k) fs.ddur = dirAt fs k) ∨
    applyDOps ((fs.dpend ++ [o]).take k) fs.ddur = o.apply (dirAll fs) :=
  take_snoc_cases _ _ _ _

/-- The worlds after a directory operation `o` (cached and pending). -/
theorem world_dop {fs fs' : FS} {o : DOp} (hc : fs'.dcache = o.apply fs.dcache)
    (hp : fs'.dpend = fs.dpend ++ [o]) (hd : fs'.ddur = fs.ddur) {d : Dir} (h : World fs' d) :
    d = o.apply fs.dcache ∨ (∃ k, d = dirAt fs k) ∨ d = o.apply (dirAll fs) := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact Or.inl hc
  · unfold dirAt; rw [hp, hd]
    rcases dirAt_snoc fs o k with ⟨-, h⟩ | h
    · exact Or.inr (Or.inl ⟨k, h⟩)
    · exact Or.inr (Or.inr h)

theorem dirAll_dop {fs fs' : FS} {o : DOp} (hp : fs'.dpend = fs.dpend ++ [o]) (hd : fs'.ddur = fs.ddur) :
    dirAll fs' = o.apply (dirAll fs) := by
  unfold dirAll; rw [hp, hd, applyDOps_snoc]

theorem create_apply (m : Name) (i : Ino) (d : Dir) (n : Name) :
    (DOp.create m i).apply d n = if n = m then some i else d n := rfl

theorem rename_apply_some {a m : Name} {j : Ino} {d : Dir} (h : d a = some j) (n : Name) :
    (DOp.rename a m).apply d n = if n = m then some j else if n = a then none else d n := by
  simp [DOp.apply, h]

theorem rename_apply_none {a m : Name} {d : Dir} (h : d a = none) : (DOp.rename a m).apply d = d := by
  simp [DOp.apply, h]

/-- `fsyncdir`, successful or failed, and a power loss: worlds only narrow. -/
theorem world_narrow {fs fs' : FS} (hc : fs'.dcache = fs.dcache ∨ ∃ k, fs'.dcache = dirAt fs k)
    (hw : ∀ k, ∃ k', dirAt fs' k = dirAt fs k') {d : Dir} (h : World fs' d) : World fs d := by
  rcases h with rfl | ⟨k, rfl⟩
  · rcases hc with h | ⟨k, h⟩
    · rw [h]; exact world_cache fs
    · rw [h]; exact world_at fs k
  · obtain ⟨k', h⟩ := hw k; rw [h]; exact world_at fs k'

theorem dirAt_nil (fs : FS) (h : fs.dpend = []) (k : Nat) : dirAt fs k = fs.ddur := by
  simp [dirAt, h, applyDOps]

theorem fsyncdir_dirAt (fs : FS) (k : Nat) :
    dirAt { fs with ddur := applyDOps fs.dpend fs.ddur, dpend := [] } k = dirAt fs fs.dpend.length := by
  simp [dirAt, applyDOps, List.take_length]

theorem fsyncdirFail_dirAt (fs : FS) (k₀ k : Nat) :
    dirAt { fs with ddur := applyDOps (fs.dpend.take k₀) fs.ddur, dpend := [] } k = dirAt fs k₀ := by
  simp [dirAt, applyDOps]

/-! ## Crashes -/

theorem rdIn_powerLoss {fs fs' : FS} (hp : PowerLoss fs fs') (hr : fs'.rdur = true) {n : Name} {b : Bytes}
    (h : RdIn fs' n b) : RdIn fs n b := by
  obtain ⟨-, -, -, hc, hpend, -, -, hon⟩ := hp
  obtain ⟨⟨k₀, -, hd⟩, hf⟩ := hon hr
  have hat : ∀ k, dirAt fs' k = dirAt fs k₀ := by
    intro k; simp [dirAt, hpend, applyDOps, hd]
  have hcache : fs'.dcache = dirAt fs k₀ := by rw [hc, hd]; rfl
  rcases h with ⟨hn, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, ⟨hn, rfl⟩ | ⟨i, hi, hpb⟩⟩
  · exact Or.inr (Or.inr ⟨k₀, Or.inl ⟨by rw [← hcache]; exact hn, rfl⟩⟩)
  · refine Or.inr (Or.inr ⟨k₀, Or.inr ⟨i, by rw [← hcache]; exact hi, ?_⟩⟩)
    rw [(hf i).2.1]; exact (hf i).1
  · exact Or.inr (Or.inr ⟨k₀, Or.inl ⟨by rw [← hat k]; exact hn, rfl⟩⟩)
  · refine Or.inr (Or.inr ⟨k₀, Or.inr ⟨i, by rw [← hat k]; exact hi, ?_⟩⟩)
    rw [(hf i).2.2, persist_nil] at hpb
    rw [hpb]; exact (hf i).1

/-- After a power loss every world is the durable directory. -/
theorem world_powerLoss {fs' : FS} (hc : fs'.dcache = fs'.ddur) (hpend : fs'.dpend = [])
    {d : Dir} (h : World fs' d) : d = fs'.ddur := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact hc
  · simp [dirAt, hpend, applyDOps]

/-- A power loss that loses the store directory leaves it empty. -/
theorem rdIn_lost {fs' : FS} (hc : fs'.dcache = fs'.ddur) (hpend : fs'.dpend = [])
    (h0 : fs'.ddur = fun _ => none) {n : Name} {b : Bytes} (h : RdIn fs' n b) : b = [] := by
  rcases h with ⟨-, rfl⟩ | ⟨i, hi, -⟩ | ⟨k, ⟨-, rfl⟩ | ⟨i, hi, -⟩⟩
  · rfl
  · rw [hc, h0] at hi; cases hi
  · rfl
  · rw [world_powerLoss hc hpend (world_at fs' k), h0] at hi; cases hi

theorem gs_crash {fs fs' : FS} (hc : Crash fs fs') (h : GS fs) : GS fs' := by
  rcases hc with rfl | hp
  · exact h
  obtain ⟨-, -, -, hcd, hpend, hnext, hoff, hon⟩ := hp
  cases hr : fs'.rdur with
  | false =>
    have h0 := hoff hr
    have hw : ∀ d, World fs' d → d = fun _ => none := fun d hd' => by
      rw [world_powerLoss hcd hpend hd', h0]
    refine ⟨fun d hd' => by rw [hw d hd']; simp, fun d hd' => by rw [hw d hd']; simp, ?_, ?_⟩
    · intro g _ j hj; rw [hcd, h0] at hj; cases hj
    · intro g _ j hj; rw [hcd, h0] at hj; cases hj
  | true =>
  obtain ⟨⟨k₀, -, hd⟩, -⟩ := hon hr
  have hdur : fs'.ddur = dirAt fs k₀ := hd
  have hw : ∀ d, World fs' d → d = dirAt fs k₀ := fun d hd' => by
    rw [world_powerLoss hcd hpend hd', hdur]
  refine ⟨fun d hd' => by rw [hw d hd']; exact h.inj _ (world_at fs k₀),
    fun d hd' n i hi => by rw [hnext]; rw [hw d hd'] at hi; exact h.bnd _ (world_at fs k₀) n i hi, ?_, ?_⟩
  · intro g hg j hj d hd' n hn hne
    rw [hcd, hdur] at hj
    rw [hw d hd']
    exact h.inj _ (world_at fs k₀) _ (by rcases hg with rfl | rfl <;> simp [names4]) _ hn (Ne.symm hne) _ hj
  · intro g _ j hj
    have : dirAll fs' = fs'.ddur := by simp [dirAll, hpend, applyDOps]
    rw [this, ← hcd]; exact hj

/-! ## What recovery can read, with the store directory -/

/-- After some crash from `fs`, the file named `n` holds `b`: the store
directory may be lost (if it is not durable), or as in `RdIn`. -/
def Readable (fs : FS) (n : Name) (b : Bytes) : Prop :=
  (fs.rdur = false ∧ b = []) ∨ RdIn fs n b

/-- A step that keeps `rdur` and narrows `RdIn` narrows `Readable`. -/
theorem readable_lift {fs fs' : FS} {n : Name} (hr : fs'.rdur = fs.rdur)
    (h : ∀ b, RdIn fs' n b → RdIn fs n b) {b : Bytes} (hb : Readable fs' n b) : Readable fs n b := by
  rcases hb with ⟨h0, rfl⟩ | hb
  · exact Or.inl ⟨hr ▸ h0, rfl⟩
  · exact Or.inr (h b hb)

theorem readable_in {fs : FS} {n : Name} {b : Bytes} (hr : fs.rdur = true) (h : Readable fs n b) :
    RdIn fs n b := by
  rcases h with ⟨h0, -⟩ | h
  · rw [hr] at h0; cases h0
  · exact h

theorem readable_empty {n : Name} {b : Bytes} (h : Readable FS.empty n b) : b = [] := by
  rcases h with ⟨-, rfl⟩ | h
  · rfl
  · exact rdIn_empty h

theorem readable_setFile {fs : FS} {j : Ino} {f : File} {n : Name} {b : Bytes}
    (hj : ∀ d, World fs d → d n ≠ some j) :
    Readable (fs.setFile j f) n b ↔ Readable fs n b := by
  unfold Readable; rw [rdIn_setFile hj]; rfl

theorem readable_sync {fs : FS} {i : Ino} {x : Bytes} {n : Name} {b : Bytes}
    (hx : Persist (fs.files i).dur (fs.files i).pend x)
    (h : Readable (fs.setFile i { fs.files i with dur := x, pend := [] }) n b) :
    Readable fs n b :=
  readable_lift (fs := fs) (fs' := fs.setFile i { fs.files i with dur := x, pend := [] }) rfl
    (fun _ h => rdIn_sync (fs := fs) (i := i) hx h) h

theorem readable_crash {fs fs' : FS} (hc : Crash fs fs') {n : Name} {b : Bytes}
    (h : Readable fs' n b) : Readable fs n b := by
  rcases hc with rfl | hp
  · exact h
  have hp' := hp
  obtain ⟨hrd, -, -, hc, hpend, -, hoff, -⟩ := hp
  cases hr : fs'.rdur with
  | false =>
    have hb : b = [] := by
      rcases h with ⟨-, rfl⟩ | h
      · rfl
      · exact rdIn_lost hc hpend (hoff hr) h
    subst hb
    have : fs.rdur = false := by
      rcases hrd with e | e <;> rw [hr] at e
      · exact e.symm
      · revert e; cases fs.rdur <;> simp
    exact Or.inl ⟨this, rfl⟩
  | true => exact Or.inr (rdIn_powerLoss hp' hr (readable_in hr h))

end Mochi.Crash.Proof
