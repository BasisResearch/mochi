import Mochi.Swap.Wal
import Mochi.Crash.Proof.Basic

/-!
# Views: what a boot after a crash can see

A *view* is a parent directory, a directory for every directory id and the bytes
of every inode: what the cache holds after some crash from `fs`. A kill leaves
the cache (`kview`); a power loss leaves a prefix of the parent's pending
operations, of each directory's, and a persisted state of each file (`PView`).

`view_crash`: every view after a crash was a view before it. The other lemmas
describe the views after each kind of change to the file system: syncs only
narrow them; an operation appended to a pending list adds the views with it
applied.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps)
open Mochi.Crash.Proof (persist_nil persist_full persist_snoc applyOps_snoc applyDOps_append applyDOps_snoc)

structure View where
  pc : PDir
  dc : DId → Dir
  fc : Ino → Bytes

def kview (fs : FS) : View := ⟨fs.pcache, fun x => (fs.dirs x).cache, fun i => (fs.files i).cache⟩

def PView (fs : FS) (V : View) : Prop :=
  (∃ k, k ≤ fs.ppend.length ∧ V.pc = applyPOps (fs.ppend.take k) fs.pdur) ∧
  (∀ x, ∃ j, j ≤ (fs.dirs x).pend.length ∧ V.dc x = applyDOps ((fs.dirs x).pend.take j) (fs.dirs x).dur) ∧
  (∀ i, Persist (fs.files i).dur (fs.files i).pend (V.fc i))

def IsView (fs : FS) (V : View) : Prop := V = kview fs ∨ PView fs V

theorem isView_k (fs : FS) : IsView fs (kview fs) := Or.inl rfl

theorem applyPOps_append (l₁ l₂ : List POp) (p : PDir) :
    applyPOps (l₁ ++ l₂) p = applyPOps l₂ (applyPOps l₁ p) := by
  simp [applyPOps, List.foldl_append]

theorem applyPOps_snoc (l : List POp) (o : POp) (p : PDir) :
    applyPOps (l ++ [o]) p = o.apply (applyPOps l p) := by
  simp [applyPOps, List.foldl_append]

/-! ## Crashes -/

theorem view_crash {fs fs' : FS} {V : View} (hc : Crash fs fs') (h : IsView fs' V) : IsView fs V := by
  rcases hc with rfl | ⟨⟨k, hk, hpd⟩, hpc, hpp, -, -, hd, hf⟩
  · exact h
  · -- after a power loss every view is the durable state, which was a view before
    have hk' : kview fs' = ⟨fs'.pdur, fun x => (fs'.dirs x).dur, fun i => (fs'.files i).dur⟩ := by
      simp only [kview, hpc]
      congr 1
      · funext x; exact (hd x).2.1
      · funext i; exact (hf i).2.1
    have hV : V = kview fs' := by
      rcases h with rfl | ⟨⟨j, hj, hpcV⟩, hdc, hfc⟩
      · rfl
      · rw [hk']
        cases V with
        | mk pc dc fc =>
          simp only at hpcV hdc hfc
          congr 1
          · rw [hpcV, hpp]; simp [applyPOps]
          · funext x; obtain ⟨j', -, e⟩ := hdc x; rw [e, (hd x).2.2]; simp [applyDOps]
          · funext i; have := hfc i; rw [(hf i).2.2] at this; exact persist_nil.1 this
    subst hV
    right; rw [hk']
    exact ⟨⟨k, hk, hpd⟩, fun x => (hd x).1, fun i => (hf i).1⟩

/-! ## Syncs narrow the views -/

/-- `fsyncdir` of `x` having persisted the first `k` pending operations. -/
def syncDirFS (fs : FS) (x : DId) (k : Nat) : FS :=
  fs.setDir x ⟨applyDOps ((fs.dirs x).pend.take k) (fs.dirs x).dur, (fs.dirs x).cache, []⟩

/-- `fsyncparent` having persisted the first `k` pending operations, keeping `Q`. -/
def syncParentFS (fs : FS) (k : Nat) (Q : List POp) : FS :=
  { fs with pdur := applyPOps (fs.ppend.take k) fs.pdur, ppend := Q }

/-- `fsync` of inode `i` (successful, or failed persisting `b`). -/
theorem view_syncFile {fs : FS} {i : Ino} {b : Bytes} (hb : Persist (fs.files i).dur (fs.files i).pend b)
    {V : View} (h : IsView (fs.setFile i { fs.files i with dur := b, pend := [] }) V) : IsView fs V := by
  rcases h with rfl | ⟨hp, hd, hf⟩
  · left; simp only [kview, FS.setFile]; congr 1; funext j; split <;> simp_all
  · refine Or.inr ⟨hp, hd, fun j => ?_⟩
    have := hf j
    simp only [FS.setFile] at this
    split at this
    · subst j; rw [persist_nil.1 this]; exact hb
    · exact this

/-- `fsyncdir` of directory `x` (persisting the first `k` pending operations). -/
theorem view_syncDir {fs : FS} {x : DId} {k : Nat} (hk : k ≤ (fs.dirs x).pend.length) {V : View}
    (h : IsView (syncDirFS fs x k) V) : IsView fs V := by
  rcases h with rfl | ⟨hp, hd, hf⟩
  · left; simp only [kview, syncDirFS, FS.setDir]; congr 1; funext y; split <;> simp_all
  · refine Or.inr ⟨hp, fun y => ?_, hf⟩
    obtain ⟨j, hj, e⟩ := hd y
    simp only [syncDirFS, FS.setDir] at hj e
    split at e
    · subst y; simp only [List.take_nil, applyDOps, List.foldl_nil] at e
      exact ⟨k, hk, e⟩
    · exact ⟨j, by simpa [*] using hj, e⟩

/-- `fsyncparent`, successful or failed, on either platform. -/
theorem view_syncParent {fs : FS} {k : Nat} {Q : List POp} (hk : k ≤ fs.ppend.length)
    (hQ : Q = fs.ppend.drop k ∨ Q = []) {V : View}
    (h : IsView (syncParentFS fs k Q) V) : IsView fs V := by
  rcases h with rfl | ⟨⟨j, hj, e⟩, hd, hf⟩
  · left; rfl
  · refine Or.inr ⟨?_, hd, hf⟩
    simp only [syncParentFS] at hj e
    rcases hQ with rfl | rfl
    · refine ⟨k + j, ?_, ?_⟩
      · simp at hj; omega
      · rw [e, ← applyPOps_append, ← List.take_add]
    · simp at hj; subst hj
      exact ⟨k, hk, by simpa [applyPOps] using e⟩

/-! ## Appending an operation -/

/-- A parent operation: the views are the old ones, and the old ones with `o` applied. -/
theorem view_pop {fs : FS} {o : POp} {V' : View} (h : IsView (fs.pop o) V') :
    (V' = { kview fs with pc := o.apply fs.pcache }) ∨
    ∃ V, PView fs V ∧ (V' = V ∨ V' = { V with pc := o.apply V.pc }) := by
  rcases h with rfl | ⟨⟨k, hk, e⟩, hd, hf⟩
  · left; rfl
  · right
    simp only [FS.pop, List.length_append, List.length_singleton] at hk e
    by_cases hkl : k ≤ fs.ppend.length
    · refine ⟨V', ⟨⟨k, hkl, ?_⟩, hd, hf⟩, Or.inl rfl⟩
      rw [e, List.take_append_of_le_length hkl]
    · have hk' : k = fs.ppend.length + 1 := by omega
      subst hk'
      refine ⟨{ V' with pc := applyPOps fs.ppend fs.pdur },
        ⟨⟨fs.ppend.length, Nat.le_refl _, by simp⟩, hd, hf⟩, Or.inr ?_⟩
      cases V'; simp only at e ⊢
      rw [e, List.take_of_length_le (by simp), applyPOps_snoc]

/-- A directory operation on directory `x`. -/
theorem view_dop {fs : FS} {x : DId} {o : DOp} {V' : View} (h : IsView (fs.dop x o) V') :
    (V' = { kview fs with dc := fun y => if y = x then o.apply (fs.dirs x).cache else (fs.dirs y).cache }) ∨
    ∃ V, PView fs V ∧ (V' = V ∨ V' = { V with dc := fun y => if y = x then o.apply (V.dc x) else V.dc y }) := by
  rcases h with rfl | ⟨hp, hd, hf⟩
  · left; simp only [kview, FS.dop, FS.setDir]; congr 1; funext y; split <;> simp_all
  · right
    obtain ⟨j, hj, e⟩ := hd x
    simp only [FS.dop, FS.setDir, ↓reduceIte, List.length_append, List.length_singleton] at hj e
    have hd' : ∀ y, y ≠ x → ∃ j, j ≤ (fs.dirs y).pend.length ∧
        V'.dc y = applyDOps ((fs.dirs y).pend.take j) (fs.dirs y).dur := by
      intro y hy; obtain ⟨j, hj, e⟩ := hd y; simp only [FS.dop, FS.setDir, hy, ↓reduceIte] at hj e; exact ⟨j, hj, e⟩
    by_cases hjl : j ≤ (fs.dirs x).pend.length
    · refine ⟨V', ⟨hp, fun y => ?_, hf⟩, Or.inl rfl⟩
      by_cases hy : y = x
      · subst y; exact ⟨j, hjl, by rw [e, List.take_append_of_le_length hjl]⟩
      · exact hd' y hy
    · have hj' : j = (fs.dirs x).pend.length + 1 := by omega
      subst hj'
      let V : View := { V' with dc := fun y => if y = x then applyDOps (fs.dirs x).pend (fs.dirs x).dur else V'.dc y }
      refine ⟨V, ⟨hp, fun y => ?_, hf⟩, Or.inr ?_⟩
      · by_cases hy : y = x
        · subst y; exact ⟨_, Nat.le_refl _, by simp [V]⟩
        · simpa [V, hy] using hd' y hy
      · cases V'; simp only [V] at e ⊢
        congr 1; funext y
        by_cases hy : y = x
        · subst y; simp only [↓reduceIte]; rw [e, List.take_of_length_le (by simp), applyDOps_snoc]
        · simp [hy]

/-- A write, append or truncate of inode `i`: the cache gets `c`, `op` is pending. -/
theorem view_fileOp {fs : FS} {i : Ino} {c : Bytes} {op : FOp} {V' : View}
    (h : IsView (fs.setFile i { fs.files i with cache := c, pend := (fs.files i).pend ++ [op] }) V') :
    (V' = { kview fs with fc := fun j => if j = i then c else (fs.files j).cache }) ∨
    ∃ V, PView fs V ∧ ∃ b, (b = applyOps ((fs.files i).pend ++ [op]) (fs.files i).dur ∨
        Persist (fs.files i).dur ((fs.files i).pend ++ [op]) b) ∧
      V' = { V with fc := fun j => if j = i then b else V.fc j } := by
  rcases h with rfl | ⟨hp, hd, hf⟩
  · left; simp only [kview, FS.setFile]; congr 1; funext j; split <;> simp_all
  · right
    refine ⟨{ V' with fc := fun j => if j = i then (fs.files i).dur else V'.fc j },
      ⟨hp, hd, fun j => ?_⟩, V'.fc i, Or.inr ?_, ?_⟩
    · by_cases hj : j = i
      · subst j; simp only [if_true]
        exact ⟨0, Nat.zero_le _, Or.inl (by simp [Mochi.Crash.applyOps])⟩
      · have := hf j; simp only [FS.setFile, if_neg hj] at this; simp only [if_neg hj]; exact this
    · have := hf i; simp only [FS.setFile, if_pos rfl] at this; exact this
    · cases V'; simp only; congr 1; funext j; split <;> simp_all

end Mochi.Swap.Proof
