import Mochi.Swap.Proof.View

/-!
# What each system call can do

One inversion lemma per call: the outcomes `Step p fs c r fs'` allows, as one of
a few shapes (no change, a file operation, a sync, a directory operation, a
parent operation).
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps)
open Mochi.Crash.Proof (persist_full)

/-- Creating `f` in directory `x`. -/
def createFS (fs : FS) (x : DId) (f : Name) : FS :=
  { fs.dop x (.create f fs.next) with
    files := fun j => if j = fs.next then File.empty else fs.files j, next := fs.next + 1 }

/-- Creating the store directory `d`. -/
def mkdirFS (fs : FS) (d : DName) : FS :=
  { fs.pop (.mk d fs.dnext) with
    dirs := fun y => if y = fs.dnext then SDir.empty else fs.dirs y, dnext := fs.dnext + 1 }

/-- A write or truncate of inode `i`, pending `op`. -/
def fileOpFS (fs : FS) (i : Ino) (op : FOp) : FS :=
  fs.setFile i { fs.files i with cache := op.apply (fs.files i).cache, pend := (fs.files i).pend ++ [op] }

/-- `fsync` of inode `i`, having persisted `b`. -/
def syncFileFS (fs : FS) (i : Ino) (b : Bytes) : FS :=
  fs.setFile i { fs.files i with dur := b, pend := [] }

variable {p : Plat} {fs fs' : FS} {r : Ret}

theorem ents_eq {fs : FS} {d : DName} {x : DId} (h : fs.pcache d = some x) : fs.ents d = (fs.dirs x).cache := by
  simp [FS.ents, h]

theorem step_read {d : DName} {f : Name} (h : Step p fs (.read d f) r fs') :
    fs' = fs ∧ ((∃ x i, fs.pcache d = some x ∧ (fs.dirs x).cache f = some i ∧ r = .data (fs.files i).cache) ∨
      (fs.ents d f = none ∧ r = .enoent) ∨ r = .err) := by
  cases h with
  | read hx hi => exact ⟨rfl, Or.inl ⟨_, _, hx, hi, rfl⟩⟩
  | enoent hc he => simp [Call.file?] at hc; obtain ⟨rfl, rfl⟩ := hc; exact ⟨rfl, Or.inr (Or.inl ⟨he, rfl⟩)⟩
  | fail => exact ⟨rfl, Or.inr (Or.inr rfl)⟩

theorem step_create {d : DName} {f : Name} (h : Step p fs (.create d f) r fs') :
    (r = .ok ∧ ∃ x, fs.pcache d = some x ∧ (fs.dirs x).cache f = none ∧ fs' = createFS fs x f) ∨
    (r ≠ .ok ∧ fs' = fs) := by
  cases h with
  | create hx hf => exact Or.inl ⟨rfl, _, hx, hf, rfl⟩
  | eexist => exact Or.inr ⟨by simp, rfl⟩
  | enoent hc => simp [Call.file?] at hc
  | fail => exact Or.inr ⟨by simp, rfl⟩

theorem step_create3 {d : DName} {f : Name} (h : Step p fs (.create d f) r fs') :
    (r = .ok ∧ ∃ x, fs.pcache d = some x ∧ (fs.dirs x).cache f = none ∧ fs' = createFS fs x f) ∨
    (r = .eexist ∧ fs' = fs ∧ fs.ents d f ≠ none) ∨ (r = .err ∧ fs' = fs) := by
  cases h with
  | create hx hf => exact Or.inl ⟨rfl, _, hx, hf, rfl⟩
  | eexist hx hi => exact Or.inr (Or.inl ⟨rfl, rfl, by simp [FS.ents, hx, hi]⟩)
  | enoent hc => simp [Call.file?] at hc
  | fail => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem step_write {d : DName} {f : Name} {off : Nat} {b : Bytes} (h : Step p fs (.write d f off b) r fs') :
    (∃ x i j, fs.pcache d = some x ∧ (fs.dirs x).cache f = some i ∧ j ≤ b.length ∧ r = writeRet b j ∧
      fs' = fileOpFS fs i (.write off (b.take j))) ∨ (r = .enoent ∧ fs' = fs) ∨ (r = .err ∧ fs' = fs) := by
  cases h with
  | write hx hi hj => exact Or.inl ⟨_, _, _, hx, hi, hj, rfl, rfl⟩
  | enoent => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | fail => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem step_append {d : DName} {f : Name} {b : Bytes} (h : Step p fs (.append d f b) r fs') :
    (∃ x i j, fs.pcache d = some x ∧ (fs.dirs x).cache f = some i ∧ j ≤ b.length ∧ r = writeRet b j ∧
      fs' = fileOpFS fs i (.write (fs.files i).cache.length (b.take j))) ∨
    (r = .enoent ∧ fs' = fs) ∨ (r = .err ∧ fs' = fs) := by
  cases h with
  | append hx hi hj => exact Or.inl ⟨_, _, _, hx, hi, hj, rfl, rfl⟩
  | enoent => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | fail => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem step_trunc {d : DName} {f : Name} {n : Nat} (h : Step p fs (.trunc d f n) r fs') :
    (∃ x i, fs.pcache d = some x ∧ (fs.dirs x).cache f = some i ∧ r = .ok ∧ fs' = fileOpFS fs i (.trunc n)) ∨
    (r ≠ .ok ∧ fs' = fs) := by
  cases h with
  | trunc hx hi => exact Or.inl ⟨_, _, hx, hi, rfl, rfl⟩
  | enoent => exact Or.inr ⟨by simp, rfl⟩
  | fail => exact Or.inr ⟨by simp, rfl⟩

theorem step_fsync {d : DName} {f : Name} (h : Step p fs (.fsync d f) r fs') :
    (∃ x i b, fs.pcache d = some x ∧ (fs.dirs x).cache f = some i ∧
      Persist (fs.files i).dur (fs.files i).pend b ∧ fs' = syncFileFS fs i b ∧
      (r = .ok → b = applyOps (fs.files i).pend (fs.files i).dur)) ∨ (r = .enoent ∧ fs' = fs) := by
  cases h with
  | fsync hx hi => exact Or.inl ⟨_, _, _, hx, hi, persist_full _ _, rfl, fun _ => rfl⟩
  | fsyncFail hx hi hb => exact Or.inl ⟨_, _, _, hx, hi, hb, rfl, fun h => by cases h⟩
  | enoent => exact Or.inr ⟨rfl, rfl⟩
  | fail hm => simp [Call.mayFail] at hm

theorem step_fsyncdir {d : DName} (h : Step p fs (.fsyncdir d) r fs') :
    (∃ x k, fs.pcache d = some x ∧ k ≤ (fs.dirs x).pend.length ∧ fs' = syncDirFS fs x k ∧
      (r = .ok → k = (fs.dirs x).pend.length)) ∨ (r = .enoent ∧ fs' = fs) := by
  cases h with
  | fsyncdir hx =>
    refine Or.inl ⟨_, _, hx, Nat.le_refl _, ?_, fun _ => rfl⟩
    simp only [syncDirFS, List.take_length]
  | fsyncdirFail hx hk => exact Or.inl ⟨_, _, hx, hk, rfl, fun h => by cases h⟩
  | enoent hc => simp [Call.file?] at hc
  | enoentDir => exact Or.inr ⟨rfl, rfl⟩
  | fail hm => simp [Call.mayFail] at hm

theorem step_unlink {d : DName} {f : Name} (h : Step p fs (.unlink d f) r fs') :
    (r = .ok ∧ ∃ x i, fs.pcache d = some x ∧ (fs.dirs x).cache f = some i ∧ fs' = fs.dop x (.unlink f)) ∨
    (r ≠ .ok ∧ fs' = fs) := by
  cases h with
  | unlink hx hi => exact Or.inl ⟨rfl, _, _, hx, hi, rfl⟩
  | enoent => exact Or.inr ⟨by simp, rfl⟩
  | fail => exact Or.inr ⟨by simp, rfl⟩

theorem step_list (h : Step p fs .list r fs') :
    fs' = fs ∧ ((∃ l, (∀ n, n ∈ l ↔ (fs.pcache n).isSome) ∧ r = .names l) ∨ r = .err) := by
  cases h with
  | list hl => exact ⟨rfl, Or.inl ⟨_, hl, rfl⟩⟩
  | enoent hc => simp [Call.file?] at hc
  | fail => exact ⟨rfl, Or.inr rfl⟩

theorem step_mkdir {d : DName} (h : Step p fs (.mkdir d) r fs') :
    (r = .ok ∧ fs.pcache d = none ∧ fs' = mkdirFS fs d) ∨ (r ≠ .ok ∧ fs' = fs) := by
  cases h with
  | mkdir hd => exact Or.inl ⟨rfl, hd, rfl⟩
  | mkdirExists => exact Or.inr ⟨by simp, rfl⟩
  | enoent hc => simp [Call.file?] at hc
  | fail => exact Or.inr ⟨by simp, rfl⟩

theorem step_renamedir {a b : DName} (h : Step p fs (.renamedir a b) r fs') :
    (r = .ok ∧ (∃ x, fs.pcache a = some x) ∧ fs.pcache b = none ∧ fs' = fs.pop (.mv a b)) ∨
    (r ≠ .ok ∧ fs' = fs) := by
  cases h with
  | renamedir ha hb => exact Or.inl ⟨rfl, ⟨_, ha⟩, hb, rfl⟩
  | renamedirExists => exact Or.inr ⟨by simp, rfl⟩
  | renamedirMissing => exact Or.inr ⟨by simp, rfl⟩
  | enoent hc => simp [Call.file?] at hc
  | fail => exact Or.inr ⟨by simp, rfl⟩

theorem step_rmdir {d : DName} (h : Step p fs (.rmdir d) r fs') :
    (r = .ok ∧ (∃ x, fs.pcache d = some x ∧ ∀ f, (fs.dirs x).cache f = none) ∧ fs' = fs.pop (.rm d)) ∨
    (r ≠ .ok ∧ fs' = fs) := by
  cases h with
  | rmdir hx he => exact Or.inl ⟨rfl, ⟨_, hx, he⟩, rfl⟩
  | rmdirFull => exact Or.inr ⟨by simp, rfl⟩
  | rmdirMissing => exact Or.inr ⟨by simp, rfl⟩
  | enoent hc => simp [Call.file?] at hc
  | fail => exact Or.inr ⟨by simp, rfl⟩

theorem step_fsyncparent (h : Step p fs .fsyncparent r fs') :
    ∃ k Q, k ≤ fs.ppend.length ∧ (Q = fs.ppend.drop k ∨ Q = []) ∧ fs' = syncParentFS fs k Q ∧
      (r = .ok → k = fs.ppend.length ∧ Q = []) := by
  cases h with
  | fsyncparent =>
    refine ⟨fs.ppend.length, [], Nat.le_refl _, Or.inr rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
    simp [syncParentFS]
  | fsyncparentFail hk hQ => exact ⟨_, _, hk, hQ.imp id (·.2), rfl, fun h => by cases h⟩
  | enoent hc => simp [Call.file?] at hc
  | fail hm => simp [Call.mayFail] at hm

end Mochi.Swap.Proof

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps)
open Mochi.Crash.Proof (persist_nil applyDOps_snoc)

/-! ## Views after the compound steps -/

theorem take_snoc_cases {α} (l : List α) (o : α) (j : Nat) (hj : j ≤ (l ++ [o]).length) :
    (j ≤ l.length ∧ (l ++ [o]).take j = l.take j) ∨ (l ++ [o]).take j = l ++ [o] := by
  by_cases h : j ≤ l.length
  · exact Or.inl ⟨h, List.take_append_of_le_length h⟩
  · right; apply List.take_of_length_le; simp at hj ⊢; omega

/-- The views after creating `f` in `x`: an old view, with `x` possibly changed by
the create, and anything in the fresh inode. -/
theorem view_create {fs : FS} {x : DId} {f : Name} {V' : View} (h : IsView (createFS fs x f) V') :
    ∃ V, IsView fs V ∧ V'.pc = V.pc ∧ (∀ y, y ≠ x → V'.dc y = V.dc y) ∧
      (V'.dc x = V.dc x ∨ (V'.dc x = (DOp.create f fs.next).apply (V.dc x) ∧
        (V.dc x = (fs.dirs x).cache ∨ V.dc x = applyDOps (fs.dirs x).pend (fs.dirs x).dur))) ∧
      (∀ j, j ≠ fs.next → V'.fc j = V.fc j) := by
  rcases h with rfl | ⟨hp, hd, hf⟩
  · refine ⟨kview fs, isView_k fs, rfl, fun y hy => ?_, Or.inr ⟨?_, Or.inl rfl⟩, fun j hj => ?_⟩
    · simp [kview, createFS, FS.dop, FS.setDir, hy]
    · simp [kview, createFS, FS.dop, FS.setDir]
    · simp [kview, createFS, FS.dop, FS.setDir, hj]
  · obtain ⟨j, hj, e⟩ := hd x
    simp only [createFS, FS.dop, FS.setDir, ↓reduceIte] at hj e
    have hdo : ∀ y, y ≠ x → ∃ j, j ≤ (fs.dirs y).pend.length ∧
        V'.dc y = applyDOps ((fs.dirs y).pend.take j) (fs.dirs y).dur := by
      intro y hy; obtain ⟨j, hj, e⟩ := hd y
      simp only [createFS, FS.dop, FS.setDir, hy, ↓reduceIte] at hj e; exact ⟨j, hj, e⟩
    let dx := if j ≤ (fs.dirs x).pend.length then V'.dc x else applyDOps (fs.dirs x).pend (fs.dirs x).dur
    let V : View := ⟨V'.pc, fun y => if y = x then dx else V'.dc y,
      fun i => if i = fs.next then (fs.files fs.next).dur else V'.fc i⟩
    have hpv : PView fs V := by
      refine ⟨hp, fun y => ?_, fun i => ?_⟩
      · by_cases hy : y = x
        · subst y; simp only [V, ↓reduceIte, dx]
          split
          · rename_i hle; exact ⟨j, hle, by rw [e, List.take_append_of_le_length hle]⟩
          · exact ⟨_, Nat.le_refl _, by simp⟩
        · simpa [V, hy] using hdo y hy
      · simp only [V]; split
        · subst i; exact persist_self _ _
        · rename_i hi; have := hf i; simpa [createFS, hi] using this
    refine ⟨V, Or.inr hpv, rfl, fun y hy => by simp [V, hy], ?_, fun i hi => by simp [V, hi]⟩
    simp only [V, ↓reduceIte, dx]
    split
    · exact Or.inl rfl
    · rename_i hle
      right; refine ⟨?_, Or.inr rfl⟩
      rw [e, List.take_of_length_le (by simp at hj ⊢; omega), applyDOps_snoc]
where
  persist_self (b : Bytes) (ops : List FOp) : Persist b ops b :=
    ⟨0, Nat.zero_le _, Or.inl (by simp [Mochi.Crash.applyOps])⟩

/-- The views after `mkdir d`: an old view, `d` possibly added as the fresh
directory, which is empty. -/
theorem view_mkdir {fs : FS} {d : DName} {V' : View} (h : IsView (mkdirFS fs d) V') :
    ∃ V, IsView fs V ∧ (V'.pc = V.pc ∨ V'.pc = (POp.mk d fs.dnext).apply V.pc) ∧
      (∀ y, y ≠ fs.dnext → V'.dc y = V.dc y) ∧ V'.dc fs.dnext = (fun _ => none) ∧ V'.fc = V.fc := by
  rcases h with rfl | ⟨⟨k, hk, e⟩, hd, hf⟩
  · refine ⟨kview fs, isView_k fs, Or.inr rfl, fun y hy => ?_, ?_, rfl⟩
    · simp [kview, mkdirFS, hy]
    · simp [kview, mkdirFS, SDir.empty]
  · simp only [mkdirFS, FS.pop, List.length_append, List.length_singleton] at hk e
    have hdo : ∀ y, y ≠ fs.dnext → ∃ j, j ≤ (fs.dirs y).pend.length ∧
        V'.dc y = applyDOps ((fs.dirs y).pend.take j) (fs.dirs y).dur := by
      intro y hy; obtain ⟨j, hj, e⟩ := hd y; simp only [mkdirFS, hy, ↓reduceIte] at hj e; exact ⟨j, hj, e⟩
    have hnew : V'.dc fs.dnext = fun _ => none := by
      obtain ⟨j, hj, e⟩ := hd fs.dnext
      simp only [mkdirFS, ↓reduceIte, SDir.empty, List.take_nil] at e
      rw [e]; rfl
    let pc := if k ≤ fs.ppend.length then V'.pc else applyPOps fs.ppend fs.pdur
    let V : View := ⟨pc, fun y => if y = fs.dnext then (fs.dirs fs.dnext).dur else V'.dc y, V'.fc⟩
    have hpv : PView fs V := by
      refine ⟨?_, fun y => ?_, fun i => by simpa [mkdirFS, FS.pop, V] using hf i⟩
      · simp only [V, pc]; split
        · rename_i hle; exact ⟨k, hle, by rw [e, List.take_append_of_le_length hle]⟩
        · exact ⟨_, Nat.le_refl _, by simp⟩
      · by_cases hy : y = fs.dnext
        · subst y; exact ⟨0, Nat.zero_le _, by simp [V, applyDOps]⟩
        · simpa [V, hy] using hdo y hy
    refine ⟨V, Or.inr hpv, ?_, fun y hy => by simp [V, hy], hnew, rfl⟩
    simp only [V, pc]; split
    · exact Or.inl rfl
    · rename_i hle
      right; rw [e, List.take_of_length_le (by simp; omega), applyPOps_snoc]

/-- The views after a parent operation, keeping which old views it applies to:
the cached one, or a durable one with every pending operation. -/
theorem view_pop' {fs : FS} {o : POp} {V' : View} (h : IsView (fs.pop o) V') :
    (V' = { kview fs with pc := o.apply fs.pcache }) ∨
    ∃ V, PView fs V ∧ (V' = V ∨ (V.pc = applyPOps fs.ppend fs.pdur ∧ V' = { V with pc := o.apply V.pc })) := by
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
        ⟨⟨fs.ppend.length, Nat.le_refl _, by simp⟩, hd, hf⟩, Or.inr ⟨rfl, ?_⟩⟩
      cases V'; simp only at e ⊢
      rw [e, List.take_of_length_le (by simp), applyPOps_snoc]

/-- Relational form: the views after a parent operation. -/
theorem view_pop_rel {fs : FS} {o : POp} {V' : View} (h : IsView (fs.pop o) V') :
    ∃ V, IsView fs V ∧ (V'.pc = V.pc ∨ V'.pc = o.apply V.pc) ∧ V'.dc = V.dc ∧ V'.fc = V.fc := by
  rcases view_pop' h with rfl | ⟨V, hV, rfl | ⟨-, rfl⟩⟩
  · exact ⟨kview fs, isView_k fs, Or.inr rfl, rfl, rfl⟩
  · exact ⟨V', Or.inr hV, Or.inl rfl, rfl, rfl⟩
  · exact ⟨V, Or.inr hV, Or.inr rfl, rfl, rfl⟩

/-- Relational form: the views after a directory operation on `x`. -/
theorem view_dop_rel {fs : FS} {x : DId} {o : DOp} {V' : View} (h : IsView (fs.dop x o) V') :
    ∃ V, IsView fs V ∧ V'.pc = V.pc ∧ (∀ y, y ≠ x → V'.dc y = V.dc y) ∧
      (V'.dc x = V.dc x ∨ V'.dc x = o.apply (V.dc x)) ∧ V'.fc = V.fc := by
  rcases view_dop h with rfl | ⟨V, hV, rfl | rfl⟩
  · exact ⟨kview fs, isView_k fs, rfl, fun y hy => by simp [kview, hy], Or.inr (by simp [kview]), rfl⟩
  · exact ⟨V', Or.inr hV, rfl, fun _ _ => rfl, Or.inl rfl, rfl⟩
  · exact ⟨V, Or.inr hV, rfl, fun y hy => by simp [hy], Or.inr (by simp), rfl⟩

/-- Relational form: the views after a file operation on `i`. -/
theorem view_fileOp_rel {fs : FS} {i : Ino} {op : FOp} {V' : View} (h : IsView (fileOpFS fs i op) V') :
    ∃ V, IsView fs V ∧ V'.pc = V.pc ∧ V'.dc = V.dc ∧ (∀ j, j ≠ i → V'.fc j = V.fc j) ∧
      (V'.fc i = op.apply (fs.files i).cache ∨ Persist (fs.files i).dur ((fs.files i).pend ++ [op]) (V'.fc i)) := by
  rcases view_fileOp h with rfl | ⟨V, hV, b, hb, rfl⟩
  · exact ⟨kview fs, isView_k fs, rfl, rfl, fun j hj => by simp [kview, hj], Or.inl (by simp)⟩
  · refine ⟨V, Or.inr hV, rfl, rfl, fun j hj => by simp [hj], ?_⟩
    rcases hb with rfl | hb
    · exact Or.inr (by simp; exact Mochi.Crash.Proof.persist_full _ _)
    · exact Or.inr (by simpa using hb)

end Mochi.Swap.Proof
