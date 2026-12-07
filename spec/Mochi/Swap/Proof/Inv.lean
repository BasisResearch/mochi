import Mochi.Swap.Proof.Rep
import Mochi.Swap.Proof.Steps

/-!
# The invariant

`Good P Q G F fs c` is the invariant `crash_adequacy` is applied with:

* `CrashOKP P Q fs`: every view reports objects satisfying `P` and records
  satisfying `Q` (for T10, `P`, `Q` say "allowed by the ghost state `G` and
  above the floor `F`").
* `Bnd fs`: directory ids and inodes named in any view are below `dnext`,
  `next`; in every view each directory names each inode at most once and the
  parent names each directory at most once.
* `GenInv fs`: every staging index named in any view is at most the generation
  or an index the cached parent names. (What makes a fresh staging index fresh
  in every view, `Wal.lean`.)
* `CleanInv fs`: if the cached store has no marker and both files are valid, the
  store is settled: in every view `.mochi` is the same directory, with the same
  two inodes, which hold exactly their cached bytes.
* `CtlInv`: what the program knows at its control state.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps objF logF dirtyF valid Batch)
open Mochi.Crash.Proof (GB OOK ROK persist_nil)
open Mochi.Impl (readLog frames)

def CrashOKP (P Q : List Bytes → Prop) (fs : FS) : Prop :=
  ∀ V, IsView fs V → ∀ o r, Rep V o r → P o ∧ Q r

structure Bnd (fs : FS) : Prop where
  dir : ∀ V, IsView fs V → ∀ d x, V.pc d = some x → x < fs.dnext
  ino : ∀ V, IsView fs V → ∀ x f i, V.dc x f = some i → i < fs.next
  inj : ∀ V, IsView fs V → ∀ x f g i, V.dc x f = some i → V.dc x g = some i → f = g
  pinj : ∀ V, IsView fs V → ∀ a b x, V.pc a = some x → V.pc b = some x → a = b

/-- The generation: the index in the cached `.mochi`'s `complete` (0 if none). -/
def genC (fs : FS) : Nat :=
  match (kview fs).ino .store doneF with
  | some i => genOf (fs.files i).cache
  | none => 0

def GenInv (fs : FS) : Prop :=
  ∀ V, IsView fs V → ∀ k, V.pc (.stg k) ≠ none →
    k ≤ genC fs ∨ ∃ j, k ≤ j ∧ (fs.pcache (.stg j) ≠ none ∨ fs.pcache (.old j) ≠ none)

/-- In every view `.mochi` is directory `x`, with `objects` at `io` and `log` at `il`. -/
def StoreAt (fs : FS) (x : DId) (io il : Ino) : Prop :=
  ∀ V, IsView fs V → V.pc .store = some x ∧ V.dc x objF = some io ∧ V.dc x logF = some il

/-- `StoreAt`, and both files hold exactly their cached bytes. -/
def Settled (fs : FS) (x : DId) (io il : Ino) : Prop :=
  StoreAt fs x io il ∧ (fs.files io).pend = [] ∧ (fs.files io).dur = (fs.files io).cache ∧
    (fs.files il).pend = [] ∧ (fs.files il).dur = (fs.files il).cache

def CleanInv (fs : FS) : Prop :=
  ∀ x io il, fs.pcache .store = some x → (fs.dirs x).cache dirtyF = none →
    (fs.dirs x).cache objF = some io → (fs.dirs x).cache logF = some il →
    valid (fs.files io).cache = (fs.files io).cache → valid (fs.files il).cache = (fs.files il).cache →
    Settled fs x io il

/-! ## Views and the store -/

theorem storeAt_k {fs : FS} {x : DId} {io il : Ino} (h : StoreAt fs x io il) :
    fs.pcache .store = some x ∧ (fs.dirs x).cache objF = some io ∧ (fs.dirs x).cache logF = some il :=
  h _ (isView_k fs)

/-- What a view can hold in inode `i`: the cache, or a persisted state. -/
def FileRd (fs : FS) (i : Ino) (b : Bytes) : Prop :=
  b = (fs.files i).cache ∨ Persist (fs.files i).dur (fs.files i).pend b

theorem isView_fc {fs : FS} {V : View} (h : IsView fs V) (i : Ino) : FileRd fs i (V.fc i) := by
  rcases h with rfl | ⟨-, -, hf⟩
  · exact Or.inl rfl
  · exact Or.inr (hf i)

theorem cont_store {V : View} {x : DId} {io il : Ino} (h : V.pc .store = some x ∧ V.dc x objF = some io ∧
    V.dc x logF = some il) : cont V .store objF = V.fc io ∧ cont V .store logF = V.fc il := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [cont, View.ino, h1, h2, h3]

/-- With `.mochi` fixed, every view reports what its two inodes hold. -/
theorem crashOK_store {P Q : List Bytes → Prop} {fs : FS} {x : DId} {io il : Ino} (hs : StoreAt fs x io il)
    (hP : ∀ b, FileRd fs io b → P (readLog b)) (hQ : ∀ b, FileRd fs il b → Q (readLog b)) :
    CrashOKP P Q fs := by
  intro V hV o r hr
  have h := hs V hV
  obtain ⟨rfl, rfl⟩ := rep_store (by rw [h.1]; simp) hr
  obtain ⟨e1, e2⟩ := cont_store h
  rw [e1, e2]; exact ⟨hP _ (isView_fc hV io), hQ _ (isView_fc hV il)⟩

/-- A view with one inode chosen freely among what it can hold, everything else durable. -/
def durView (fs : FS) (i : Ino) (b : Bytes) : View :=
  ⟨fs.pdur, fun x => (fs.dirs x).dur, fun j => if j = i then b else (fs.files j).dur⟩

theorem persist_self (b : Bytes) (ops : List FOp) : Persist b ops b :=
  ⟨0, Nat.zero_le _, Or.inl (by simp [Mochi.Crash.applyOps])⟩

theorem isView_dur {fs : FS} {i : Ino} {b : Bytes} (hb : Persist (fs.files i).dur (fs.files i).pend b) :
    IsView fs (durView fs i b) := by
  refine Or.inr ⟨⟨0, Nat.zero_le _, by simp [durView, applyPOps]⟩, fun x => ⟨0, Nat.zero_le _, by simp [durView, applyDOps]⟩,
    fun j => ?_⟩
  simp only [durView]; split
  · subst j; exact hb
  · exact persist_self _ _

/-- And conversely: with `.mochi` fixed, `CrashOKP` says each inode alone is fine. -/
theorem fileOK_of_crashOK {P Q : List Bytes → Prop} {fs : FS} {x : DId} {io il : Ino} (hs : StoreAt fs x io il)
    (hio : io ≠ il) (h : CrashOKP P Q fs) :
    (∀ b, FileRd fs io b → P (readLog b)) ∧ (∀ b, FileRd fs il b → Q (readLog b)) := by
  have go : ∀ V, IsView fs V → P (readLog (V.fc io)) ∧ Q (readLog (V.fc il)) := by
    intro V hV
    have hsv := hs V hV
    obtain ⟨e1, e2⟩ := cont_store hsv
    refine h V hV _ _ ⟨some .store, .store (by rw [hsv.1]; simp), ?_, ?_⟩
    · simp only [srcC]; rw [e1]
    · simp only [srcC]; rw [e2]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases hb with rfl | hb
    · exact (go _ (isView_k fs)).1
    · have := (go _ (isView_dur hb)).1; simpa [durView] using this
  · rcases hb with rfl | hb
    · exact (go _ (isView_k fs)).2
    · have := (go _ (isView_dur hb)).2; simpa [durView, Ne.symm hio] using this

/-- Settled: every view reports the cached bytes. -/
theorem rep_settled {fs : FS} {x : DId} {io il : Ino} (hs : Settled fs x io il) {V : View} (hV : IsView fs V)
    {o r : List Bytes} (hr : Rep V o r) :
    o = readLog (fs.files io).cache ∧ r = readLog (fs.files il).cache := by
  obtain ⟨hst, hpo, hdo, hpl, hdl⟩ := hs
  have h := hst V hV
  obtain ⟨rfl, rfl⟩ := rep_store (by rw [h.1]; simp) hr
  obtain ⟨e1, e2⟩ := cont_store h
  rw [e1, e2]
  have hfi : ∀ i, (fs.files i).pend = [] → (fs.files i).dur = (fs.files i).cache → V.fc i = (fs.files i).cache := by
    intro i hp hd
    rcases isView_fc hV i with e | e
    · exact e
    · rw [hp] at e; rw [persist_nil.1 e, hd]
  rw [hfi io hpo hdo, hfi il hpl hdl]; exact ⟨rfl, rfl⟩

/-! ## Narrowing -/

theorem crashOK_of {P Q : List Bytes → Prop} {fs fs' : FS} (h : CrashOKP P Q fs)
    (hn : ∀ V, IsView fs' V → (∃ W, IsView fs W ∧ ObsEq W V) ∨ ∀ o r, Rep V o r → P o ∧ Q r) :
    CrashOKP P Q fs' := by
  intro V hV o r hr
  rcases hn V hV with ⟨W, hW, he⟩ | hx
  · exact h W hW o r (rep_obsEq he hr)
  · exact hx o r hr

theorem crashOK_narrow {P Q : List Bytes → Prop} {fs fs' : FS} (h : CrashOKP P Q fs)
    (hn : ∀ V, IsView fs' V → IsView fs V) : CrashOKP P Q fs' :=
  fun V hV => h V (hn V hV)

theorem crashOK_mono {P Q P' Q' : List Bytes → Prop} {fs : FS} (h : CrashOKP P Q fs)
    (hP : ∀ o, P o → P' o) (hQ : ∀ r, Q r → Q' r) : CrashOKP P' Q' fs :=
  fun V hV o r hr => ⟨hP _ (h V hV o r hr).1, hQ _ (h V hV o r hr).2⟩

end Mochi.Swap.Proof
