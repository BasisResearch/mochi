import Mochi.Swap.Proof.Glob
import Mochi.Crash.Proof.Serve

/-!
# What the program knows at each control state

* Boot: what it has read is the cache.
* Finding the source: the listing is exact; every staging index any view names
  is below the fresh index.
* `Stage`: the staging directory `x`, named `s<n>` only (in every view), holding
  the first `k` of its four creates (inodes `m`..`m+3`), nothing durable; every
  other staging index named in any view is below `n`; every inode other
  directories name is below `m`.
* `Staged`: the same after `fsyncdir`: the directory and both data files are
  durable and exact.
* `Done`: after the swap's `fsyncparent`: `.mochi` is `x` in every view.
* Serving: as in `Mochi.Crash.Proof.Inv`, for `.mochi`'s two inodes.
-/

namespace Mochi.Swap.Proof

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps objF logF dirtyF valid Batch)
open Mochi.Crash.Proof (GB OOK ROK PO PR)
open Mochi.Impl (readLog frames Codec)

/-- `omega` through the `Ino`/`DId` abbreviations. -/
macro "iomega" : tactic =>
  `(tactic| ((try unfold Mochi.Crash.Ino at *) <;> (try unfold Mochi.Swap.DId at *) <;> omega))

def ReadOK (P Q : List Bytes → Prop) (co cl : Bytes) : Prop := P (readLog co) ∧ Q (readLog cl)

/-- What the boot has read: `c` is the cached bytes of `.mochi`'s `f`. -/
def ReadAs (fs : FS) (f : Name) : Option Bytes → Prop
  | some c => ∃ x i, fs.pcache .store = some x ∧ (fs.dirs x).cache f = some i ∧ (fs.files i).cache = c
  | none => True

def Exact (fs : FS) (l : List DName) : Prop := ∀ d, d ∈ l ↔ (fs.pcache d).isSome

def ViewsLt (fs : FS) (n : Nat) : Prop := ∀ V, IsView fs V → ∀ k, V.pc (.stg k) ≠ none → k < n

def stageOps (m : Ino) : List DOp :=
  [.create dirtyF m, .create objF (m + 1), .create logF (m + 2), .create doneF (m + 3)]

def emptyDir : Dir := fun _ => none

/-- Facts that hold from `mkdir s<n>` until the swap. -/
structure Base (fs : FS) (n : Nat) (x : DId) (m : Ino) : Prop where
  below : ∀ V, IsView fs V → ∀ j y, V.pc (.stg j) = some y → j < n ∨ (j = n ∧ y = x)
  inos : ∀ V, IsView fs V → ∀ y f i, y ≠ x → V.dc y f = some i → i < m

/-- Building the staging directory: `k` creates done, nothing durable. -/
structure Stage (P Q : List Bytes → Prop) (fs : FS) (n : Nat) (x : DId) (m : Ino) (k : Nat) (co cl : Bytes) :
    Prop where
  ok : ReadOK P Q co cl
  base : Base fs n x m
  only : ∀ V, IsView fs V → ∀ d, V.pc d = some x → d = .stg n
  name : fs.pcache (.stg n) = some x
  full : applyPOps fs.ppend fs.pdur (.stg n) = some x
  store : fs.pcache .store ≠ some x
  dur : (fs.dirs x).dur = emptyDir
  pend : (fs.dirs x).pend = (stageOps m).take k
  cache : (fs.dirs x).cache = applyDOps ((stageOps m).take k) emptyDir
  next : fs.next = m + k

def exactF (C : Bytes) : File := ⟨C, C, []⟩

/-- The staging directory is complete and durable. -/
structure Staged (P Q : List Bytes → Prop) (fs : FS) (n : Nat) (x : DId) (m : Ino) (co cl : Bytes) : Prop where
  ok : ReadOK P Q co cl
  base : Base fs n x m
  dir : fs.dirs x = ⟨applyDOps (stageOps m) emptyDir, applyDOps (stageOps m) emptyDir, []⟩
  fo : fs.files (m + 1) = exactF (valid co)
  fl : fs.files (m + 2) = exactF (valid cl)
  fc : (fs.files (m + 3)).cache = Codec.encNat n
  next : fs.next = m + 4

/-- After the swap's `fsyncparent`: `.mochi` is `x` in every view. -/
structure Done (P Q : List Bytes → Prop) (fs : FS) (n : Nat) (x : DId) (m : Ino) (co cl : Bytes) : Prop where
  ok : ReadOK P Q co cl
  at_ : StoreAt fs x (m + 1) (m + 2)
  fo : fs.files (m + 1) = exactF (valid co)
  fl : fs.files (m + 2) = exactF (valid cl)
  fc : (fs.files (m + 3)).cache = Codec.encNat n
  dc : (fs.dirs x).cache doneF = some (m + 3)
  le : ∀ V, IsView fs V → ∀ k, V.pc (.stg k) ≠ none → k ≤ n

/-- Serving with the two files exactly `frames Os` and `frames Rs`, above the floor. -/
def Serving (G : GB) (F : List Bytes × List Bytes) (fs : FS) (Os Rs : List Bytes) : Prop :=
  ∃ x io il, StoreAt fs x io il ∧ io ≠ il ∧ fs.files io = exactF (frames Os) ∧ fs.files il = exactF (frames Rs) ∧
    OOK G Os ∧ ROK G Rs ∧ F.1 <+: Os ∧ F.2 <+: Rs

def CtlInv (P Q : List Bytes → Prop) (G : GB) (F : List Bytes × List Bytes) (fs : FS) : Ctl → Prop
  | .bootO => True
  | .bootL co => ReadAs fs objF co
  | .bootD co cl => ReadAs fs objF co ∧ ReadAs fs logF cl
  | .fastRec co cl => ReadOK P Q co cl ∧
      (∃ x io il, Settled fs x io il ∧ (fs.files io).cache = co ∧ (fs.files il).cache = cl) ∧
      valid co = co ∧ valid cl = cl
  | .list => True
  | .readGen l => Exact fs l ∧ DName.store ∈ l
  | .findS k l => Exact fs l ∧ DName.store ∉ l ∧ DName.stg k ∈ l ∧
      (∀ j, k < j → ¬ hasDone (kview fs) (.stg j)) ∧ ViewsLt fs (fresh l 0)
  | .readSO src l g => Cand (kview fs) (some src) ∧ ViewsLt fs (fresh l g)
  | .readSL src l g co => Cand (kview fs) (some src) ∧ ViewsLt fs (fresh l g) ∧ co = cont (kview fs) src objF
  | .mkS l g co cl => ReadOK P Q co cl ∧ ViewsLt fs (fresh l g)
  | .crD l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 0 co cl
  | .crO l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 1 co cl
  | .crL l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 2 co cl ∧ fs.files (m + 1) = File.empty
  | .wrO l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 3 co cl ∧
      fs.files (m + 1) = File.empty ∧ fs.files (m + 2) = File.empty
  | .syO l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 3 co cl ∧
      fs.files (m + 1) = ⟨[], valid co, [.write 0 (valid co)]⟩ ∧ fs.files (m + 2) = File.empty
  | .wrL l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 3 co cl ∧
      fs.files (m + 1) = exactF (valid co) ∧ fs.files (m + 2) = File.empty
  | .syL l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 3 co cl ∧
      fs.files (m + 1) = exactF (valid co) ∧ fs.files (m + 2) = ⟨[], valid cl, [.write 0 (valid cl)]⟩
  | .crC l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 3 co cl ∧
      fs.files (m + 1) = exactF (valid co) ∧ fs.files (m + 2) = exactF (valid cl)
  | .wrC l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 4 co cl ∧
      fs.files (m + 1) = exactF (valid co) ∧ fs.files (m + 2) = exactF (valid cl) ∧ fs.files (m + 3) = File.empty
  | .syS l g co cl => ∃ x m, Stage P Q fs (fresh l g) x m 4 co cl ∧
      fs.files (m + 1) = exactF (valid co) ∧ fs.files (m + 2) = exactF (valid cl) ∧
      (fs.files (m + 3)).cache = Codec.encNat (fresh l g)
  | .mvM l g co cl => ∃ x m, Staged P Q fs (fresh l g) x m co cl ∧
      (∀ V, IsView fs V → ∀ d, V.pc d = some x → d = .stg (fresh l g)) ∧ fs.pcache (.stg (fresh l g)) = some x ∧
      applyPOps fs.ppend fs.pdur (.stg (fresh l g)) = some x ∧ fs.pcache .store ≠ some x
  | .mvS l g co cl => ∃ x m, Staged P Q fs (fresh l g) x m co cl ∧
      (∀ V, IsView fs V → ∀ d, V.pc d = some x → d = .stg (fresh l g)) ∧ fs.pcache (.stg (fresh l g)) = some x ∧
      applyPOps fs.ppend fs.pdur (.stg (fresh l g)) = some x ∧ fs.pcache .store ≠ some x
  | .syP l g co cl => ∃ x m, Staged P Q fs (fresh l g) x m co cl ∧
      (∀ V, IsView fs V → ∀ d, V.pc d = some x → d = .stg (fresh l g) ∨ d = .store) ∧ fs.pcache .store = some x ∧
      applyPOps fs.ppend fs.pdur .store = some x
  | .unD l g co cl => ∃ x m, Done P Q fs (fresh l g) x m co cl
  | .clean todo _ co cl => ∃ n x m, Done P Q fs n x m co cl ∧ ∀ d ∈ todo, d ≠ .store
  | .recovered co cl => ReadOK P Q co cl ∧
      ∃ x io il, Settled fs x io il ∧ (fs.files io).cache = valid co ∧ (fs.files il).cache = valid cl
  | .serve lo ll => ∃ Os Rs, Serving G F fs Os Rs ∧ lo = (frames Os).length ∧ ll = (frames Rs).length
  | .begin lo ll _ => ∃ Os Rs, Serving G F fs Os Rs ∧ lo = (frames Os).length ∧ ll = (frames Rs).length
  | .markB lo ll b => ∃ G₀ Os Rs, G = G₀ ++ [(b, false, false)] ∧ Serving G₀ F fs Os Rs ∧
      lo = (frames Os).length ∧ ll = (frames Rs).length
  | .appendO lo ll b => ∃ G₀ Os Rs, G = G₀ ++ [(b, false, false)] ∧ Serving G₀ F fs Os Rs ∧
      lo = (frames Os).length ∧ ll = (frames Rs).length ∧ fs.ents .store dirtyF ≠ none
  | .syncO lo ll b => ∃ G₀ Os Rs x io il, G = G₀ ++ [(b, false, false)] ∧ StoreAt fs x io il ∧ io ≠ il ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ fs.files il = exactF (frames Rs) ∧
      fs.files io = ⟨frames Os, frames Os ++ frames b.objs, [.write (frames Os).length (frames b.objs)]⟩ ∧
      lo = (frames Os).length ∧ ll = (frames Rs).length ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧ fs.ents .store dirtyF ≠ none
  | .appendL lo ll b => ∃ G₀ Os Rs x io il, G = G₀ ++ [(b, false, true)] ∧ StoreAt fs x io il ∧ io ≠ il ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ fs.files io = exactF (frames (Os ++ b.objs)) ∧ fs.files il = exactF (frames Rs) ∧
      lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧
      fs.ents .store dirtyF ≠ none
  | .syncL lo ll b => ∃ G₀ Os Rs x io il, G = G₀ ++ [(b, false, true)] ∧ StoreAt fs x io il ∧ io ≠ il ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ fs.files io = exactF (frames (Os ++ b.objs)) ∧
      fs.files il = ⟨frames Rs, frames Rs ++ frames b.recs, [.write (frames Rs).length (frames b.recs)]⟩ ∧
      lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧
      fs.ents .store dirtyF ≠ none
  | .ack lo ll b => ∃ G₀ Os Rs x io il, G = G₀ ++ [(b, false, true)] ∧ StoreAt fs x io il ∧ io ≠ il ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ fs.files io = exactF (frames (Os ++ b.objs)) ∧
      fs.files il = exactF (frames (Rs ++ b.recs)) ∧
      lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧
      fs.ents .store dirtyF ≠ none
  | .repairTrunc f n lo ll => ∃ G₀ b Os Rs x io il, StoreAt fs x io il ∧ io ≠ il ∧ OOK G₀ Os ∧ ROK G₀ Rs ∧
      F.1 <+: Os ∧ F.2 <+: Rs ∧ fs.ents .store dirtyF ≠ none ∧
      ((f = objF ∧ G = G₀ ++ [(b, false, false)] ∧ fs.files il = exactF (frames Rs) ∧
          n = (frames Os).length ∧ lo = (frames Os).length ∧ ll = (frames Rs).length ∧
          (frames Os).IsPrefix (fs.files io).cache ∧
          (frames Os).IsPrefix (applyOps (fs.files io).pend (fs.files io).dur)) ∨
       (f = logF ∧ G = G₀ ++ [(b, false, true)] ∧ fs.files io = exactF (frames (Os ++ b.objs)) ∧
          n = (frames Rs).length ∧ lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧
          (frames Rs).IsPrefix (fs.files il).cache ∧
          (frames Rs).IsPrefix (applyOps (fs.files il).pend (fs.files il).dur)))
  | .repairSync f lo ll => ∃ G₀ b Os Rs x io il, StoreAt fs x io il ∧ io ≠ il ∧ OOK G₀ Os ∧ ROK G₀ Rs ∧
      F.1 <+: Os ∧ F.2 <+: Rs ∧ fs.ents .store dirtyF ≠ none ∧
      ((f = objF ∧ G = G₀ ++ [(b, false, false)] ∧ fs.files il = exactF (frames Rs) ∧
          lo = (frames Os).length ∧ ll = (frames Rs).length ∧
          (fs.files io).cache = frames Os ∧ applyOps (fs.files io).pend (fs.files io).dur = frames Os) ∨
       (f = logF ∧ G = G₀ ++ [(b, false, true)] ∧ fs.files io = exactF (frames (Os ++ b.objs)) ∧
          lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧
          (fs.files il).cache = frames Rs ∧ applyOps (fs.files il).pend (fs.files il).dur = frames Rs))
  | .unmarkB lo ll => ∃ Os Rs, Serving G F fs Os Rs ∧ lo = (frames Os).length ∧ ll = (frames Rs).length
  | .stop => True

def Good (P Q : List Bytes → Prop) (G : GB) (F : List Bytes × List Bytes) (fs : FS) (c : Ctl) : Prop :=
  CrashOKP P Q fs ∧ Bnd fs ∧ GenInv fs ∧ CleanInv fs ∧ CtlInv P Q G F fs c

abbrev GoodT (G : GB) (F : List Bytes × List Bytes) (fs : FS) (c : Ctl) : Prop :=
  Good (PO G F) (PR G F) G F fs c

end Mochi.Swap.Proof
