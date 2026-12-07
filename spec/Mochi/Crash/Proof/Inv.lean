import Mochi.Crash.Proof.World

/-!
# The invariant for T10

`Good G fs c`: with ghost state `G` (the issued batches, whether each was
acknowledged, whether its objects are durable),

* `CrashOK`: whatever a recovery after a crash could read is allowed (`OOK`
  for `objects`, `ROK` for `log`);
* `GS`: the directory invariant (`World.lean`);
* `CtlInv`: what the program knows at control state `c`.

This file has the definitions and the lemmas for directory steps (create,
rename, `fsyncdir`).
-/

namespace Mochi.Crash.Proof

open Mochi.Crash
open Mochi.Impl (frames readLog)

/-- Whatever a recovery after a crash could read satisfies `P` (objects) and
`Q` (log), as payload lists. -/
def CrashOKP (P Q : List Bytes → Prop) (fs : FS) : Prop :=
  (∀ b, Readable fs objF b → P (readLog b)) ∧ (∀ b, Readable fs logF b → Q (readLog b))

/-- For T10: allowed by the ghost state `G`, and extending the floor `F` (what
the last recovery returned). -/
def PO (G : GB) (F : List Bytes × List Bytes) (os : List Bytes) : Prop := OOK G os ∧ F.1 <+: os
def PR (G : GB) (F : List Bytes × List Bytes) (rs : List Bytes) : Prop := ROK G rs ∧ F.2 <+: rs

abbrev CrashOK (G : GB) (F : List Bytes × List Bytes) (fs : FS) : Prop := CrashOKP (PO G F) (PR G F) fs

/-- `f`'s inode holds exactly `C` with nothing pending, the cache and a
successful `fsyncdir` both name it, and `f.tmp` is gone. -/
def Done (fs : FS) (f : Name) (C : Bytes) : Prop :=
  ∃ i, fs.dcache f = some i ∧ dirAll fs f = some i ∧ fs.files i = ⟨C, C, []⟩ ∧ fs.dcache (tmp f) = none

/-- `f` is durable: the durable directory and the cache name an inode holding
exactly `C` with nothing pending. -/
def Durable (fs : FS) (f : Name) (C : Bytes) : Prop :=
  ∃ i, fs.ddur f = some i ∧ fs.dcache f = some i ∧ fs.files i = ⟨C, C, []⟩

def src (f : Name) (co cl : Bytes) : Bytes := if f = objF then co else cl

def ReadOK (P Q : List Bytes → Prop) (co cl : Bytes) : Prop := P (readLog co) ∧ Q (readLog cl)

/-- Copying `f` (`objects` first, then `log`), with the marker present. -/
def Copying (P Q : List Bytes → Prop) (fs : FS) (f : Name) (co cl : Bytes) : Prop :=
  ReadOK P Q co cl ∧ (f = objF ∨ (f = logF ∧ Done fs objF (valid co))) ∧ fs.dcache dirtyF ≠ none

/-- The pending directory operations leave the four names alone (only the
marker comes and goes). -/
def Quiet (fs : FS) : Prop := ∀ o ∈ fs.dpend, ∀ d n, n ∈ names4 → o.apply d n = d n

/-- Before the store directory exists (the boot reads and `mkdir`), or after a stop. -/
def PreMk : Ctl → Prop
  | .bootO | .bootL _ | .bootD _ _ | .mkdirS | .stop => True
  | _ => False

/-- Before the store directory is known durable. -/
def Early : Ctl → Prop
  | .bootO | .bootL _ | .bootD _ _ | .mkdirS | .markS | .syncP | .stop => True
  | _ => False

/-- No world names anything: the store directory is empty. -/
def InnerEmpty (fs : FS) : Prop := ∀ d, World fs d → ∀ n, d n = none

/-- The store directory: empty until it exists; it exists after `mkdir`, and is
durable once `fsyncparent` has succeeded. -/
def Root (fs : FS) (c : Ctl) : Prop :=
  (fs.rcache = false → InnerEmpty fs) ∧ (fs.rcache = true → fs.rdur = true ∨ fs.rpend = true) ∧
  (fs.rcache = true ∨ PreMk c) ∧ (fs.rdur = true ∨ Early c)

/-- Without the marker, if both files exist with no torn tail, the store is
clean: its directory is durable, the pending directory operations are quiet,
and both files are durable and exactly their cached bytes. -/
def DirtyInv (fs : FS) : Prop :=
  fs.dcache dirtyF = none → ∀ io il, fs.dcache objF = some io → fs.dcache logF = some il →
    valid (fs.files io).cache = (fs.files io).cache → valid (fs.files il).cache = (fs.files il).cache →
    fs.rdur = true ∧ Quiet fs ∧ Durable fs objF (fs.files io).cache ∧ Durable fs logF (fs.files il).cache

/-- What the boot has read: `c` is the cached bytes of `f`. -/
def ReadAs (fs : FS) (f : Name) : Option Bytes → Prop
  | some c => ∃ i, fs.dcache f = some i ∧ (fs.files i).cache = c
  | none => True

/-- Serving with the two files exactly `frames Os` and `frames Rs`, above the floor. -/
def Serving (G : GB) (F : List Bytes × List Bytes) (fs : FS) (Os Rs : List Bytes) : Prop :=
  OOK G Os ∧ ROK G Rs ∧ Quiet fs ∧ Durable fs objF (frames Os) ∧ Durable fs logF (frames Rs) ∧
  F.1 <+: Os ∧ F.2 <+: Rs

/-- What the program knows at each control state. Recovery uses `P`, `Q` (what
the read contents satisfy); serving uses the ghost state `G` and floor `F`. -/
def CtlInv (P Q : List Bytes → Prop) (G : GB) (F : List Bytes × List Bytes) (fs : FS) : Ctl → Prop
  | .bootO => True
  | .bootL co => ReadAs fs objF co
  | .bootD co cl => ReadAs fs objF co ∧ ReadAs fs logF cl
  | .fastRec co cl => ReadOK P Q co cl ∧ Quiet fs ∧ Durable fs objF co ∧ Durable fs logF cl ∧
      valid co = co ∧ valid cl = cl
  | .mkdirS => True
  | .markS => True
  | .syncP => fs.dcache dirtyF ≠ none
  | .readO => fs.dcache dirtyF ≠ none
  | .createO => fs.dcache objF = none ∧ fs.dcache dirtyF ≠ none
  | .readL co => P (readLog co) ∧ fs.dcache dirtyF ≠ none
  | .createL co => P (readLog co) ∧ fs.dcache logF = none ∧ fs.dcache dirtyF ≠ none
  | .mkTmp f co cl => Copying P Q fs f co cl
  | .clearTmp f co cl => Copying P Q fs f co cl ∧ ∃ j, fs.dcache (tmp f) = some j
  | .writeTmp f co cl => Copying P Q fs f co cl ∧ ∃ j, fs.dcache (tmp f) = some j ∧
      (fs.files j).cache = [] ∧ applyOps (fs.files j).pend (fs.files j).dur = []
  | .syncTmp f co cl => Copying P Q fs f co cl ∧ ∃ j, fs.dcache (tmp f) = some j ∧
      (fs.files j).cache = valid (src f co cl) ∧
      applyOps (fs.files j).pend (fs.files j).dur = valid (src f co cl)
  | .renameTmp f co cl => Copying P Q fs f co cl ∧ ∃ j, fs.dcache (tmp f) = some j ∧
      fs.files j = ⟨valid (src f co cl), valid (src f co cl), []⟩
  | .syncDir co cl => ReadOK P Q co cl ∧ Done fs objF (valid co) ∧ Done fs logF (valid cl) ∧
      fs.dcache dirtyF ≠ none
  | .unmark co cl => ReadOK P Q co cl ∧ fs.dpend = [] ∧
      Durable fs objF (valid co) ∧ Durable fs logF (valid cl)
  | .recovered co cl => ReadOK P Q co cl ∧ Quiet fs ∧
      Durable fs objF (valid co) ∧ Durable fs logF (valid cl)
  | .serve lo ll => ∃ Os Rs, Serving G F fs Os Rs ∧ lo = (frames Os).length ∧ ll = (frames Rs).length
  | .begin lo ll _ => ∃ Os Rs, Serving G F fs Os Rs ∧ lo = (frames Os).length ∧ ll = (frames Rs).length
  | .markB lo ll b => ∃ G₀ Os Rs, G = G₀ ++ [(b, false, false)] ∧ Serving G₀ F fs Os Rs ∧
      lo = (frames Os).length ∧ ll = (frames Rs).length
  | .appendO lo ll b => ∃ G₀ Os Rs, G = G₀ ++ [(b, false, false)] ∧ Serving G₀ F fs Os Rs ∧
      lo = (frames Os).length ∧ ll = (frames Rs).length ∧ fs.dcache dirtyF ≠ none
  | .syncO lo ll b => ∃ G₀ Os Rs i, G = G₀ ++ [(b, false, false)] ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ Quiet fs ∧ Durable fs logF (frames Rs) ∧
      fs.ddur objF = some i ∧ fs.dcache objF = some i ∧
      fs.files i = ⟨frames Os, frames Os ++ frames b.objs, [.write (frames Os).length (frames b.objs)]⟩ ∧
      lo = (frames Os).length ∧ ll = (frames Rs).length ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧
      fs.dcache dirtyF ≠ none
  | .appendL lo ll b => ∃ G₀ Os Rs, G = G₀ ++ [(b, false, true)] ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ Quiet fs ∧ Durable fs objF (frames (Os ++ b.objs)) ∧
      Durable fs logF (frames Rs) ∧ lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧
      F.1 <+: Os ∧ F.2 <+: Rs ∧ fs.dcache dirtyF ≠ none
  | .syncL lo ll b => ∃ G₀ Os Rs i, G = G₀ ++ [(b, false, true)] ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ Quiet fs ∧ Durable fs objF (frames (Os ++ b.objs)) ∧
      fs.ddur logF = some i ∧ fs.dcache logF = some i ∧
      fs.files i = ⟨frames Rs, frames Rs ++ frames b.recs, [.write (frames Rs).length (frames b.recs)]⟩ ∧
      lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧
      fs.dcache dirtyF ≠ none
  | .ack lo ll b => ∃ G₀ Os Rs, G = G₀ ++ [(b, false, true)] ∧
      OOK G₀ Os ∧ ROK G₀ Rs ∧ Quiet fs ∧ Durable fs objF (frames (Os ++ b.objs)) ∧
      Durable fs logF (frames (Rs ++ b.recs)) ∧
      lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧
      fs.dcache dirtyF ≠ none
  | .repairTrunc f n lo ll => ∃ G₀ b Os Rs i, OOK G₀ Os ∧ ROK G₀ Rs ∧ Quiet fs ∧
      fs.ddur f = some i ∧ fs.dcache f = some i ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧ fs.dcache dirtyF ≠ none ∧
      ((f = objF ∧ G = G₀ ++ [(b, false, false)] ∧ Durable fs logF (frames Rs) ∧
          n = (frames Os).length ∧ lo = (frames Os).length ∧ ll = (frames Rs).length ∧
          (frames Os).IsPrefix (fs.files i).cache ∧
          (frames Os).IsPrefix (applyOps (fs.files i).pend (fs.files i).dur)) ∨
       (f = logF ∧ G = G₀ ++ [(b, false, true)] ∧ Durable fs objF (frames (Os ++ b.objs)) ∧
          n = (frames Rs).length ∧ lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧
          (frames Rs).IsPrefix (fs.files i).cache ∧
          (frames Rs).IsPrefix (applyOps (fs.files i).pend (fs.files i).dur)))
  | .repairSync f lo ll => ∃ G₀ b Os Rs i, OOK G₀ Os ∧ ROK G₀ Rs ∧ Quiet fs ∧
      fs.ddur f = some i ∧ fs.dcache f = some i ∧ F.1 <+: Os ∧ F.2 <+: Rs ∧ fs.dcache dirtyF ≠ none ∧
      ((f = objF ∧ G = G₀ ++ [(b, false, false)] ∧ Durable fs logF (frames Rs) ∧
          lo = (frames Os).length ∧ ll = (frames Rs).length ∧
          (fs.files i).cache = frames Os ∧ applyOps (fs.files i).pend (fs.files i).dur = frames Os) ∨
       (f = logF ∧ G = G₀ ++ [(b, false, true)] ∧ Durable fs objF (frames (Os ++ b.objs)) ∧
          lo = (frames (Os ++ b.objs)).length ∧ ll = (frames Rs).length ∧
          (fs.files i).cache = frames Rs ∧ applyOps (fs.files i).pend (fs.files i).dur = frames Rs))
  | .unmarkB lo ll => ∃ Os Rs, Serving G F fs Os Rs ∧ lo = (frames Os).length ∧ ll = (frames Rs).length
  | .stop => True

def Good (P Q : List Bytes → Prop) (G : GB) (F : List Bytes × List Bytes) (fs : FS) (c : Ctl) : Prop :=
  CrashOKP P Q fs ∧ GS fs ∧ Root fs c ∧ DirtyInv fs ∧ CtlInv P Q G F fs c

/-! ## Quiet directories -/

theorem applyDOps_quiet {l : List DOp} (h : ∀ o ∈ l, ∀ d n, n ∈ names4 → o.apply d n = d n)
    (d : Dir) {n : Name} (hn : n ∈ names4) : applyDOps l d n = d n := by
  induction l generalizing d with
  | nil => rfl
  | cons o l ih =>
    show applyDOps l (o.apply d) n = d n
    rw [ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    exact h o (List.mem_cons_self ..) d n hn

theorem quiet_dirAt {fs : FS} (hq : Quiet fs) {n : Name} (hn : n ∈ names4) (k : Nat) :
    dirAt fs k n = fs.ddur n :=
  applyDOps_quiet (fun o ho => hq o (List.mem_of_mem_take ho)) _ hn

theorem quiet_nil {fs : FS} (h : fs.dpend = []) : Quiet fs := by
  intro o ho; rw [h] at ho; cases ho

/-! ## Single-world states -/

/-- With the directory durable, the pending directory operations quiet and `f`
naming `i` in both directories, `f` can only read as `i`'s cache or a persist of it. -/
theorem readable_single {fs : FS} {f : Name} {i : Ino} (hr : fs.rdur = true) (hq : Quiet fs)
    (hf : f ∈ names4) (hd : fs.ddur f = some i) (hc : fs.dcache f = some i) {b : Bytes} :
    Readable fs f b ↔ b = (fs.files i).cache ∨ Persist (fs.files i).dur (fs.files i).pend b := by
  constructor
  · intro h
    rcases readable_in hr h with ⟨hn, -⟩ | ⟨i', hi, rfl⟩ | ⟨k, ⟨hn, -⟩ | ⟨i', hi, hpb⟩⟩
    · rw [hc] at hn; cases hn
    · rw [hc] at hi; cases hi; exact Or.inl rfl
    · rw [quiet_dirAt hq hf, hd] at hn; cases hn
    · rw [quiet_dirAt hq hf, hd] at hi; cases hi; exact Or.inr hpb
  · rintro (rfl | hpb)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hc, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, Or.inr ⟨i, by rw [quiet_dirAt hq hf, hd], hpb⟩⟩))

theorem readable_durable {fs : FS} {f : Name} {C : Bytes} (hr : fs.rdur = true) (hq : Quiet fs)
    (hf : f ∈ names4) (h : Durable fs f C) {b : Bytes} (hb : Readable fs f b) : b = C := by
  obtain ⟨i, hd, hc, hfi⟩ := h
  rcases (readable_single hr hq hf hd hc).1 hb with rfl | hpb
  · rw [hfi]
  · rw [hfi] at hpb; exact persist_nil.1 hpb

/-- In a single-world state, every world names `f` by `i`, so no world names
another of the four names by `i`. -/
theorem single_other {fs : FS} {f g : Name} {i : Ino} (hgs : GS fs) (hq : Quiet fs)
    (hd : fs.ddur f = some i) (hc : fs.dcache f = some i) (hf : f ∈ names4) (hg : g ∈ names4)
    (hne : f ≠ g) : ∀ d, World fs d → d g ≠ some i := by
  rintro d (rfl | ⟨k, rfl⟩)
  · exact hgs.inj _ (world_cache fs) f hf g hg hne i hc
  · rw [quiet_dirAt hq hg]
    exact hgs.inj _ (world_at fs 0) f hf g hg hne i (by rw [quiet_dirAt hq hf]; exact hd)

/-! ## Creating a fresh name -/

theorem create_fs_dcache (fs : FS) (m : Name) :
    ({ fs with dcache := (DOp.create m fs.next).apply fs.dcache,
               dpend := fs.dpend ++ [.create m fs.next],
               files := fun j => if j = fs.next then File.empty else fs.files j,
               next := fs.next + 1 } : FS).dcache = (DOp.create m fs.next).apply fs.dcache := rfl

/-- The state after `create m`. -/
def createFS (fs : FS) (m : Name) : FS :=
  { fs with dcache := (DOp.create m fs.next).apply fs.dcache,
            dpend := fs.dpend ++ [.create m fs.next],
            files := fun j => if j = fs.next then File.empty else fs.files j,
            next := fs.next + 1 }

theorem world_create {fs : FS} {m : Name} {d : Dir} (h : World (createFS fs m) d) :
    ∃ d₀, World fs d₀ ∧ (d = d₀ ∨ d = (DOp.create m fs.next).apply d₀) := by
  rcases world_dop (fs := fs) (fs' := createFS fs m) rfl rfl rfl h with rfl | ⟨k, rfl⟩ | rfl
  · exact ⟨_, world_cache fs, Or.inr rfl⟩
  · exact ⟨_, world_at fs k, Or.inl rfl⟩
  · exact ⟨_, world_all fs, Or.inr rfl⟩

theorem gs_create {fs : FS} {m : Name} (h : GS fs) : GS (createFS fs m) := by
  have hlt : ∀ d₀, World fs d₀ → ∀ n i, d₀ n = some i → i ≠ fs.next :=
    fun d₀ hd n i hi => Nat.ne_of_lt (h.bnd d₀ hd n i hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd a ha b hb hab i hai hbi
    obtain ⟨d₀, hd₀, he | he⟩ := world_create hd <;> subst d
    · exact h.inj d₀ hd₀ a ha b hb hab i hai hbi
    · rw [create_apply] at hai hbi
      by_cases ham : a = m
      · rw [if_pos ham] at hai; cases hai
        have hbm : b ≠ m := fun e => hab (ham.trans e.symm)
        rw [if_neg hbm] at hbi; exact hlt d₀ hd₀ b _ hbi rfl
      · rw [if_neg ham] at hai
        by_cases hbm : b = m
        · rw [if_pos hbm] at hbi; cases hbi; exact hlt d₀ hd₀ a _ hai rfl
        · rw [if_neg hbm] at hbi; exact h.inj d₀ hd₀ a ha b hb hab i hai hbi
  · intro d hd n i hi
    show i < fs.next + 1
    obtain ⟨d₀, hd₀, he | he⟩ := world_create hd <;> subst d
    · exact Nat.lt_succ_of_lt (h.bnd d₀ hd₀ n i hi)
    · rw [create_apply] at hi
      split at hi
      · cases hi; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.bnd d₀ hd₀ n i hi)
  · intro g hg j hj d hd n hn hne hdn
    change (DOp.create m fs.next).apply fs.dcache (tmp g) = some j at hj
    rw [create_apply] at hj
    obtain ⟨d₀, hd₀, he | he⟩ := world_create hd <;> subst d
    · split at hj
      · cases hj; exact hlt d₀ hd₀ n _ hdn rfl
      · exact h.tmpOnly g hg j hj d₀ hd₀ n hn hne hdn
    · rw [create_apply] at hdn
      split at hj
      · cases hj
        rename_i htm
        rw [if_neg (fun e => hne (e.trans htm.symm))] at hdn
        exact hlt d₀ hd₀ n _ hdn rfl
      · split at hdn
        · cases hdn; exact hlt _ (world_cache fs) _ _ hj rfl
        · exact h.tmpOnly g hg j hj d₀ hd₀ n hn hne hdn
  · intro g hg j hj
    change (DOp.create m fs.next).apply fs.dcache (tmp g) = some j at hj
    rw [dirAll_dop (fs := fs) (fs' := createFS fs m) rfl rfl, create_apply]
    rw [create_apply] at hj
    split at hj
    · rw [if_pos ‹_›]; exact hj
    · rw [if_neg ‹_›]; exact h.tmpAll g hg j hj

/-- After `create m`, a name reads as before, or it is `m` and reads empty. -/
theorem rdIn_create {fs : FS} {m n : Name} {b : Bytes} (hgs : GS fs)
    (h : RdIn (createFS fs m) n b) : RdIn fs n b ∨ (n = m ∧ b = []) := by
  have hfile : ∀ i, i < fs.next → (createFS fs m).files i = fs.files i := by
    intro i hi; show (if i = fs.next then File.empty else fs.files i) = _; rw [if_neg (Nat.ne_of_lt hi)]
  have hnew : (createFS fs m).files fs.next = File.empty := by
    show (if fs.next = fs.next then File.empty else _) = _; rw [if_pos rfl]
  rcases h with ⟨hn, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, ⟨hn, rfl⟩ | ⟨i, hi, hp⟩⟩
  · by_cases hnm : n = m
    · exact Or.inr ⟨hnm, rfl⟩
    · change (DOp.create m fs.next).apply fs.dcache n = none at hn
      rw [create_apply, if_neg hnm] at hn
      exact Or.inl (Or.inl ⟨hn, rfl⟩)
  · change (DOp.create m fs.next).apply fs.dcache n = some i at hi
    rw [create_apply] at hi
    split at hi
    · cases hi; exact Or.inr ⟨‹_›, by rw [hnew]; rfl⟩
    · exact Or.inl (Or.inr (Or.inl ⟨i, hi, by rw [hfile i (hgs.bnd _ (world_cache fs) n i hi)]⟩))
  · rcases dirAt_snoc fs (.create m fs.next) k with ⟨-, he⟩ | he
    · exact Or.inl (Or.inr (Or.inr ⟨k, Or.inl ⟨by
        have : dirAt (createFS fs m) k = dirAt fs k := he
        rw [← this]; exact hn, rfl⟩⟩))
    · have : dirAt (createFS fs m) k = (DOp.create m fs.next).apply (dirAll fs) := he
      rw [this, create_apply] at hn
      split at hn
      · cases hn
      · exact Or.inl (Or.inr (Or.inr ⟨fs.dpend.length, Or.inl ⟨by
          simp only [dirAt, List.take_length]; exact hn, rfl⟩⟩))
  · rcases dirAt_snoc fs (.create m fs.next) k with ⟨-, he⟩ | he
    · have : dirAt (createFS fs m) k = dirAt fs k := he
      rw [this] at hi
      have hlt := hgs.bnd _ (world_at fs k) n i hi
      rw [hfile i hlt] at hp
      exact Or.inl (Or.inr (Or.inr ⟨k, Or.inr ⟨i, hi, hp⟩⟩))
    · have : dirAt (createFS fs m) k = (DOp.create m fs.next).apply (dirAll fs) := he
      rw [this, create_apply] at hi
      split at hi
      · cases hi; rw [hnew] at hp; exact Or.inr ⟨‹_›, persist_nil.1 hp⟩
      · have hlt := hgs.bnd _ (world_all fs) n i hi
        rw [hfile i hlt] at hp
        exact Or.inl (Or.inr (Or.inr ⟨fs.dpend.length, Or.inr ⟨i, by
          simp only [dirAt, List.take_length]; exact hi, hp⟩⟩))

/-! ## Renaming `f.tmp` over `f` -/

def renameFS (fs : FS) (a m : Name) : FS :=
  { fs with dcache := (DOp.rename a m).apply fs.dcache, dpend := fs.dpend ++ [.rename a m] }

theorem world_rename {fs : FS} {a m : Name} {d : Dir} (h : World (renameFS fs a m) d) :
    ∃ d₀, World fs d₀ ∧ (d = d₀ ∨ d = (DOp.rename a m).apply d₀) := by
  rcases world_dop (fs := fs) (fs' := renameFS fs a m) rfl rfl rfl h with rfl | ⟨k, rfl⟩ | rfl
  · exact ⟨_, world_cache fs, Or.inr rfl⟩
  · exact ⟨_, world_at fs k, Or.inl rfl⟩
  · exact ⟨_, world_all fs, Or.inr rfl⟩

theorem gs_rename {fs : FS} {g : Name} (hg : g = objF ∨ g = logF) (h : GS fs) :
    GS (renameFS fs (tmp g) g) := by
  have hga : g ≠ tmp g := by rcases hg with rfl | rfl <;> decide
  have hgm : g ∈ names4 := by rcases hg with rfl | rfl <;> simp [names4]
  have htm : tmp g ∈ names4 := by rcases hg with rfl | rfl <;> simp [names4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd x hx y hy hxy i hxi hyi
    obtain ⟨d₀, hd₀, he | he⟩ := world_rename hd <;> subst d
    · exact h.inj d₀ hd₀ x hx y hy hxy i hxi hyi
    · cases ha : d₀ (tmp g) with
      | none => rw [rename_apply_none ha] at hxi hyi; exact h.inj d₀ hd₀ x hx y hy hxy i hxi hyi
      | some j =>
        rw [rename_apply_some ha] at hxi hyi
        by_cases hxm : x = g
        · rw [if_pos hxm] at hxi; cases hxi
          rw [if_neg (fun e => hxy (hxm.trans e.symm))] at hyi
          split at hyi
          · cases hyi
          · exact h.inj d₀ hd₀ (tmp g) htm y hy (Ne.symm ‹_›) _ ha hyi
        · rw [if_neg hxm] at hxi
          split at hxi
          · cases hxi
          · by_cases hym : y = g
            · rw [if_pos hym] at hyi; cases hyi
              exact h.inj d₀ hd₀ (tmp g) htm x hx (Ne.symm ‹_›) _ ha hxi
            · rw [if_neg hym] at hyi
              split at hyi
              · cases hyi
              · exact h.inj d₀ hd₀ x hx y hy hxy i hxi hyi
  · intro d hd n i hi
    obtain ⟨d₀, hd₀, he | he⟩ := world_rename hd <;> subst d
    · exact h.bnd d₀ hd₀ n i hi
    · cases ha : d₀ (tmp g) with
      | none => rw [rename_apply_none ha] at hi; exact h.bnd d₀ hd₀ n i hi
      | some j =>
        rw [rename_apply_some ha] at hi
        split at hi
        · cases hi; exact h.bnd d₀ hd₀ _ _ ha
        · split at hi
          · cases hi
          · exact h.bnd d₀ hd₀ n i hi
  · intro g' hg' j hj d hd n hn hne hdn
    change (DOp.rename (tmp g) g).apply fs.dcache (tmp g') = some j at hj
    -- the cached `tmp g'` is unchanged, and `g' ≠ g`
    have hold : fs.dcache (tmp g') = some j ∧ tmp g' ≠ tmp g := by
      cases hc : fs.dcache (tmp g) with
      | none => rw [rename_apply_none hc] at hj; exact ⟨hj, by intro e; rw [e, hc] at hj; cases hj⟩
      | some j' =>
        rw [rename_apply_some hc] at hj
        split at hj
        · rename_i e; rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;> simp_all [tmp] <;> exact absurd e (by decide)
        · split at hj
          · cases hj
          · exact ⟨hj, ‹_›⟩
    obtain ⟨hj', hne'⟩ := hold
    obtain ⟨d₀, hd₀, he | he⟩ := world_rename hd <;> subst d
    · exact h.tmpOnly g' hg' j hj' d₀ hd₀ n hn hne hdn
    · cases ha : d₀ (tmp g) with
      | none => rw [rename_apply_none ha] at hdn; exact h.tmpOnly g' hg' j hj' d₀ hd₀ n hn hne hdn
      | some i =>
        rw [rename_apply_some ha] at hdn
        split at hdn
        · cases hdn
          exact h.tmpOnly g' hg' _ hj' d₀ hd₀ (tmp g) htm (Ne.symm hne') ha
        · split at hdn
          · cases hdn
          · exact h.tmpOnly g' hg' j hj' d₀ hd₀ n hn hne hdn
  · intro g' hg' j hj
    change (DOp.rename (tmp g) g).apply fs.dcache (tmp g') = some j at hj
    rw [dirAll_dop (fs := fs) (fs' := renameFS fs (tmp g) g) rfl rfl]
    have hgg : tmp g' ≠ g := by rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;> decide
    cases hc : fs.dcache (tmp g) with
    | none =>
      rw [rename_apply_none hc] at hj
      have hne : tmp g' ≠ tmp g := by intro e; rw [e, hc] at hj; cases hj
      cases ha : dirAll fs (tmp g) with
      | none => rw [rename_apply_none ha]; exact h.tmpAll g' hg' j hj
      | some i => rw [rename_apply_some ha, if_neg hgg, if_neg hne]; exact h.tmpAll g' hg' j hj
    | some j' =>
      rw [rename_apply_some hc, if_neg hgg] at hj
      split at hj
      · cases hj
      · have hold := h.tmpAll g' hg' j hj
        cases ha : dirAll fs (tmp g) with
        | none => rw [rename_apply_none ha]; exact hold
        | some i => rw [rename_apply_some ha, if_neg hgg, if_neg ‹_›]; exact hold

/-- After renaming `a` (cached and pending as inode `j`, holding exactly `C`)
over `m`: another name reads as before, or it is `m` and reads `C`. -/
theorem rdIn_rename {fs : FS} {a m n : Name} {j : Ino} {C : Bytes}
    (hc : fs.dcache a = some j) (hall : dirAll fs a = some j) (hf : fs.files j = ⟨C, C, []⟩)
    (hna : n ≠ a) {b : Bytes} (h : RdIn (renameFS fs a m) n b) :
    RdIn fs n b ∨ (n = m ∧ b = C) := by
  have hcache : (renameFS fs a m).dcache n = if n = m then some j else fs.dcache n := by
    change (DOp.rename a m).apply fs.dcache n = _
    rw [rename_apply_some hc, if_neg hna]
  have hfiles : (renameFS fs a m).files = fs.files := rfl
  rcases h with ⟨hn, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, ⟨hn, rfl⟩ | ⟨i, hi, hp⟩⟩
  · rw [hcache] at hn
    split at hn
    · cases hn
    · exact Or.inl (Or.inl ⟨hn, rfl⟩)
  · rw [hcache] at hi
    split at hi
    · cases hi; exact Or.inr ⟨‹_›, by rw [hfiles, hf]⟩
    · exact Or.inl (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  · rcases dirAt_snoc fs (.rename a m) k with ⟨-, he⟩ | he
    · exact Or.inl (Or.inr (Or.inr ⟨k, Or.inl ⟨by
        have : dirAt (renameFS fs a m) k = dirAt fs k := he
        rw [← this]; exact hn, rfl⟩⟩))
    · have : dirAt (renameFS fs a m) k = (DOp.rename a m).apply (dirAll fs) := he
      rw [this, rename_apply_some hall, if_neg hna] at hn
      split at hn
      · cases hn
      · exact Or.inl (Or.inr (Or.inr ⟨fs.dpend.length, Or.inl ⟨by
          simp only [dirAt, List.take_length]; exact hn, rfl⟩⟩))
  · rcases dirAt_snoc fs (.rename a m) k with ⟨-, he⟩ | he
    · have : dirAt (renameFS fs a m) k = dirAt fs k := he
      rw [this] at hi
      exact Or.inl (Or.inr (Or.inr ⟨k, Or.inr ⟨i, hi, hp⟩⟩))
    · have : dirAt (renameFS fs a m) k = (DOp.rename a m).apply (dirAll fs) := he
      rw [this, rename_apply_some hall, if_neg hna] at hi
      split at hi
      · cases hi; rw [hfiles, hf] at hp; exact Or.inr ⟨‹_›, persist_nil.1 hp⟩
      · exact Or.inl (Or.inr (Or.inr ⟨fs.dpend.length, Or.inr ⟨i, by
          simp only [dirAt, List.take_length]; exact hi, hp⟩⟩))

/-! ## `fsyncdir` -/

def syncdirFS (fs : FS) : FS := { fs with ddur := applyDOps fs.dpend fs.ddur, dpend := [] }

def syncdirFailFS (fs : FS) (k : Nat) : FS :=
  { fs with ddur := applyDOps (fs.dpend.take k) fs.ddur, dpend := [] }

theorem rdIn_syncdir {fs : FS} {n : Name} {b : Bytes} (h : RdIn (syncdirFS fs) n b) :
    RdIn fs n b := by
  rcases h with h | h | ⟨k, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨fs.dpend.length, ?_⟩)
    have : dirAt (syncdirFS fs) k = dirAt fs fs.dpend.length := fsyncdir_dirAt fs k
    rw [this] at h; exact h

theorem rdIn_syncdirFail {fs : FS} {k₀ : Nat} {n : Name} {b : Bytes}
    (h : RdIn (syncdirFailFS fs k₀) n b) : RdIn fs n b := by
  rcases h with h | h | ⟨k, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨k₀, ?_⟩)
    have : dirAt (syncdirFailFS fs k₀) k = dirAt fs k₀ := fsyncdirFail_dirAt fs k₀ k
    rw [this] at h; exact h

theorem gs_syncdir {fs : FS} (h : GS fs) : GS (syncdirFS fs) := by
  have hw : ∀ d, World (syncdirFS fs) d → World fs d := fun d =>
    world_narrow (fs := fs) (fs' := syncdirFS fs) (Or.inl rfl) (fun k => ⟨fs.dpend.length, fsyncdir_dirAt fs k⟩)
  refine ⟨fun d hd => h.inj d (hw d hd), fun d hd => h.bnd d (hw d hd),
    fun g hg j hj d hd => h.tmpOnly g hg j hj d (hw d hd), fun g hg j hj => ?_⟩
  have : dirAll (syncdirFS fs) = dirAll fs := by simp [dirAll, syncdirFS, applyDOps]
  rw [this]; exact h.tmpAll g hg j hj

theorem gs_syncdirFail {fs : FS} {k₀ : Nat} (h : GS fs)
    (ho : fs.dcache (tmp objF) = none) (hl : fs.dcache (tmp logF) = none) :
    GS (syncdirFailFS fs k₀) := by
  have hw : ∀ d, World (syncdirFailFS fs k₀) d → World fs d := fun d =>
    world_narrow (fs := fs) (fs' := syncdirFailFS fs k₀) (Or.inl rfl) (fun k => ⟨k₀, fsyncdirFail_dirAt fs k₀ k⟩)
  refine ⟨fun d hd => h.inj d (hw d hd), fun d hd => h.bnd d (hw d hd),
    fun g hg j hj d hd => h.tmpOnly g hg j hj d (hw d hd), fun g hg j hj => ?_⟩
  change fs.dcache (tmp g) = some j at hj
  rcases hg with rfl | rfl
  · rw [ho] at hj; cases hj
  · rw [hl] at hj; cases hj

/-! ## The same, for `Readable` (none of these steps touches the store directory) -/

theorem readable_create {fs : FS} {m n : Name} {b : Bytes} (hgs : GS fs)
    (h : Readable (createFS fs m) n b) : Readable fs n b ∨ (n = m ∧ b = []) := by
  rcases h with ⟨h0, rfl⟩ | h
  · exact Or.inl (Or.inl ⟨h0, rfl⟩)
  · rcases rdIn_create hgs h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem readable_rename {fs : FS} {a m n : Name} {j : Ino} {C : Bytes}
    (hc : fs.dcache a = some j) (hall : dirAll fs a = some j) (hf : fs.files j = ⟨C, C, []⟩)
    (hna : n ≠ a) {b : Bytes} (h : Readable (renameFS fs a m) n b) :
    Readable fs n b ∨ (n = m ∧ b = C) := by
  rcases h with ⟨h0, rfl⟩ | h
  · exact Or.inl (Or.inl ⟨h0, rfl⟩)
  · rcases rdIn_rename hc hall hf hna h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem readable_syncdir {fs : FS} {n : Name} {b : Bytes} (h : Readable (syncdirFS fs) n b) :
    Readable fs n b :=
  readable_lift (fs := fs) (fs' := syncdirFS fs) rfl (fun _ h => rdIn_syncdir h) h

theorem readable_syncdirFail {fs : FS} {k₀ : Nat} {n : Name} {b : Bytes}
    (h : Readable (syncdirFailFS fs k₀) n b) : Readable fs n b :=
  readable_lift (fs := fs) (fs' := syncdirFailFS fs k₀) rfl (fun _ h => rdIn_syncdirFail h) h

/-! ## Removing a name (the marker) -/

def unlinkFS (fs : FS) (m : Name) : FS :=
  { fs with dcache := (DOp.unlink m).apply fs.dcache, dpend := fs.dpend ++ [.unlink m] }

theorem unlink_apply (m : Name) (d : Dir) (n : Name) :
    (DOp.unlink m).apply d n = if n = m then none else d n := rfl

theorem world_unlink {fs : FS} {m : Name} {d : Dir} (h : World (unlinkFS fs m) d) :
    ∃ d₀, World fs d₀ ∧ (d = d₀ ∨ d = (DOp.unlink m).apply d₀) := by
  rcases world_dop (fs := fs) (fs' := unlinkFS fs m) rfl rfl rfl h with rfl | ⟨k, rfl⟩ | rfl
  · exact ⟨_, world_cache fs, Or.inr rfl⟩
  · exact ⟨_, world_at fs k, Or.inl rfl⟩
  · exact ⟨_, world_all fs, Or.inr rfl⟩

theorem gs_unlink {fs : FS} {m : Name} (hm : m ∉ names4) (h : GS fs) : GS (unlinkFS fs m) := by
  have hne : ∀ n ∈ names4, n ≠ m := fun n hn e => hm (e ▸ hn)
  have htm : ∀ g, g = objF ∨ g = logF → tmp g ∈ names4 := by
    intro g hg; rcases hg with rfl | rfl <;> simp [names4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd a ha b hb hab i hai hbi
    obtain ⟨d₀, hd₀, he | he⟩ := world_unlink hd <;> subst d
    · exact h.inj d₀ hd₀ a ha b hb hab i hai hbi
    · rw [unlink_apply, if_neg (hne a ha)] at hai; rw [unlink_apply, if_neg (hne b hb)] at hbi
      exact h.inj d₀ hd₀ a ha b hb hab i hai hbi
  · intro d hd n i hi
    obtain ⟨d₀, hd₀, he | he⟩ := world_unlink hd <;> subst d
    · exact h.bnd d₀ hd₀ n i hi
    · rw [unlink_apply] at hi; split at hi
      · cases hi
      · exact h.bnd d₀ hd₀ n i hi
  · intro g hg j hj d hd n hn hne' hdn
    change (DOp.unlink m).apply fs.dcache (tmp g) = some j at hj
    rw [unlink_apply, if_neg (hne _ (htm g hg))] at hj
    obtain ⟨d₀, hd₀, he | he⟩ := world_unlink hd <;> subst d
    · exact h.tmpOnly g hg j hj d₀ hd₀ n hn hne' hdn
    · rw [unlink_apply, if_neg (hne n hn)] at hdn; exact h.tmpOnly g hg j hj d₀ hd₀ n hn hne' hdn
  · intro g hg j hj
    change (DOp.unlink m).apply fs.dcache (tmp g) = some j at hj
    rw [unlink_apply, if_neg (hne _ (htm g hg))] at hj
    rw [dirAll_dop (fs := fs) (fs' := unlinkFS fs m) rfl rfl, unlink_apply, if_neg (hne _ (htm g hg))]
    exact h.tmpAll g hg j hj

theorem readable_unlink {fs : FS} {m n : Name} {b : Bytes} (hnm : n ≠ m)
    (h : Readable (unlinkFS fs m) n b) : Readable fs n b := by
  refine readable_lift (fs := fs) (fs' := unlinkFS fs m) rfl (fun b h => ?_) h
  rcases h with ⟨hn, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, ⟨hn, rfl⟩ | ⟨i, hi, hp⟩⟩
  · change (DOp.unlink m).apply fs.dcache n = none at hn
    rw [unlink_apply, if_neg hnm] at hn; exact Or.inl ⟨hn, rfl⟩
  · change (DOp.unlink m).apply fs.dcache n = some i at hi
    rw [unlink_apply, if_neg hnm] at hi; exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · rcases dirAt_snoc fs (.unlink m) k with ⟨-, he⟩ | he
    · exact Or.inr (Or.inr ⟨k, Or.inl ⟨by
        have : dirAt (unlinkFS fs m) k = dirAt fs k := he
        rw [← this]; exact hn, rfl⟩⟩)
    · have : dirAt (unlinkFS fs m) k = (DOp.unlink m).apply (dirAll fs) := he
      rw [this, unlink_apply, if_neg hnm] at hn
      exact Or.inr (Or.inr ⟨fs.dpend.length, Or.inl ⟨by simp only [dirAt, List.take_length]; exact hn, rfl⟩⟩)
  · rcases dirAt_snoc fs (.unlink m) k with ⟨-, he⟩ | he
    · have : dirAt (unlinkFS fs m) k = dirAt fs k := he
      rw [this] at hi
      exact Or.inr (Or.inr ⟨k, Or.inr ⟨i, hi, hp⟩⟩)
    · have : dirAt (unlinkFS fs m) k = (DOp.unlink m).apply (dirAll fs) := he
      rw [this, unlink_apply, if_neg hnm] at hi
      exact Or.inr (Or.inr ⟨fs.dpend.length, Or.inr ⟨i, by simp only [dirAt, List.take_length]; exact hi, hp⟩⟩)

/-! ## The store directory and the marker -/

theorem dirtyF_not_mem : dirtyF ∉ names4 := by simp [names4, dirtyF, objF, logF, tmp]
theorem objF_ne_dirty : objF ≠ dirtyF := by decide
theorem logF_ne_dirty : logF ≠ dirtyF := by decide
theorem tmp_ne_dirty {g : Name} (hg : g = objF ∨ g = logF) : tmp g ≠ dirtyF := by
  rcases hg with rfl | rfl <;> decide

/-- Outside the boot, the store directory exists and is durable. -/
theorem root_true {fs : FS} {c : Ctl} (h : Root fs c) (hc : ¬ Early c) :
    fs.rcache = true ∧ fs.rdur = true := by
  obtain ⟨-, -, h3, h4⟩ := h
  refine ⟨h3.resolve_right ?_, h4.resolve_right hc⟩
  intro hp; apply hc; cases c <;> simp_all [PreMk, Early]

theorem root_of_true {fs : FS} {c : Ctl} (hc : fs.rcache = true) (hd : fs.rdur = true) : Root fs c :=
  ⟨(fun h => by rw [hc] at h; cases h), fun _ => Or.inl hd, Or.inl hc, Or.inl hd⟩

theorem root_stop {fs : FS} {c : Ctl} (h : Root fs c) : Root fs .stop :=
  ⟨h.1, h.2.1, Or.inr trivial, Or.inr trivial⟩

theorem dirtyInv_present {fs : FS} (h : fs.dcache dirtyF ≠ none) : DirtyInv fs :=
  fun h0 => absurd h0 h

theorem dirtyInv_of {fs : FS} {Co Cl : Bytes} (hr : fs.rdur = true) (hq : Quiet fs)
    (ho : Durable fs objF Co) (hl : Durable fs logF Cl) : DirtyInv fs := by
  intro _ io il hio hil _ _
  obtain ⟨jo, hdo, hco, hfo⟩ := ho
  obtain ⟨jl, hdl, hcl, hfl⟩ := hl
  rw [hco] at hio; cases hio; rw [hcl] at hil; cases hil
  exact ⟨hr, hq, ⟨_, hdo, hco, by rw [hfo]⟩, ⟨_, hdl, hcl, by rw [hfl]⟩⟩

theorem setFile_dcache (fs : FS) (i : Ino) (f : File) : (fs.setFile i f).dcache = fs.dcache := rfl

theorem createFS_dcache_other {fs : FS} {m n : Name} (h : n ≠ m) :
    (createFS fs m).dcache n = fs.dcache n := by
  show (DOp.create m fs.next).apply fs.dcache n = _; rw [create_apply, if_neg h]

theorem renameFS_dcache_other {fs : FS} {a m n : Name} (ha : n ≠ a) (hm : n ≠ m) :
    (renameFS fs a m).dcache n = fs.dcache n := by
  show (DOp.rename a m).apply fs.dcache n = _
  cases h : fs.dcache a with
  | none => rw [rename_apply_none h]
  | some j => rw [rename_apply_some h, if_neg hm, if_neg ha]

theorem quiet_setFile {fs : FS} {i : Ino} {f : File} (h : Quiet fs) : Quiet (fs.setFile i f) := h

theorem quiet_snoc {fs : FS} {o : DOp} (h : Quiet fs) (ho : ∀ d n, n ∈ names4 → o.apply d n = d n) :
    ∀ o' ∈ fs.dpend ++ [o], ∀ d n, n ∈ names4 → o'.apply d n = d n := by
  intro o' h'
  rcases List.mem_append.1 h' with h' | h'
  · exact h o' h'
  · rw [List.mem_singleton.1 h']; exact ho

theorem create_dirty_off (i : Ino) : ∀ d n, n ∈ names4 → (DOp.create dirtyF i).apply d n = d n := by
  intro d n hn; rw [create_apply, if_neg (fun e => dirtyF_not_mem (by rw [← e]; exact hn))]

theorem unlink_dirty_off : ∀ d n, n ∈ names4 → (DOp.unlink dirtyF).apply d n = d n := by
  intro d n hn; rw [unlink_apply, if_neg (fun e => dirtyF_not_mem (by rw [← e]; exact hn))]

theorem durable_createDirty {fs : FS} {f : Name} {C : Bytes} (hgs : GS fs) (hf : f ≠ dirtyF)
    (h : Durable fs f C) : Durable (createFS fs dirtyF) f C := by
  obtain ⟨i, hd, hc, hfi⟩ := h
  refine ⟨i, hd, by rw [createFS_dcache_other hf]; exact hc, ?_⟩
  show (if i = fs.next then File.empty else fs.files i) = _
  rw [if_neg (Nat.ne_of_lt (hgs.bnd _ (world_cache fs) f i hc))]; exact hfi

theorem durable_unlink {fs : FS} {f m : Name} {C : Bytes} (hf : f ≠ m) (h : Durable fs f C) :
    Durable (unlinkFS fs m) f C := by
  obtain ⟨i, hd, hc, hfi⟩ := h
  exact ⟨i, hd, by show (DOp.unlink m).apply fs.dcache f = _; rw [unlink_apply, if_neg hf]; exact hc, hfi⟩

end Mochi.Crash.Proof
