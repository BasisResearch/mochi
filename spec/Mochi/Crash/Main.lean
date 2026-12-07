import Mochi.Crash.Proof.Serve

/-!
# T10: the store protocol survives crashes and failed system calls

About the model program `wal` (`Wal.lean`), which every `mochi` process runs
(`Cli.lean`). `t10_stable`: successive recoveries agree.

Statements as committed with the brute-force evidence (they were in
`Wal.lean`); proved here by `crash_adequacy` (`Node.lean`) with the invariant
`Good` (`Proof/Inv.lean`): whatever a recovery after a crash could read is
allowed by a ghost record of the issued batches, and extends a floor (what
the last recovery returned).
-/

namespace Mochi.Crash

open Proof
open Mochi.Impl (frames readLog)

/-- `Good` for a ghost state that projects to the issued batches and a floor
that every recovery so far is below; every recovery so far returned what was
allowed; and recoveries so far extend one another. -/
def T10Inv (c : wal.Ctl) (fs : FS) (h : List Obs) : Prop :=
  (∃ G F, proj G = issued h ∧ GoodT G F fs c ∧
    ∀ pre post o r, h = pre ++ .recovered o r :: post → o <+: F.1 ∧ r <+: F.2) ∧
  (∀ pre post objs recs, h = pre ++ .recovered objs recs :: post → Allowed (issued pre) objs recs) ∧
  (∀ pre mid post o₁ r₁ o₂ r₂, h = pre ++ .recovered o₁ r₁ :: mid ++ .recovered o₂ r₂ :: post →
    o₁ <+: o₂ ∧ r₁ <+: r₂)

/-- Splitting `h ++ [o]` around two positions. -/
theorem snoc_split2 {h pre mid post : List Obs} {o x y : Obs}
    (e : h ++ [o] = pre ++ x :: mid ++ y :: post) :
    (y = o ∧ h = pre ++ x :: mid) ∨ ∃ post', h = pre ++ x :: mid ++ y :: post' := by
  rcases List.eq_nil_or_concat post with rfl | ⟨post', z, rfl⟩
  · have := snoc_inj (l := h) (l' := pre ++ x :: mid) (x := o) (x' := y) (by simpa using e)
    exact Or.inl ⟨this.2.symm, this.1⟩
  · rw [List.concat_eq_append] at e
    have := snoc_inj (l := h) (l' := pre ++ x :: mid ++ y :: post') (x := o) (x' := z) (by simpa using e)
    exact Or.inr ⟨post', this.1⟩

theorem snoc_split {h pre post : List Obs} {o x : Obs} (e : h ++ [o] = pre ++ x :: post) :
    (pre = h ∧ x = o) ∨ ∃ post', h = pre ++ x :: post' := by
  rcases List.eq_nil_or_concat post with rfl | ⟨post', y, rfl⟩
  · obtain ⟨h1, h2⟩ := snoc_inj e.symm; exact Or.inl ⟨h1, h2⟩
  · rw [List.concat_eq_append, show pre ++ x :: (post' ++ [y]) = (pre ++ x :: post') ++ [y] by simp] at e
    exact Or.inr ⟨post', (snoc_inj e).1⟩

theorem t10_call {c : wal.Ctl} {fs fs' : FS} {h : List Obs} {x : Call} {k : Ret → wal.Ctl} {r : Ret}
    (hi : T10Inv c fs h) (hn : wal.next c = .call x k) (hs : Step fs x r fs') : T10Inv (k r) fs' h := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  refine ⟨?_, hall, hst⟩
  change walNext c = .call x k at hn
  cases c with
  | bootO => exact ⟨G, F, hp, good_bootO hg hn hs, hfl⟩
  | bootL => exact ⟨G, F, hp, good_bootL hg hn hs, hfl⟩
  | bootD => exact ⟨G, F, hp, good_bootD hg hn hs, hfl⟩
  | fastRec => cases hn
  | mkdirS => exact ⟨G, F, hp, good_mkdirS hg hn hs, hfl⟩
  | markS => exact ⟨G, F, hp, good_markS hg hn hs, hfl⟩
  | syncP => exact ⟨G, F, hp, good_syncP hg hn hs, hfl⟩
  | unmark => exact ⟨G, F, hp, good_unmark hg hn hs, hfl⟩
  | markB => exact ⟨G, F, hp, good_markB hg hn hs, hfl⟩
  | unmarkB => exact ⟨G, F, hp, good_unmarkB hg hn hs, hfl⟩
  | readO => exact ⟨G, F, hp, good_readO hg hn hs, hfl⟩
  | createO => exact ⟨G, F, hp, good_createO hg hn hs, hfl⟩
  | readL => exact ⟨G, F, hp, good_readL hg hn hs, hfl⟩
  | createL => exact ⟨G, F, hp, good_createL hg hn hs, hfl⟩
  | mkTmp => exact ⟨G, F, hp, good_mkTmp hg hn hs, hfl⟩
  | clearTmp => exact ⟨G, F, hp, good_clearTmp hg hn hs, hfl⟩
  | writeTmp => exact ⟨G, F, hp, good_writeTmp hg hn hs, hfl⟩
  | syncTmp => exact ⟨G, F, hp, good_syncTmp hg hn hs, hfl⟩
  | renameTmp => exact ⟨G, F, hp, good_renameTmp hg hn hs, hfl⟩
  | syncDir => exact ⟨G, F, hp, good_syncDir hg hn hs, hfl⟩
  | appendO => exact ⟨G, F, hp, good_appendO hg hn hs, hfl⟩
  | syncO =>
    obtain ⟨G', hG', hg'⟩ := good_syncO hg hn hs
    exact ⟨G', F, hG'.trans hp, hg', hfl⟩
  | appendL => exact ⟨G, F, hp, good_appendL hg hn hs, hfl⟩
  | syncL => exact ⟨G, F, hp, good_syncL hg hn hs, hfl⟩
  | repairTrunc => exact ⟨G, F, hp, good_repairTrunc hg hn hs, hfl⟩
  | repairSync => exact ⟨G, F, hp, good_repairSync hg hn hs, hfl⟩
  | recovered => cases hn
  | serve => cases hn
  | begin => cases hn
  | ack => cases hn
  | stop => cases hn

theorem t10_recv {c : wal.Ctl} {fs : FS} {h : List Obs} {k : Batch → wal.Ctl} {v : Batch}
    (hi : T10Inv c fs h) (hn : wal.next c = .recv k) : T10Inv (k v) fs h := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  change walNext c = .recv k at hn
  cases c <;> try cases hn
  exact ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩

theorem t10_emit {c : wal.Ctl} {fs : FS} {h : List Obs} {o : Obs} {k : wal.Ctl}
    (hi : T10Inv c fs h) (hn : wal.next c = .emit o k) : T10Inv k fs (h ++ [o]) := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  change walNext c = .emit o k at hn
  -- emissions other than `recovered` keep both accumulators
  have keep : ∀ (x : Obs), (∀ a b, x ≠ .recovered a b) →
      (∀ pre post a b, h ++ [x] = pre ++ .recovered a b :: post → Allowed (issued pre) a b) ∧
      (∀ pre post a b, h ++ [x] = pre ++ .recovered a b :: post → a <+: F.1 ∧ b <+: F.2) ∧
      (∀ pre mid post o₁ r₁ o₂ r₂, h ++ [x] = pre ++ .recovered o₁ r₁ :: mid ++ .recovered o₂ r₂ :: post →
        o₁ <+: o₂ ∧ r₁ <+: r₂) := by
    intro x hx
    refine ⟨fun pre post a b e => ?_, fun pre post a b e => ?_, fun pre mid post o₁ r₁ o₂ r₂ e => ?_⟩
    · rcases snoc_split e with ⟨-, he⟩ | ⟨post', e'⟩
      · exact absurd he.symm (hx a b)
      · exact hall pre post' a b e'
    · rcases snoc_split e with ⟨-, he⟩ | ⟨post', e'⟩
      · exact absurd he.symm (hx a b)
      · exact hfl pre post' a b e'
    · rcases snoc_split2 e with ⟨he, -⟩ | ⟨post', e'⟩
      · exact absurd he.symm (hx o₂ r₂)
      · exact hst pre mid post' o₁ r₁ o₂ r₂ e'
  -- `recovered` (from the fast path or from recovery): the floor rises to what was read
  have hrec : ∀ co cl (G' : GB) (hg' : GoodT G' (readLog co, readLog cl) fs k), proj G' = issued h →
      ReadOK (PO G' F) (PR G' F) co cl → T10Inv k fs (h ++ [.recovered (readLog co) (readLog cl)]) := by
    intro co cl G' hg' hp' hread
    refine ⟨⟨G', (readLog co, readLog cl), by rw [issued_snoc]; exact hp', hg', ?_⟩, ?_, ?_⟩
    · intro pre post a b e
      rcases snoc_split e with ⟨rfl, hx⟩ | ⟨post', e'⟩
      · cases hx; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
      · obtain ⟨h1, h2⟩ := hfl pre post' a b e'
        exact ⟨h1.trans hread.1.2, h2.trans hread.2.2⟩
    · intro pre post objs recs e
      rcases snoc_split e with ⟨rfl, hx⟩ | ⟨post', e'⟩
      · cases hx
        rw [← hp']; exact allowed_of hread.1.1 hread.2.1
      · exact hall pre post' objs recs e'
    · intro pre mid post o₁ r₁ o₂ r₂ e
      rcases snoc_split2 e with ⟨hx, e'⟩ | ⟨post', e'⟩
      · cases hx
        obtain ⟨h1, h2⟩ := hfl pre mid o₁ r₁ e'
        exact ⟨h1.trans hread.1.2, h2.trans hread.2.2⟩
      · exact hst pre mid post' o₁ r₁ o₂ r₂ e'
  cases c <;> try cases hn
  · -- the fast path
    rename_i co cl
    exact hrec co cl G (good_fastRec hg) hp hg.2.2.2.2.1
  · -- recovery
    rename_i co cl
    exact hrec co cl G (good_recovered hg) hp hg.2.2.2.2.1
  · -- begin
    rename_i lo ll b
    obtain ⟨k1, k2, k3⟩ := keep (.begin b) (fun _ _ e => by cases e)
    exact ⟨⟨G ++ [(b, false, false)], F, by rw [issued_snoc, proj_snoc, hp], good_begin hg, k2⟩, k1, k3⟩
  · -- ack
    rename_i lo ll b
    obtain ⟨k1, k2, k3⟩ := keep .ack (fun _ _ e => by cases e)
    obtain ⟨G₀, rfl, hg'⟩ := good_ack hg
    exact ⟨⟨ackLast (G₀ ++ [(b, false, true)]), F, by rw [issued_snoc, proj_ackLast, hp], hg', k2⟩, k1, k3⟩

theorem t10_crash {c : wal.Ctl} {fs fs' : FS} {h : List Obs} (hi : T10Inv c fs h) (hc : Crash fs fs') :
    T10Inv wal.boot fs' h := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  exact ⟨⟨G, F, hp, good_crash hg hc, hfl⟩, hall, hst⟩

theorem t10_init : T10Inv wal.boot FS.empty [] := by
  refine ⟨⟨[], ([], []), rfl, good_init, ?_⟩, ?_, ?_⟩
  · intro pre post o r e; simp at e
  · intro pre post objs recs e; simp at e
  · intro pre mid post o₁ r₁ o₂ r₂ e; simp at e

theorem t10_inv {os : List Obs} {cfg : wal.Ctl × FS} (he : Exec wal (wal.boot, FS.empty) os cfg) :
    T10Inv cfg.1 cfg.2 os := by
  have := crash_adequacy wal T10Inv
    (fun _ _ _ _ _ _ _ hi hn hs => t10_call hi hn hs)
    (fun _ _ _ _ _ hi hn => t10_recv hi hn)
    (fun _ _ _ _ _ hi hn => t10_emit hi hn)
    (fun _ _ _ _ hi hc => t10_crash hi hc) he [] t10_init
  simpa using this

/-- **T10.** Every recovery, after any number of crashes and failed system
calls, recovers what the batches issued before it allow: acknowledged batches
whole, others in part, and no record without its batch's objects. -/
theorem t10 {os : List Obs} {cfg : wal.Ctl × FS} (he : Exec wal (wal.boot, FS.empty) os cfg)
    (pre post : List Obs) (objs recs : List Bytes) (hos : os = pre ++ .recovered objs recs :: post) :
    Allowed (issued pre) objs recs := by
  exact (t10_inv he).2.1 pre post objs recs (by simpa using hos)

/-- **Stability.** A later recovery returns everything an earlier one
returned, objects and records alike, so nothing a client may have seen and
built on is lost. -/
theorem t10_stable {os : List Obs} {cfg : wal.Ctl × FS} (he : Exec wal (wal.boot, FS.empty) os cfg)
    (pre mid post : List Obs) (o₁ r₁ o₂ r₂ : List Bytes)
    (hos : os = pre ++ .recovered o₁ r₁ :: mid ++ .recovered o₂ r₂ :: post) :
    o₁ <+: o₂ ∧ r₁ <+: r₂ :=
  (t10_inv he).2.2 pre mid post o₁ r₁ o₂ r₂ hos

/-! ## Liveness without faults -/

theorem exec_trans {P : Prog Batch Obs} {a b c : P.Ctl × FS} {os os' : List Obs}
    (h₁ : Exec P a os b) (h₂ : Exec P b os' c) : Exec P a (os ++ os') c := by
  induction h₁ with
  | refl => exact h₂
  | call hn hs _ ih => exact .call hn hs (ih h₂)
  | recv hn _ ih => exact .recv hn (ih h₂)
  | emit hn _ ih => exact .emit hn (ih h₂)
  | crash hc _ ih => exact .crash hc (ih h₂)

theorem writeRet_full (d : Bytes) : writeRet d d.length = .wrote d.length := by simp [writeRet]

theorem step_append_full {fs : FS} {f : Name} {i : Ino} {d : Bytes} (h : fs.dcache f = some i) :
    Step fs (.append f d) (.wrote d.length) (fs.setFile i { fs.files i with
      cache := (FOp.write (fs.files i).cache.length (d.take d.length)).apply (fs.files i).cache,
      pend := (fs.files i).pend ++ [.write (fs.files i).cache.length (d.take d.length)] }) :=
  writeRet_full d ▸ Step.append h (Nat.le_refl _)

theorem step_write_full {fs : FS} {f : Name} {i : Ino} {off : Nat} {d : Bytes} (h : fs.dcache f = some i) :
    Step fs (.write f off d) (.wrote d.length) (fs.setFile i { fs.files i with
      cache := (FOp.write off (d.take d.length)).apply (fs.files i).cache,
      pend := (fs.files i).pend ++ [.write off (d.take d.length)] }) :=
  writeRet_full d ▸ Step.write h (Nat.le_refl _)

/-- Read a file, creating it if it is missing. -/
theorem read_live (fs : FS) (f : Name) :
    ∃ c fs', (Step fs (.read f) (.data c) fs' ∨
      ∃ fs₁, Step fs (.read f) .enoent fs₁ ∧ Step fs₁ (.create f) .ok fs' ∧ c = []) ∧
      fs'.dcache f ≠ none ∧ ∀ g, g ≠ f → fs'.dcache g = fs.dcache g := by
  cases hf : fs.dcache f with
  | some i => exact ⟨_, fs, Or.inl (.read hf), by simp [hf], fun _ _ => rfl⟩
  | none =>
    refine ⟨[], createFS fs f, Or.inr ⟨fs, .enoent rfl hf, .create hf, rfl⟩, ?_, ?_⟩
    · show (DOp.create f fs.next).apply fs.dcache f ≠ none; rw [create_apply, if_pos rfl]; simp
    · intro g hg; show (DOp.create f fs.next).apply fs.dcache g = _; rw [create_apply, if_neg hg]

/-- Copy one file's valid frames over it, without faults. -/
theorem copy_live (fs : FS) (f : Name) (co cl : Bytes) (nxt : Ctl)
    (hnxt : (if f = objF then Ctl.mkTmp logF co cl else Ctl.syncDir co cl) = nxt) :
    ∃ fs', Exec wal (Ctl.mkTmp f co cl, fs) [] (nxt, fs') ∧
      fs'.dcache f ≠ none ∧ ∀ g, g ≠ f → g ≠ tmp f → fs'.dcache g = fs.dcache g := by
  subst hnxt
  -- make `f.tmp` exist and be empty, then write, sync, rename
  have hrest : ∀ fs₁ j, fs₁.dcache (tmp f) = some j → (∀ g, g ≠ tmp f → fs₁.dcache g = fs.dcache g) →
      ∃ fs', Exec wal (Ctl.writeTmp f co cl, fs₁) []
        (if f = objF then Ctl.mkTmp logF co cl else Ctl.syncDir co cl, fs') ∧
        fs'.dcache f ≠ none ∧ ∀ g, g ≠ f → g ≠ tmp f → fs'.dcache g = fs.dcache g := by
    intro fs₁ j hj hsame
    let d := valid (if f = objF then co else cl)
    let fs₂ := fs₁.setFile j { fs₁.files j with
      cache := (FOp.write 0 (d.take d.length)).apply (fs₁.files j).cache,
      pend := (fs₁.files j).pend ++ [.write 0 (d.take d.length)] }
    let fs₃ := fs₂.setFile j { fs₂.files j with
      dur := applyOps (fs₂.files j).pend (fs₂.files j).dur, pend := [] }
    refine ⟨renameFS fs₃ (tmp f) f, ?_, ?_, ?_⟩
    · exact .call rfl (step_write_full (d := d) hj)
        (.call rfl (Step.fsync (fs := fs₂) hj) (.call rfl (Step.rename (fs := fs₃) hj) .refl))
    · show (DOp.rename (tmp f) f).apply fs₁.dcache f ≠ none
      rw [rename_apply_some hj, if_pos rfl]; simp
    · intro g hg hgt
      show (DOp.rename (tmp f) f).apply fs₁.dcache g = _
      rw [rename_apply_some hj, if_neg hg, if_neg hgt]; exact hsame g hgt
  cases ht : fs.dcache (tmp f) with
  | none =>
    obtain ⟨fs', he, h1, h2⟩ := hrest (createFS fs (tmp f)) fs.next
      (by show (DOp.create (tmp f) fs.next).apply fs.dcache (tmp f) = _; rw [create_apply, if_pos rfl])
      (fun g hg => by show (DOp.create (tmp f) fs.next).apply fs.dcache g = _; rw [create_apply, if_neg hg])
    exact ⟨fs', .call rfl (Step.create ht) he, h1, h2⟩
  | some j =>
    let fs₁ := fs.setFile j { fs.files j with
      cache := (FOp.trunc 0).apply (fs.files j).cache, pend := (fs.files j).pend ++ [.trunc 0] }
    obtain ⟨fs', he, h1, h2⟩ := hrest fs₁ j ht (fun _ _ => rfl)
    exact ⟨fs', .call rfl (Step.eexist ht) (.call rfl (Step.trunc (n := 0) ht) he), h1, h2⟩

theorem fastOK_data (co cl : Option Bytes) (b : Bytes) : fastOK co cl (.data b) = none := by
  cases co <;> cases cl <;> rfl

/-- The boot's three reads, without faults. -/
theorem boot_live (fs : FS) :
    ∃ co cl, Exec wal (Ctl.bootO, fs) [] (Ctl.bootD co cl, fs) := by
  have hL : ∀ co : Option Bytes, ∃ cl, Exec wal (Ctl.bootL co, fs) [] (Ctl.bootD co cl, fs) := by
    intro co
    cases h : fs.dcache logF with
    | some i => exact ⟨_, .call rfl (Step.read h) .refl⟩
    | none => exact ⟨_, .call rfl (Step.enoent rfl h) .refl⟩
  cases h : fs.dcache objF with
  | some i => obtain ⟨cl, e⟩ := hL _; exact ⟨_, cl, .call rfl (Step.read h) e⟩
  | none => obtain ⟨cl, e⟩ := hL none; exact ⟨_, cl, .call rfl (Step.enoent rfl h) e⟩

/-- The slow path, without faults: from `mkdirS` to `recovered`. -/
theorem slow_live (fs : FS) :
    ∃ objs recs lo ll fs', Exec wal (Ctl.mkdirS, fs) [.recovered objs recs] (Ctl.serve lo ll, fs') := by
  -- mkdir, mark, fsyncparent
  obtain ⟨fs₁, e₁⟩ : ∃ fs₁, Exec wal (Ctl.mkdirS, fs) [] (Ctl.markS, fs₁) := by
    cases h : fs.rcache with
    | false => exact ⟨_, .call rfl (Step.mkdir h) .refl⟩
    | true => exact ⟨_, .call rfl (Step.mkdirExists h) .refl⟩
  obtain ⟨fs₂, e₂⟩ : ∃ fs₂, Exec wal (Ctl.markS, fs₁) [] (Ctl.syncP, fs₂) := by
    cases h : fs₁.dcache dirtyF with
    | none => exact ⟨_, .call rfl (Step.create h) .refl⟩
    | some i => exact ⟨_, .call rfl (Step.eexist h) .refl⟩
  have e₃ : Exec wal (Ctl.syncP, fs₂) [] (Ctl.readO, _) := .call rfl Step.fsyncparent .refl
  -- recovery, as before
  obtain ⟨co, fs₄, ho, -, -⟩ := read_live { fs₂ with rdur := fs₂.rdur || fs₂.rpend, rpend := false } objF
  have e₄ : Exec wal (Ctl.readO, { fs₂ with rdur := fs₂.rdur || fs₂.rpend, rpend := false }) [] (Ctl.readL co, fs₄) := by
    rcases ho with h | ⟨fs₀, h₀, h₁, rfl⟩
    · exact .call rfl h .refl
    · exact .call rfl h₀ (.call rfl h₁ .refl)
  obtain ⟨cl, fs₅, hl, -, -⟩ := read_live fs₄ logF
  have e₅ : Exec wal (Ctl.readL co, fs₄) [] (Ctl.mkTmp objF co cl, fs₅) := by
    rcases hl with h | ⟨fs₀, h₀, h₁, rfl⟩
    · exact .call rfl h .refl
    · exact .call rfl h₀ (.call rfl h₁ .refl)
  obtain ⟨fs₆, e₆, -, -⟩ := copy_live fs₅ objF co cl (Ctl.mkTmp logF co cl) (if_pos rfl)
  obtain ⟨fs₇, e₇, -, -⟩ := copy_live fs₆ logF co cl (Ctl.syncDir co cl) (if_neg (Ne.symm objF_ne_logF))
  have e₈ : Exec wal (Ctl.syncDir co cl, fs₇) [] (Ctl.unmark co cl, syncdirFS fs₇) :=
    .call rfl Step.fsyncdir .refl
  obtain ⟨fs₉, e₉⟩ : ∃ fs₉, Exec wal (Ctl.unmark co cl, syncdirFS fs₇) [.recovered (readLog co) (readLog cl)]
      (Ctl.serve (valid co).length (valid cl).length, fs₉) := by
    cases h : (syncdirFS fs₇).dcache dirtyF with
    | some i => exact ⟨_, .call rfl (Step.unlink h) (.emit rfl .refl)⟩
    | none => exact ⟨_, .call rfl (Step.enoent rfl h) (.emit rfl .refl)⟩
  exact ⟨_, _, _, _, _, exec_trans e₁ (exec_trans e₂ (exec_trans e₃ (exec_trans e₄ (exec_trans e₅
    (exec_trans e₆ (exec_trans e₇ (exec_trans e₈ e₉)))))))⟩

/-- Without faults, recovery finishes from any file system state. -/
theorem recover_live (fs : FS) :
    ∃ objs recs lo ll fs', Exec wal (wal.boot, fs) [.recovered objs recs] (Ctl.serve lo ll, fs') := by
  obtain ⟨co, cl, e₁⟩ := boot_live fs
  have slow : Exec wal (Ctl.bootD co cl, fs) [] (Ctl.mkdirS, fs) →
      ∃ objs recs lo ll fs', Exec wal (wal.boot, fs) [.recovered objs recs] (Ctl.serve lo ll, fs') := by
    intro e₂
    obtain ⟨_, _, _, _, _, e₃⟩ := slow_live fs
    exact ⟨_, _, _, _, _, exec_trans e₁ (exec_trans e₂ e₃)⟩
  cases h : fs.dcache dirtyF with
  | some i =>
    apply slow
    refine .call rfl (Step.read h) ?_
    show Exec wal (match fastOK co cl (.data _) with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.mkdirS, fs) _ _
    rw [fastOK_data]; exact .refl
  | none =>
    cases hf : fastOK co cl .enoent with
    | none =>
      apply slow
      refine .call rfl (Step.enoent rfl h) ?_
      show Exec wal (match fastOK co cl .enoent with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.mkdirS, fs) _ _
      rw [hf]; exact .refl
    | some p =>
      obtain ⟨a, b⟩ := p
      refine ⟨readLog a, readLog b, a.length, b.length, fs, exec_trans e₁ (.call rfl (Step.enoent rfl h) ?_)⟩
      show Exec wal (match fastOK co cl .enoent with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.mkdirS, fs) _ _
      rw [hf]; exact .emit rfl .refl

/-- Without faults, a served batch is acknowledged. -/
theorem serve_live (fs : FS) (lo ll : Nat) (b : Batch)
    (ho : fs.dcache objF ≠ none) (hl : fs.dcache logF ≠ none) :
    ∃ lo' ll' fs', Exec wal (Ctl.serve lo ll, fs) [.begin b, .ack] (Ctl.serve lo' ll', fs') := by
  -- mark the store, keeping both files
  obtain ⟨fs₁, e₁, ho₁, hl₁⟩ : ∃ fs₁, Exec wal (Ctl.markB lo ll b, fs) [] (Ctl.appendO lo ll b, fs₁) ∧
      fs₁.dcache objF = fs.dcache objF ∧ fs₁.dcache logF = fs.dcache logF := by
    cases h : fs.dcache dirtyF with
    | none => exact ⟨_, .call rfl (Step.create h) .refl, createFS_dcache_other objF_ne_dirty,
        createFS_dcache_other logF_ne_dirty⟩
    | some i => exact ⟨_, .call rfl (Step.eexist h) .refl, rfl, rfl⟩
  obtain ⟨io, hio⟩ := Option.ne_none_iff_exists'.1 (ho₁ ▸ ho)
  obtain ⟨il, hil⟩ := Option.ne_none_iff_exists'.1 (hl₁ ▸ hl)
  obtain ⟨fs₂, e₂⟩ : ∃ fs₂, Exec wal (Ctl.appendO lo ll b, fs₁) [.ack]
      (Ctl.unmarkB (lo + (frames b.objs).length) (ll + (frames b.recs).length), fs₂) :=
    ⟨_, .call rfl (step_append_full hio) (.call rfl (Step.fsync hio) (.call rfl (step_append_full hil)
      (.call rfl (Step.fsync hil) (.emit rfl .refl))))⟩
  obtain ⟨fs₃, e₃⟩ : ∃ fs₃, Exec wal (Ctl.unmarkB (lo + (frames b.objs).length) (ll + (frames b.recs).length), fs₂) []
      (Ctl.serve (lo + (frames b.objs).length) (ll + (frames b.recs).length), fs₃) := by
    cases h : fs₂.dcache dirtyF with
    | some i => exact ⟨_, .call rfl (Step.unlink h) .refl⟩
    | none => exact ⟨_, .call rfl (Step.enoent rfl h) .refl⟩
  exact ⟨_, _, _, .recv (v := b) rfl (.emit rfl (exec_trans e₁ (exec_trans e₂ e₃)))⟩

end Mochi.Crash
