import Mochi.Swap.Live
import Mochi.Swap.Proof.Serve

/-!
# T10 for the swap protocol, on ext4 and on macOS

The statements of `Mochi.Crash.Main` (`t10`, `t10_stable`, `recover_live`,
`serve_live`) for `Mochi.Swap.wal`, on either platform `p`. On macOS a failed
`fsyncparent` may drop the parent's pending operations; nothing here assumes
otherwise.

`recover_live` assumes the parent has finitely many entries (a listing exists);
every state reachable from `FS.empty` has (`pfin_reach`).

Statements committed with the brute-force evidence (`tools/crash_swap_check.py`)
before their proofs; proved by `crash_adequacy` with the invariant `Good`
(`Proof/Ctl.lean`), as in `Mochi.Crash.Main`.
-/

namespace Mochi.Swap

open Mochi.Crash (Bytes Batch Obs Allowed issued objF logF)

open Proof
open Mochi.Crash.Proof (GB proj issued_snoc snoc_inj allowed_of ackLast proj_snoc proj_ackLast)
open Mochi.Impl (readLog frames)

def T10Inv (c : wal.Ctl) (fs : FS) (h : List Obs) : Prop :=
  (∃ G F, proj G = issued h ∧ GoodT G F fs c ∧
    ∀ pre post o r, h = pre ++ .recovered o r :: post → o <+: F.1 ∧ r <+: F.2) ∧
  (∀ pre post objs recs, h = pre ++ .recovered objs recs :: post → Allowed (issued pre) objs recs) ∧
  (∀ pre mid post o₁ r₁ o₂ r₂, h = pre ++ .recovered o₁ r₁ :: mid ++ .recovered o₂ r₂ :: post →
    o₁ <+: o₂ ∧ r₁ <+: r₂)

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

theorem t10_call {p : Plat} {c : wal.Ctl} {fs fs' : FS} {h : List Obs} {x : Call} {k : Ret → wal.Ctl} {r : Ret}
    (hi : T10Inv c fs h) (hn : wal.next c = .call x k) (hs : Step p fs x r fs') : T10Inv (k r) fs' h := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  refine ⟨?_, hall, hst⟩
  change walNext c = .call x k at hn
  cases c with
  | bootO => exact ⟨G, F, hp, good_bootO hg hn hs, hfl⟩
  | bootL => exact ⟨G, F, hp, good_bootL hg hn hs, hfl⟩
  | bootD => exact ⟨G, F, hp, good_bootD hg hn hs, hfl⟩
  | fastRec => cases hn
  | list => exact ⟨G, F, hp, good_list hg hn hs, hfl⟩
  | findS => exact ⟨G, F, hp, good_findS hg hn hs, hfl⟩
  | readGen => exact ⟨G, F, hp, good_readGen hg hn hs, hfl⟩
  | readSO => exact ⟨G, F, hp, good_readSO hg hn hs, hfl⟩
  | readSL => exact ⟨G, F, hp, good_readSL hg hn hs, hfl⟩
  | mkS => exact ⟨G, F, hp, good_mkS hg hn hs, hfl⟩
  | crD => exact ⟨G, F, hp, good_crD hg hn hs, hfl⟩
  | crO => exact ⟨G, F, hp, good_crO hg hn hs, hfl⟩
  | crL => exact ⟨G, F, hp, good_crL hg hn hs, hfl⟩
  | wrO => exact ⟨G, F, hp, good_wrO hg hn hs, hfl⟩
  | syO => exact ⟨G, F, hp, good_syO hg hn hs, hfl⟩
  | wrL => exact ⟨G, F, hp, good_wrL hg hn hs, hfl⟩
  | syL => exact ⟨G, F, hp, good_syL hg hn hs, hfl⟩
  | crC => exact ⟨G, F, hp, good_crC hg hn hs, hfl⟩
  | wrC => exact ⟨G, F, hp, good_wrC hg hn hs, hfl⟩
  | syS => exact ⟨G, F, hp, good_syS hg hn hs, hfl⟩
  | mvM => exact ⟨G, F, hp, good_mvM hg hn hs, hfl⟩
  | mvS => exact ⟨G, F, hp, good_mvS hg hn hs, hfl⟩
  | syP => exact ⟨G, F, hp, good_syP hg hn hs, hfl⟩
  | unD => exact ⟨G, F, hp, good_unD hg hn hs, hfl⟩
  | clean => exact ⟨G, F, hp, good_clean hg hn hs, hfl⟩
  | recovered => cases hn
  | serve => cases hn
  | begin => cases hn
  | markB => exact ⟨G, F, hp, good_markB hg hn hs, hfl⟩
  | appendO => exact ⟨G, F, hp, good_appendO hg hn hs, hfl⟩
  | syncO =>
    obtain ⟨G', hG', hg'⟩ := good_syncO hg hn hs
    exact ⟨G', F, hG'.trans hp, hg', hfl⟩
  | appendL => exact ⟨G, F, hp, good_appendL hg hn hs, hfl⟩
  | syncL => exact ⟨G, F, hp, good_syncL hg hn hs, hfl⟩
  | ack => cases hn
  | repairTrunc => exact ⟨G, F, hp, good_repairTrunc hg hn hs, hfl⟩
  | repairSync => exact ⟨G, F, hp, good_repairSync hg hn hs, hfl⟩
  | unmarkB => exact ⟨G, F, hp, good_unmarkB hg hn hs, hfl⟩
  | stop => cases hn

theorem t10_recv {c : wal.Ctl} {fs : FS} {h : List Obs} {k : Batch → wal.Ctl} {v : Batch}
    (hi : T10Inv c fs h) (hn : wal.next c = .recv k) : T10Inv (k v) fs h := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  change walNext c = .recv k at hn
  cases c with
  | serve lo ll => cases hn; exact ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩
  | clean todo fls co cl =>
    match todo, fls, hn with
    | [], _, hn => cases hn
    | _ :: _, _ :: _, hn => cases hn
    | _ :: _, [], hn => cases hn
  | _ => cases hn

theorem t10_emit {c : wal.Ctl} {fs : FS} {h : List Obs} {o : Obs} {k : wal.Ctl}
    (hi : T10Inv c fs h) (hn : wal.next c = .emit o k) : T10Inv k fs (h ++ [o]) := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  change walNext c = .emit o k at hn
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
  have hrec : ∀ co cl (G' : GB) (hg' : GoodT G' (readLog co, readLog cl) fs k), proj G' = issued h →
      ReadOK (Mochi.Crash.Proof.PO G' F) (Mochi.Crash.Proof.PR G' F) co cl →
      T10Inv k fs (h ++ [.recovered (readLog co) (readLog cl)]) := by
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
  cases c with
  | fastRec co cl =>
    cases hn
    exact hrec co cl G (good_fastRec hg) hp hg.2.2.2.2.1
  | recovered co cl =>
    cases hn
    exact hrec co cl G (good_recovered hg) hp hg.2.2.2.2.1
  | begin lo ll b =>
    cases hn
    obtain ⟨k1, k2, k3⟩ := keep (.begin b) (fun _ _ e => by cases e)
    exact ⟨⟨G ++ [(b, false, false)], F, by rw [issued_snoc, proj_snoc, hp], good_begin hg, k2⟩, k1, k3⟩
  | ack lo ll b =>
    cases hn
    obtain ⟨k1, k2, k3⟩ := keep .ack (fun _ _ e => by cases e)
    obtain ⟨G₀, rfl, hg'⟩ := good_ack hg
    exact ⟨⟨ackLast (G₀ ++ [(b, false, true)]), F, by rw [issued_snoc, proj_ackLast, hp], hg', k2⟩, k1, k3⟩
  | clean todo fls co cl =>
    match todo, fls, hn with
    | [], _, hn => cases hn
    | _ :: _, _ :: _, hn => cases hn
    | _ :: _, [], hn => cases hn
  | _ => cases hn

theorem t10_crash {c : wal.Ctl} {fs fs' : FS} {h : List Obs} (hi : T10Inv c fs h) (hc : Crash fs fs') :
    T10Inv wal.boot fs' h := by
  obtain ⟨⟨G, F, hp, hg, hfl⟩, hall, hst⟩ := hi
  exact ⟨⟨G, F, hp, good_crash hg hc, hfl⟩, hall, hst⟩

theorem t10_init : T10Inv wal.boot FS.empty [] := by
  refine ⟨⟨[], ([], []), rfl, good_init, ?_⟩, ?_, ?_⟩
  · intro pre post o r e; simp at e
  · intro pre post objs recs e; simp at e
  · intro pre mid post o₁ r₁ o₂ r₂ e; simp at e

theorem t10_inv (p : Plat) {os : List Obs} {cfg : wal.Ctl × FS} (he : Exec p wal (wal.boot, FS.empty) os cfg) :
    T10Inv cfg.1 cfg.2 os := by
  have := crash_adequacy p wal T10Inv
    (fun _ _ _ _ _ _ _ hi hn hs => t10_call hi hn hs)
    (fun _ _ _ _ _ hi hn => t10_recv hi hn)
    (fun _ _ _ _ _ hi hn => t10_emit hi hn)
    (fun _ _ _ _ hi hc => t10_crash hi hc) he [] t10_init
  simpa using this

/-- **T10.** Every recovery, after any number of crashes and failed system
calls, on either platform, recovers what the batches issued before it allow. -/
theorem t10 (p : Plat) {os : List Obs} {cfg : wal.Ctl × FS} (he : Exec p wal (wal.boot, FS.empty) os cfg)
    (pre post : List Obs) (objs recs : List Bytes) (hos : os = pre ++ .recovered objs recs :: post) :
    Allowed (issued pre) objs recs :=
  (t10_inv p he).2.1 pre post objs recs (by simpa using hos)

/-- **Stability.** A later recovery returns everything an earlier one returned. -/
theorem t10_stable (p : Plat) {os : List Obs} {cfg : wal.Ctl × FS}
    (he : Exec p wal (wal.boot, FS.empty) os cfg)
    (pre mid post : List Obs) (o₁ r₁ o₂ r₂ : List Bytes)
    (hos : os = pre ++ .recovered o₁ r₁ :: mid ++ .recovered o₂ r₂ :: post) :
    o₁ <+: o₂ ∧ r₁ <+: r₂ :=
  (t10_inv p he).2.2 pre mid post o₁ r₁ o₂ r₂ hos

/-! ## The parent directory stays finite -/

def PFin (pd : PDir) : Prop := ∃ l : List DName, ∀ n, n ∈ l ↔ (pd n).isSome

theorem pfin_apply {pd : PDir} (o : POp) (h : PFin pd) : PFin (o.apply pd) := by
  obtain ⟨l, hl⟩ := h
  cases o with
  | mk n x =>
    refine ⟨n :: l, fun m => ?_⟩
    by_cases hm : m = n <;> simp [POp.apply, hm, hl]
  | mv a b =>
    cases ha : pd a with
    | none => exact ⟨l, fun m => by simp [POp.apply, ha, hl]⟩
    | some x =>
      refine ⟨b :: l.filter (· ≠ a), fun m => ?_⟩
      by_cases hb : m = b
      · subst hb; simp [POp.apply, ha]
      · by_cases hma : m = a
        · subst hma; simp [POp.apply, ha, hb]
        · simp [POp.apply, ha, hb, hma, hl]
  | rm n =>
    refine ⟨l.filter (· ≠ n), fun m => ?_⟩
    by_cases hm : m = n <;> simp [POp.apply, hm, hl]

theorem pfin_applys {pd : PDir} : ∀ (ops : List POp), PFin pd → PFin (applyPOps ops pd) := by
  intro ops
  induction ops generalizing pd with
  | nil => intro h; simpa [applyPOps] using h
  | cons o os ih => intro h; exact ih (pd := o.apply pd) (pfin_apply o h)

theorem pfin_step {p : Plat} {fs fs' : FS} {x : Call} {r : Ret} (h : PFin fs.pcache ∧ PFin fs.pdur)
    (hs : Step p fs x r fs') : PFin fs'.pcache ∧ PFin fs'.pdur := by
  cases hs <;> first
    | exact h
    | exact ⟨h.1, pfin_applys _ h.2⟩
    | exact ⟨pfin_apply (.mk _ _) h.1, h.2⟩
    | exact ⟨pfin_apply (.mv _ _) h.1, h.2⟩
    | exact ⟨pfin_apply (.rm _) h.1, h.2⟩

/-- Every reachable state has a finite parent: `recover_live`'s hypothesis
excludes no reachable state. -/
theorem pfin_reach (p : Plat) {os : List Obs} {cfg : wal.Ctl × FS}
    (he : Exec p wal (wal.boot, FS.empty) os cfg) : PFin cfg.2.pcache := by
  have := crash_adequacy p wal (fun _ fs _ => PFin fs.pcache ∧ PFin fs.pdur)
    (fun _ _ _ _ _ _ _ hi _ hs => pfin_step hi hs)
    (fun _ _ _ _ _ hi _ => hi) (fun _ _ _ _ _ hi _ => hi)
    (fun _ _ _ fs' hi hc => by
      rcases hc with rfl | ⟨⟨k, -, hd⟩, hc, -⟩
      · exact hi
      · have : PFin fs'.pdur := hd ▸ pfin_applys _ hi.2
        exact ⟨hc ▸ this, this⟩)
    he [] ⟨⟨[], by simp [FS.empty]⟩, ⟨[], by simp [FS.empty]⟩⟩
  exact this.1

/-- Recovery can finish from any state with a finite parent. (An `Exec` may
contain crashes and failed calls; the witness in `Live.lean` uses neither.) -/
theorem recover_live (p : Plat) (fs : FS) (hfin : ∃ l : List DName, ∀ n, n ∈ l ↔ (fs.pcache n).isSome) :
    ∃ objs recs lo ll fs', Exec p wal (wal.boot, fs) [.recovered objs recs] (Ctl.serve lo ll, fs') :=
  recover_live' fs hfin

/-- A served batch can be acknowledged. (The witness in `Live.lean` uses no
crash and no failed call.) -/
theorem serve_live (p : Plat) (fs : FS) (lo ll : Nat) (b : Batch)
    (ho : fs.ents .store objF ≠ none) (hl : fs.ents .store logF ≠ none) :
    ∃ lo' ll' fs', Exec p wal (Ctl.serve lo ll, fs) [.begin b, .ack] (Ctl.serve lo' ll', fs') :=
  serve_live' fs lo ll b ho hl

end Mochi.Swap
