import Mochi.Crash.Proof.Recover

/-!
# The boot keeps the invariant

The reads, the fast-path test, `mkdir`, the marker and `fsyncparent`. None of
them touches a file in the store directory.
-/

namespace Mochi.Crash.Proof

open Mochi.Crash
open Mochi.Impl (frames readLog)

theorem preMk_early {c : Ctl} (h : PreMk c) : Early c := by
  cases c <;> simp_all [PreMk, Early]

theorem root_pre {fs : FS} {c c' : Ctl} (h : Root fs c) (hc : PreMk c') : Root fs c' :=
  ⟨h.1, h.2.1, Or.inr hc, Or.inr (preMk_early hc)⟩

theorem fastOK_some {co cl : Option Bytes} {r : Ret} {a b : Bytes} (h : fastOK co cl r = some (a, b)) :
    co = some a ∧ cl = some b ∧ r = .enoent ∧ valid a = a ∧ valid b = b := by
  match co, cl, r, h with
  | some co, some cl, .enoent, h =>
    simp only [fastOK] at h
    split at h
    · rename_i hv; cases h; exact ⟨rfl, rfl, rfl, hv.1, hv.2⟩
    · cases h

variable {P Q : List Bytes → Prop} {G : GB} {F : List Bytes × List Bytes} {fs fs' : FS}
  {x : Call} {k : Ret → Ctl} {r : Ret}

theorem good_bootO (hg : Good P Q G F fs .bootO) (hn : walNext .bootO = .call x k) (hs : Step fs x r fs') :
    Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, -⟩ := hg
  cases hn
  obtain ⟨rfl, hr⟩ := step_read hs
  rcases hr with rfl | ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨hok, hgs, root_pre hrt trivial, hdi, trivial⟩
  · exact ⟨hok, hgs, root_pre hrt trivial, hdi, trivial⟩
  · exact ⟨hok, hgs, root_pre hrt trivial, hdi, i, hi, rfl⟩

theorem good_bootL {co : Option Bytes} (hg : Good P Q G F fs (.bootL co))
    (hn : walNext (.bootL co) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hco⟩ := hg
  cases hn
  obtain ⟨rfl, hr⟩ := step_read hs
  rcases hr with rfl | ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨hok, hgs, root_pre hrt trivial, hdi, hco, trivial⟩
  · exact ⟨hok, hgs, root_pre hrt trivial, hdi, hco, trivial⟩
  · exact ⟨hok, hgs, root_pre hrt trivial, hdi, hco, i, hi, rfl⟩

/-- The fast path is taken only when the store is clean. -/
theorem good_bootD {co cl : Option Bytes} (hg : Good P Q G F fs (.bootD co cl))
    (hn : walNext (.bootD co cl) = .call x k) (hs : Step fs x r fs') : Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hco, hcl⟩ := hg
  cases hn
  obtain ⟨rfl, hr⟩ := step_read hs
  show Good P Q G F fs' (match fastOK co cl r with | some (co, cl) => .fastRec co cl | none => .mkdirS)
  cases hf : fastOK co cl r with
  | none => exact ⟨hok, hgs, root_pre hrt trivial, hdi, trivial⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨rfl, rfl, rfl, hva, hvb⟩ := fastOK_some hf
    rcases hr with h | ⟨hnone, -⟩ | ⟨_, -, h⟩ <;> try cases h
    obtain ⟨io, hio, rfl⟩ := hco
    obtain ⟨il, hil, rfl⟩ := hcl
    obtain ⟨hrd, hq, hDO, hDL⟩ := hdi hnone io il hio hil hva hvb
    have hrc : fs'.rcache = true := by
      cases h : fs'.rcache
      · have := hrt.1 h _ (world_cache fs') objF; rw [hio] at this; cases this
      · rfl
    exact ⟨hok, hgs, root_of_true hrc hrd, hdi,
      ⟨hok.1 _ (Or.inr (Or.inr (Or.inl ⟨io, hio, rfl⟩))), hok.2 _ (Or.inr (Or.inr (Or.inl ⟨il, hil, rfl⟩)))⟩,
      hq, hDO, hDL, hva, hvb⟩

theorem good_mkdirS (hg : Good P Q G F fs .mkdirS) (hn : walNext .mkdirS = .call x k) (hs : Step fs x r fs') :
    Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, -⟩ := hg
  cases hn
  rcases step_mkdir hs with ⟨rfl, ⟨rfl, hrc⟩ | rfl⟩ | ⟨hrc, rfl, rfl⟩
  · exact ⟨hok, hgs, ⟨hrt.1, hrt.2.1, Or.inl hrc, Or.inr trivial⟩, hdi, trivial⟩
  · exact good_stop hok hgs hrt hdi
  · have hemp := hrt.1 hrc
    refine ⟨⟨fun b hb => hok.1 b hb, fun b hb => hok.2 b hb⟩, ⟨hgs.inj, hgs.bnd, hgs.tmpOnly, hgs.tmpAll⟩,
      ⟨(fun h => by cases h), fun _ => Or.inr rfl, Or.inl rfl, Or.inr trivial⟩, ?_, trivial⟩
    intro _ io _ hio
    have := hemp _ (world_cache fs) objF; rw [show fs.dcache objF = some io from hio] at this; cases this

theorem good_markS (hg : Good P Q G F fs .markS) (hn : walNext .markS = .call x k) (hs : Step fs x r fs') :
    Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, -⟩ := hg
  have hrc : fs.rcache = true := hrt.2.2.1.resolve_right (by simp [PreMk])
  cases hn
  rcases step_create hs with ⟨rfl, rfl | ⟨hex, rfl⟩⟩ | ⟨-, rfl, rfl⟩
  · exact good_stop hok hgs hrt hdi
  · exact ⟨hok, hgs, ⟨hrt.1, hrt.2.1, Or.inl hrc, Or.inr trivial⟩, dirtyInv_present hex, hex⟩
  · have hdy : (createFS fs dirtyF).dcache dirtyF ≠ none := by
      show (DOp.create dirtyF fs.next).apply fs.dcache dirtyF ≠ none
      rw [create_apply, if_pos rfl]; simp
    refine ⟨crashOK_narrow hok fun n b hn' hr => ?_, gs_create hgs,
      ⟨(fun h => by change fs.rcache = false at h; rw [hrc] at h; cases h),
        hrt.2.1, Or.inl hrc, Or.inr trivial⟩, dirtyInv_present hdy, hdy⟩
    rcases readable_create hgs hr with h | ⟨rfl, -⟩
    · exact h
    · exfalso; rcases hn' with h | h <;> revert h <;> decide

theorem good_syncP (hg : Good P Q G F fs .syncP) (hn : walNext .syncP = .call x k) (hs : Step fs x r fs') :
    Good P Q G F fs' (k r) := by
  obtain ⟨hok, hgs, hrt, hdi, hdy⟩ := hg
  have hrc : fs.rcache = true := hrt.2.2.1.resolve_right (by simp [PreMk])
  have hdp : (fs.rdur || fs.rpend) = true := by
    rcases hrt.2.1 hrc with h | h <;> simp [h]
  cases hn
  have hok' : CrashOKP P Q { fs with rdur := fs.rdur || fs.rpend, rpend := false } :=
    crashOK_narrow hok fun n b _ hb => by
      rcases hb with ⟨h0, rfl⟩ | hb
      · exact absurd h0 (by simp [hdp])
      · exact Or.inr hb
  have hgs' : GS { fs with rdur := fs.rdur || fs.rpend, rpend := false } :=
    ⟨hgs.inj, hgs.bnd, hgs.tmpOnly, hgs.tmpAll⟩
  rcases step_fsyncparent hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨hok', hgs', root_of_true hrc hdp, dirtyInv_present hdy, hdy⟩
  · exact good_stop hok hgs hrt hdi
  · exact good_stop hok' hgs' (root_of_true (c := .stop) hrc hdp) (dirtyInv_present hdy)

end Mochi.Crash.Proof
