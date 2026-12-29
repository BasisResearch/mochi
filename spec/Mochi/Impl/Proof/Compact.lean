import Mochi.Impl.Compact
import Mochi.Lines.Proof.Compact
import Mochi.Impl.CliInv

/-!
# Compaction in the store: proofs (C11)

`HeadEqContentCompact` (`Impl/Compact.lean`) is false
(`head_eq_content_compact_false`, proved): `EStore.submit` accepts any change
with a fresh id, so one change can carry the non-history ops `cexOps` at a
file key, and without a history compaction changes the denotation
(`Lines.Incr.compact_needs_hist`). `head_eq_content_compact_of_hist` is the
statement with the head's ops a history, proved.

For the stores `mochi` builds (`Cli.Built`: from the empty store by snapshots
and merges), every line file's head ops are a history (`BuiltInv.Good.histH`),
so `head_eq_content_compact_built` holds with no extra hypothesis. Line files
live at `fileKey f`; it is stated for those keys.
-/

namespace Mochi.Impl

open Mochi.Lines Mochi.Lines.Incr

/-- `head_eq_content` for a compacted head whose ops are a history. -/
theorem head_eq_content_compact_of_hist {s : EStore} (h : EStore.Run EStore.init s) (k : String)
    (ks : List String) (X : List OpId) (d : Lines.Doc)
    (hh : Hist (s.head.get (k :: ks)).asLines.ops)
    (hX : ∀ x ∈ X, Dead (s.head.get (k :: ks)).asLines.ops x) :
    (G.compact X (s.head.get (k :: ks)).asLines.g).Denotes d ↔
      Store.Graggle.Denotes (s.repo.content (k :: ks)) d := by
  have hi := EStore.head_inv h (k :: ks)
  obtain ⟨hv, he, hk⟩ := id hi
  rw [sim_denotes_iff (compact_sim_of hh hX hv he hk) d, LinesS.LSnap.denotes_iff hi d,
    ← EStore.head_eq_content h]
  rfl

/-- **`head_eq_content` for a compacted head of a store `mochi` built**:
compacting any dead lines of a line file's head keeps what it denotes equal to
the Level A content of the landed set. -/
theorem head_eq_content_compact_built {st : Cli.State} (h : Cli.Built st) (f : Nat) (X : List OpId)
    (d : Lines.Doc) (hX : ∀ x ∈ X, Dead (st.store.head.get (fileKey f)).asLines.ops x) :
    (G.compact X (st.store.head.get (fileKey f)).asLines.g).Denotes d ↔
      Store.Graggle.Denotes (st.store.repo.content (fileKey f)) d := by
  have G : BuiltInv.Good st.store := by
    clear hX
    induction h with
    | empty => exact BuiltInv.good_init
    | snapshot _ hW hs ih => exact BuiltMain.good_snapshotFolded ih hW hs
    | merge _ hl ih => exact BuiltMain.good_merge ih hl
    | mergeHeads _ hm ih => exact BuiltMain.good_mergeHeads ih hm
    | chmods _ hm ih => exact BuiltMain.good_chmods ih hm
  exact head_eq_content_compact_of_hist (Cli.built_run h) "f" [toString f] X d (G.histH f) hX

/-! ## `HeadEqContentCompact` is false

One change carrying `cexOps` at a file key, submitted and landed: the head's
ops are `cexOps`, its graph is `canon cexOps`, compacting the tombstones 10
and 11 denotes `[13]`, and the content denotes nothing
(`Lines.Incr.compact_needs_hist`). -/

section Cex

private def cexKey : Path := ["f", "1"]

private def cexChange : Change R :=
  ⟨1, [], cexOps.map fun o => (⟨cexKey, o⟩ : Edit R), [], ⟨"", ""⟩⟩

private def cexS0 : EStore := { EStore.init with repo := { EStore.init.repo with store := [cexChange] } }

private def cexS : EStore := cexS0.landC cexChange

private theorem cex_run : EStore.Run EStore.init cexS :=
  .step (.submit cexChange rfl) (.step (.land 1 rfl) (.refl _))

private theorem cex_ops : (cexS.head.get cexKey).asLines.ops = cexOps := by decide

private theorem cex_g : (cexS.head.get cexKey).asLines.g = canon cexOps := by decide

theorem head_eq_content_compact_false : ¬ HeadEqContentCompact := by
  intro H
  obtain ⟨hdead, hc, hno⟩ := compact_needs_hist
  have hX : ∀ x ∈ [10, 11], Dead (cexS.head.get ("f" :: ["1"])).asLines.ops x := by
    intro x hx; show Dead (cexS.head.get cexKey).asLines.ops x; rw [cex_ops]; exact hdead x hx
  have h1 := (H cex_run "f" ["1"] [10, 11] [13] hX).1
    (by show (G.compact [10, 11] (cexS.head.get cexKey).asLines.g).Denotes [13]; rw [cex_g]; exact hc)
  have hi := EStore.head_inv cex_run cexKey
  have h2 := (LinesS.LSnap.denotes_iff hi [13]).2
    (by
      have e := EStore.head_eq_content cex_run cexKey
      show Store.Graggle.Denotes (RC.absAt cexKey (cexS.head.get cexKey)) [13]
      rw [e]; exact h1)
  rw [cex_g] at h2
  exact hno _ h2

end Cex

end Mochi.Impl
