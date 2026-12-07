import Mochi.Impl.Fast.Proof.StoreSimLand

/-!
# Fast views read like the reference views

On a view whose snapshots are the store's own (`FOK`), a file's lines
(`fileLines_eq`, by `flatten_eq`), the checkout (`checkout_eq`) and what
`mochi show` prints (`showView_eq`) are the reference ones of the
abstracted view.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

namespace FState

variable {st : FState} (I : st.Inv)
include I

theorem Inv.fileLines_eq {v : FView} (hv : v.env = st.env) (f : Tree.Inode)
    (hok : st.FOK (fileKey f) (v.get (fileKey f))) :
    v.fileLines f = fileLines (st.absView v) f := by
  obtain ⟨⟨hcan, _⟩, hreg⟩ := hok
  have hex : ExOK st.env (st.exLine (fileKey f)) (v.get (fileKey f)).asLines.ops := I.exOK hreg
  have hfl := flatten_eq hcan hex
  unfold FView.fileLines fileLines
  rw [hv, hfl]
  have : (st.absView v).get (fileKey f) = RC.lines (FL.abs st.env (st.exLine (fileKey f))
      (v.get (fileKey f)).asLines) := rfl
  rw [this]
  simp only [RC.asLines, absView, toList_lookupL, Option.map_map, Function.comp_def]

theorem Inv.checkout_eq {v : FView} (hv : v.env = st.env)
    (hok : ∀ f, st.FOK (fileKey f) (v.get (fileKey f))) : v.checkout = checkout (st.absView v) := by
  have hF : ∀ f, v.fileLines f = fileLines (st.absView v) f := fun f => I.fileLines_eq hv f (hok f)
  have hT : ((st.absView v).get treePath).asTree.ops = (v.get treePath).treeOps.toList := rfl
  unfold FView.checkout checkout
  rw [hT]
  simp only [hF]

theorem Inv.showView_eq {v : FView} (hv : v.env = st.env)
    (hok : ∀ f, st.FOK (fileKey f) (v.get (fileKey f))) (p : Option String) :
    FState.showView v p = Cli.showView (st.absView v) p := by
  have hF : ∀ f, v.fileLines f = fileLines (st.absView v) f := fun f => I.fileLines_eq hv f (hok f)
  have hT : ((st.absView v).get treePath).asTree.ops = (v.get treePath).treeOps.toList := rfl
  unfold FState.showView Cli.showView
  rw [hT]
  simp only [hF]
  rfl

end FState

end Mochi.Impl.Fast
