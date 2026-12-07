import Mochi.Impl.Fast.Cli
import Mochi.Impl.Fast.LinesRefine
import Mochi.Impl.CliIO

/-!
# Definitions of the fast store's refinement

The expansion of compact changes and snapshots (`base`, `exLine`,
`expandChange`, `absRC`), the simulation relation `SRel` and `absView`,
stated in `Fast/CliRefine.lean` and proved in `Fast/Proof/Store*.lean`.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

namespace FState

def lineIds (st : FState) (c : ChangeId) (p : Path) : List Nat := ((st.lineOps.getD c []).lookup p).getD []

def base (st : FState) (c : ChangeId) : Path → List Nat
  | [] => sortIds ((st.env.anc.getD c {}).toList.flatMap (st.treeIds.getD · []))
  | p => sortIds ((st.env.anc.getD c {}).toList.flatMap (st.lineIds · p))

def exLine (st : FState) (p : Path) (o : COp) : Lines.Op :=
  ⟨o.id, o.raw, st.base o.chg p ++ (st.lineIds o.chg p).take o.pos⟩

def expandChange (st : FState) (o : CObj) : Change R := (o.expand (st.base o.id)).change

def absRC (st : FState) : Path → FRC → RC
  | [], r => .tree ⟨r.treeOps.toList⟩
  | p, r => .lines (FL.abs st.env (st.exLine p) r.asLines)

/-- The reference store a fast store stands for. -/
structure SRel (st : FState) (s : EStore) : Prop where
  store : s.repo.store = st.storeOrder.toList.filterMap fun c => st.changes[c]?.map st.expandChange
  main : s.repo.main = st.main.toList
  head : ∀ p, s.head.get p = st.absRC p (st.head.get p)
  snap : ∀ i p, s.snapAt i p = st.absRC p (st.snapAt i p)

/-- The fast views stand for the reference views. -/
def absView (st : FState) (v : FView) : View := ⟨fun p => st.absRC p (v.get p), v.texts.toList.map BA.entL⟩

end FState
end Mochi.Impl.Fast
