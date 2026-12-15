import Mochi.Foot.FlatAdvance
import Mochi.Foot.ReplyRead

namespace Mochi.Foot.ReplyTabView
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def view (tab : Option TabI) (R : Rd) (base : Option ChangeId) : ReplyRd.View :=
  ⟨(baseGetRd R base treePath).treeOps.toList,
    fun f => (fileLinesTab tab R base f).map (List.map BA.entL)⟩

theorem view_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (base) :
    view tab R base = ReplyRd.view R base := by
  let v := match base with | none => st.headView | some i => st.changeView i
  have hv : v.env = st.env := by cases base <;> rfl
  have hx : v.texts = st.texts := by cases base <;> rfl
  have hg : baseGetRd R base = v.get := by
    cases base <;> exact baseGetRd_eq hR I _
  have hl : (fun f => (fileLinesTab tab R base f).map (List.map BA.entL)) = v.fileLines := by
    funext f
    rw [fileLinesTab_eq tab I hR ht,hg,fileLinesARd_eq hR v hv hx,← fileLines_A]
  rw [ReplyRd.view_eq hR I]
  change (⟨_,_⟩ : ReplyRd.View) = ReplyRd.ofView v
  rw [show (baseGetRd R base treePath).treeOps.toList = (v.get treePath).treeOps.toList by rw [hg],hl]
  rfl

#print axioms view_eq
end Mochi.Foot.ReplyTabView
