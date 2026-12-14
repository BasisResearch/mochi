import Mochi.Foot.FlatPrefix
import Mochi.Foot.ReplyWriters

namespace Mochi.Foot.HeadDocs
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def uncached (R : Rd) (f : Nat) : Option Lines.Doc :=
  ReplyRd.flat R (R.head (fileKey f)).asLines

theorem uncached_eq (R : Rd) (f : Nat) : uncached R f = (ReplyRd.src R []).doc f := rfl

def doc (tab : Option TabI) (R : Rd) (f : Nat) : Option Lines.Doc :=
  match tab with
  | none => uncached R f
  | some t =>
    if R.headIs == some t.c then
      match t.m[f]? with
      | some ids => some ids
      | none => uncached R f
    else uncached R f

theorem doc_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (tab : Option TabI) (H : TabIFor st tab) (f : Nat) : doc tab R f = uncached R f := by
  cases ht : tab with
  | none => rfl
  | some t =>
    simp only [doc,ht]
    split
    · next hh =>
      cases hm : t.m[f]? with
      | none => rfl
      | some ids =>
        have hf := H t ht f ids hm
        have hh' : st.headIs = some t.c := hR.headIs.symm.trans (eq_of_beq hh)
        have he := (I.headIs t.c hh').2 (fileKey f)
        have hg : uncached R f = flatOf st t.c f := by
          simp only [uncached,ReplyRd.flat_eq hR,hR.head,flatOf,he]
        rw [hg]
        exact hf.symm
    · rfl

theorem docs_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (tab : Option TabI) (H : TabIFor st tab) : doc tab R = (ReplyRd.src R []).doc := by
  funext f
  rw [doc_eq hR I tab H,uncached_eq]

end Mochi.Foot.HeadDocs
