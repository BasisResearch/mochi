import Mochi.Foot.KeyPrefix
import Mochi.Hot.TabI
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def flatFileRd (R : Rd) (i f : Nat) : Option (List Nat) :=
  readFlat R (readSnap R i (fileKey f)).asLines

theorem flatFileRd_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (i f) :
    flatFileRd R i f = flatOf st i f := by
  rw [flatFileRd,readSnap_eq hR I]
  exact readFlat_eq hR I _ (I.snapOK i (fileKey f)).1

@[noinline] def buildFlatTab (R : Rd) (i : Nat) : TabI :=
  let tops := (readSnap R i treePath).treeOps.toList
  let files := match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t
  ⟨i,KeyEnv.buildMap (flatFileRd R i) (files.map (·.1))⟩

theorem buildFlatTab_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (i) :
    buildFlatTab R i = TabI.build st i := by
  have he : flatFileRd R i = flatOf st i := funext (flatFileRd_eq I hR i)
  simp only [buildFlatTab,TabI.build,he,readSnap_eq hR I,livePairs,FState.changeView]
  rfl

def buildFlatPrefix (R : Rd) : Option TabI := R.headIs.map (buildFlatTab R)

theorem buildFlatPrefix_ok {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    TabIFor st (buildFlatPrefix R) := by
  intro t ht
  unfold buildFlatPrefix at ht
  cases hi : R.headIs with
  | none => simp [hi] at ht
  | some i =>
    simp only [hi,Option.map_some,Option.some.injEq] at ht
    subst t
    rw [buildFlatTab_eq I hR]
    exact TabI.build_ok st i

theorem buildFlatPrefix_main {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (t : TabI) (ht : buildFlatPrefix R = some t) : t.c ∈ st.main.toList := by
  unfold buildFlatPrefix at ht
  cases hi : R.headIs with
  | none => simp [hi] at ht
  | some i =>
    simp only [hi,Option.map_some,Option.some.injEq] at ht
    subst t
    exact (I.headIs i (hR.headIs.symm.trans hi)).1

theorem flatPrefix_extend {tab : Option TabI} {st next : FState}
    (h : TabIFor st tab) (hm : ∀ t, tab = some t → t.c ∈ st.main.toList)
    (I : st.Inv) (Inext : next.Inv) {xs ys : List Bytes} (he : st.extend xs ys = .ok next) :
    TabIFor next tab := by
  intro t ht
  exact TabI.OK_extend (h t ht) I Inext he (hm t ht)

namespace Direct
def fileTextsTab (tab : Option TabI) (R : Rd) (i f : Nat) : Option (List ByteArray) :=
  match tab with
  | some t => if t.c == i then
      match t.m[f]? with
      | some ids => ids.mapM R.text
      | none => fileTextsRd R i f
    else fileTextsRd R i f
  | none => fileTextsRd R i f

theorem fileTextsTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (i f) :
    fileTextsTab tab R i f = fileTextsRd R i f := by
  cases tab with
  | none => rfl
  | some t =>
    unfold fileTextsTab
    dsimp only
    split
    · next hi =>
      have hi' : t.c = i := eq_of_beq hi
      cases hm : t.m[f]? with
      | none => rfl
      | some ids =>
        have hf := ht t rfl f ids hm
        rw [hi'] at hf
        change ids.mapM R.text = (flatFileRd R i f).bind (fun ids => ids.mapM R.text)
        rw [flatFileRd_eq I hR,hf]
        rfl
    · rfl
end Direct
#print axioms buildFlatPrefix_ok
#print axioms Direct.fileTextsTab_eq
#print axioms flatPrefix_extend
end Mochi.Foot
