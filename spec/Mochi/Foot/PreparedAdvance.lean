import Mochi.Foot.UFlatRetry
import Mochi.Foot.SnapshotJoinMemo

/-! Carry the already constructed preview into the unchanged flat-table
advance, rather than constructing that reader and its roots a second time. -/
namespace Mochi.Foot.PreparedAdvance
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def after (tab : Option TabI) (cache : KeyCache) (before next : Rd) : Option TabI :=
  advanceFlatParent cache next (UFlatRetry.kept tab before)

theorem after_eq (tab : Option TabI) (cache : KeyCache) (R : Rd) (o : CObj) :
    after tab (cache.add o) R (PreviewRd.result R o) = UFlatRetry.advance tab cache R o := rfl

def afterFast (tab : Option TabI) (cache : KeyCache) (before next : Rd) : Option TabI :=
  advanceFlatParentRaw cache (SnapshotJoinMemo.reader cache next) (UFlatRetry.kept tab before)

theorem afterFast_eq {N : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hN : N.Agrees st)
    (cache : KeyCache) (hc : cache.Valid N) (tab : Option TabI) (before : Rd)
    (ht : TabIFor st (UFlatRetry.kept tab before)) :
    afterFast tab cache before N = after tab cache before N := by
  unfold afterFast after
  rw [SnapshotJoinMemo.reader_eq cache hl I hN hc,
    advanceFlatParentRaw_eq hl I hN cache hc _ ht,
    advanceFlatParent_eq hl I hN cache hc _ ht,advanceFlatKeys_eq hl I hN cache hc]

#print axioms afterFast_eq

#print axioms after_eq
end Mochi.Foot.PreparedAdvance
