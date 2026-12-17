import Mochi.Foot.MergedWire
import Mochi.Foot.TreeQueryDenseLines

/-! Reuse the existing exact historical-query reader for a merged checkout.
The raw mapped reader's historical snapshots decode every writer at each key;
the compact query reader uses the already prepared key metadata and columns.
Only the multi-head view route uses this wrapper. -/
namespace Mochi.Foot.MergedCached
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def ws (cache : KeyCache) (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) :
    Option (List Action × ByteArray) :=
  MergedWire.ws now rt req (SnapshotJoinMemo.reader cache R)

theorem ws_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (now rt req) :
    ws cache now rt req R = MergedWire.ws now rt req R := by
  unfold ws
  rw [SnapshotJoinMemo.reader_eq cache hl I hR hc]

theorem ws_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R)
    {now : Nat} {rt : Http.Route} {req : Req} {srv : List Action} {bytes : ByteArray}
    (h : ws cache now rt req R = some (srv,bytes)) :
    let p := planOn now req ⟨ob.toList,lb.toList,.ok st⟩
    p.batch = none ∧ p.server = srv ∧ renderB rt p.reply = bytes := by
  rw [ws_eq hl I hR cache hc] at h
  exact MergedWire.ws_sound hl I hR h

#print axioms ws_eq
#print axioms ws_sound
end Mochi.Foot.MergedCached
