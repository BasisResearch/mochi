import Mochi.Foot.FullStatusBasis

/-! The absence of a canonical single-side status dictionary is normal on
a conflicted base. Use the exact status planner with a shared reader in a
bounded child. A cap or failed child must never enter this path. -/
namespace Mochi.Foot.ConflictStatus
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (n : Nat) (j : Bool) (ws : String) (inp : InputB) : Plan :=
  actionsPlan (statusKeySidesMasked (EverydayBasis.reader none tab cache R n) j ws inp)

theorem plan_eq {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (D : StoreRd) (hD : D.Agrees st)
    (tab : Option TabI) (cache : KeyCache) (hc : cache.Valid D.reads)
    (n : Nat) (j : Bool) (ws : String) (inp : InputB)
    (S : RdMachine.SnapF) (hr : S.rd = .ok D) (prov rows now) :
    plan tab cache D.reads n j ws inp =
      RdMachine.planKey prov rows now (.agent (.status ws j) inp) S := by
  simp only [plan, EverydayBasis.reader_eq hl I hD.reads none tab cache hc,
    BasisPacket.basisReaderAt_eq hl I hD.reads none cache hc, RdMachine.planKey,
    hr, statusKeyB_eq_masked]

#print axioms plan_eq
end Mochi.Foot.ConflictStatus
