import Mochi.Foot.CheckoutNumbered
import Mochi.Foot.FlagReadsSparse

/-! Collect landing read keys before requesting the tree. Native checkout
retains compact tree and bounded text readers, with the original fallbacks. -/
namespace Mochi.Foot.PrepareResolve
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def empty : KeyCache := ⟨{}⟩

theorem empty_valid (R : Rd) : empty.Valid R := by
  intro i m h
  simp [empty] at h

@[noinline] def command (R : Rd) (inp : Input) (cmd : ACmd) : ACmd :=
  FlagReadsSparse.command R inp cmd

theorem command_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (inp : Input) (cmd : ACmd) :
    command R inp cmd = withFlagReadsRd R inp cmd := by
  exact FlagReadsSparse.command_eq R inp cmd

@[noinline] def ws (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (cache : KeyCache)
    (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) : Option (List Action × ByteArray) :=
  Direct.wsNewSaved old tab cache now rt req (LandTextCache.reader tab (LandTreeMemo.reader cache R))

theorem ws_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old tab now rt req) :
    ws old tab cache now rt req R = Direct.wsNewSaved old tab cache now rt req R := by
  simp only [ws,LandTextCache.reader_eq,LandTreeMemo.reader_eq cache hl I hR hc]

#print axioms empty_valid
#print axioms command_eq
#print axioms ws_eq
end Mochi.Foot.PrepareResolve
