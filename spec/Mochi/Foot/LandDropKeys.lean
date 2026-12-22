import Mochi.Foot.ReplyTabPlan
import Mochi.Foot.DropMeta

/-! For dropped files the relevant history consists of dependency edges,
tree removals, writes and resolution metadata. Use the same target filter and
the same reply, without reloading the text of every historical edit. -/
namespace Mochi.Foot.LandDropKeys
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def own (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) : List (Nat × List ChangeId) :=
  let written := Std.HashSet.ofList c.writes
  let removed := Std.HashSet.ofList (rmInodes c)
  let keys := ReplyRd.writtenKeys cache R fun f => written.contains (fileKey f) || removed.contains f
  DropMeta.onTargets cache R (LandDrops.targets R keys)

theorem own_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    own cache R = LandDrops.own cache R := by
  funext c
  simp only [own,DropMeta.onTargets_eq cache R hc]
  rfl

def land (tab : Option TabI) (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (_h : ∀ R, NativeThin.ExtraThin (extra R)) : List Action × Bool :=
  let post := match NativeThin.report cache A o.id with
    | .error e => failA json e
    | .ok (c,r) => ReplyTabPlan.replyIndexedWith tab cache A inp json ws dir o.id
        (PreviewRd.extraOf (extra A)) dropped false (.ok (default,c,r)) (own cache A)
  LandAppend.attach o on json post

theorem land_eq (cache : KeyCache) (A : Rd) (hc : cache.Valid A)
    (tab o inp json ws dir on dropped extra h) :
    land tab cache A o inp json ws dir on dropped extra h =
      ReplyTabPlan.landCertified tab cache A o inp json ws dir on dropped extra h := by
  simp only [land,own_eq cache A hc]
  rfl

#print axioms land_eq
end Mochi.Foot.LandDropKeys
