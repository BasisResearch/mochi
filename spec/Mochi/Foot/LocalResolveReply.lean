import Mochi.Foot.DeclNativeSkip
import Mochi.Foot.RefreshByteViews
namespace Mochi.Foot.LocalResolveReply
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.NativeThin
set_option maxHeartbeats 2000000

def touches (v : RefreshByteViews.View) (c : Change R) : Bool :=
  let ids := Std.HashSet.ofList (touched c)
  (ReplyRd.livePairs v.toView).any fun (f,p) => Search.isLeanPath p &&
    ((v.lines f).getD []).any (fun x => ids.contains x.1)

theorem touches_eq (v : RefreshByteViews.View) (c : Change R) :
    touches v c = DeclTouched.touches v.toView c := by
  unfold touches DeclTouched.touches
  apply congrArg (fun fn => (ReplyRd.livePairs v.toView).any fn)
  funext x
  obtain ⟨f,p⟩ := x
  cases ho : v.lines f <;>
    simp only [RefreshByteViews.View.toView,ho,Option.map_none,Option.map_some,
      Option.getD_none,Option.getD_some,List.any_nil,List.any_map,Function.comp_def,BA.entL]

def reads (R : Rd) (on : Option ChangeId) (c : Change Mochi.Impl.R)
    (span : List String → List Nat → List Nat) : List (Nat × String) :=
  let v := RefreshByteViews.view R on
  if (touched c).isEmpty then [] else
    if touches v c then NativeThin.declReadsIndexed v.toView c span else []

theorem reads_eq (R : Rd) (on : Option ChangeId) (c : Change Mochi.Impl.R)
    (span : List String → List Nat → List Nat) :
    reads R on c span = NativeThin.declReadsIndexed (ReplyRd.view R on) c span := by
  simp only [reads,touches_eq,RefreshByteViews.view_eq]
  exact DeclNativeSkip.reads_eq (ReplyRd.view R on) c span

@[nospecialize] def replyIndexed (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Mochi.Forge.Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  landingReply R2 inp json ws dir cid extra dropped retry rep with c P =>
    ReplyRd.pastKeys cache R2 c.id,
    reads R2 (some c.id) c (spanWith (LandSpan.spanTab R2 (ReplyRd.view R2 (some c.id)) c P)),
    LandDrops.own cache R2 c

theorem replyIndexed_eq (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    replyIndexed cache R2 inp json ws dir cid extra dropped retry rep =
      NativeThin.replyIndexed cache R2 inp json ws dir cid extra dropped retry rep := by
  unfold replyIndexed NativeThin.replyIndexed
  simp only [reads_eq]
  rfl

def replyDirect (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String)
    (cid : ChangeId) (extra : PreviewRd.ReadExtra) (dropped : List (List String × String))
    (retry : Bool) (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  replyIndexed cache R inp json ws dir cid (PreviewRd.extraOf extra) dropped retry (.ok (default,c,r))

theorem replyDirect_eq (cache R inp json ws dir cid extra dropped retry c r) :
    replyDirect cache R inp json ws dir cid extra dropped retry c r =
      NativeThin.replyDirect cache R inp json ws dir cid extra dropped retry c r := by
  simp only [replyDirect,NativeThin.replyDirect,replyIndexed_eq]

def landCertified (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (_h : ∀ R, NativeThin.ExtraThin (extra R)) : List Action × Bool :=
  let post := match NativeThin.report cache A o.id with
    | .error e => failA json e
    | .ok (c,r) => replyDirect cache A inp json ws dir o.id (extra A) dropped false c r
  LandAppend.attach o on json post

theorem landCertified_eq (cache A o inp json ws dir on dropped extra h) :
    landCertified cache A o inp json ws dir on dropped extra h =
      NativeThin.landCertified cache A o inp json ws dir on dropped extra h := by
  simp only [landCertified,NativeThin.landCertified,replyDirect_eq]
  rfl

#print axioms touches_eq
#print axioms reads_eq
#print axioms replyIndexed_eq
#print axioms landCertified_eq
end Mochi.Foot.LocalResolveReply
