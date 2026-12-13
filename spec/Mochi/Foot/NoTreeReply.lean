import Mochi.Foot.ReplyRead
import Mochi.Remote.Flat

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- The production forge HTTP guard, using only the mapped root read. -/
def noTreeReplyRd (rt : Http.Route) (req : Req) (R : Rd) : Option ByteArray :=
  match req with
  | .forge q =>
    if Mochi.Forge.Fast.needsTree q && (Mochi.Forge.Repo.files (ReplyRd.src R [])).isNone then
      some (renderB rt (.acts [.err Mochi.Forge.Fast.noTreeMsg]))
    else none
  | _ => none

theorem noTreeReplyRd_eq {R : Rd} {st : FState} (h : R.Agrees st)
    (rt : Http.Route) (req : Req) :
    noTreeReplyRd rt req R =
      Flat.noTreeReply rt req ⟨[], [], .ok st⟩ (Flat.Flat.of st) := by
  have ht : (ReplyRd.src R []).tree = (Mochi.Forge.LogF.srcH st).tree := by
    rw [ReplyRd.src_eq h]
    rfl
  have hf : Mochi.Forge.Repo.files (ReplyRd.src R []) =
      Mochi.Forge.Repo.files (Mochi.Forge.LogF.srcH st) := by
    unfold Mochi.Forge.Repo.files
    rw [ht]
  cases req <;> simp only [noTreeReplyRd, Flat.noTreeReply]
  rw [hf]
  rfl

end Mochi.Foot
