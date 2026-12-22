import Mochi.Remote.LoadedReplay
import Mochi.Impl.Fast.Sha256Dense

namespace Mochi.Foot.ReplayObjects
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- A retry may read two different log prefixes against one immutable
object stream. Validate every object once before scanning either log. -/
structure Reader where
  load : ByteArray → Except String FState

@[noinline] def prepare (ob : ByteArray) : Reader :=
  let (objs, endPos) := readFramesB ob 0
  if endPos == ob.size then
    match Sha256Dense.build objs with
    | none => ⟨fun _ => .error "hash collision in .mochi/objects"⟩
    | some os =>
      let cache := objectHashCache os.objs
      ⟨fun lb => do
        let (rs, ok) := readRecords Codec.bytes lb.toList
        unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
        let some rs := rs | throw "undecodable record in .mochi/log"
        LoadedReplay.replay cache rs { (default : FState) with objs := os }
          (FState.snapsHave_default os) []⟩
  else ⟨fun _ => .error "torn tail in .mochi/objects (run `mochi recover`)"⟩

theorem prepare_eq (ob : ByteArray) :
    (prepare ob).load = LoadedReplay.load ob := by
  funext lb
  simp only [prepare,LoadedReplay.load,Sha256Dense.build_eq,Sha256R.build_eq]
  generalize readFramesB ob 0 = q
  obtain ⟨objs,pos⟩ := q
  cases pos == ob.size <;> cases buildObjectsHash objs <;> rfl

#print axioms prepare_eq
end Mochi.Foot.ReplayObjects
