import Mochi.Impl.Fast.LoadB
import Mochi.Impl.Fast.Proof.CliIOF

namespace Mochi.Impl.Fast
open Mochi.Impl Mochi.Impl.Cli
namespace FState

theorem replay_setLog (s : FState) (r : Record Cli.Hash) (lg : List (Record Cli.Hash)) :
    replay {s with log := lg} r =
      (replay s r).map (fun t => {t with log := lg ++ [r]}) := by
  cases r with
  | submit h =>
    simp only [replay,submit_log]
    cases s.objs.getObj cobjC h <;> simp only [Option.bind_none,Option.bind_some]
    · rfl
    · rename_i o
      cases submit o s <;> rfl
  | land i =>
    simp only [replay,land_log]
    cases land i s <;> rfl

/-- Replay without copying the growing log after every record. -/
def replayLinearGo : List (Record Cli.Hash) → FState → List (Record Cli.Hash) → Except String FState
  | [], s, rev => .ok {s with log := rev.reverse}
  | r :: rs, s, rev => do
    let t ← replay {s with log := []} r
    replayLinearGo rs t (r :: rev)

theorem replayLinearGo_eq (rs : List (Record Cli.Hash)) (s : FState) (rev) :
    replayLinearGo rs s rev = rs.foldlM replay {s with log := rev.reverse} := by
  induction rs generalizing s rev with
  | nil => rfl
  | cons r rs ih =>
    simp only [replayLinearGo,List.foldlM_cons]
    rw [replay_setLog s r [],replay_setLog s r rev.reverse]
    cases replay s r <;> simp [Except.map,bind,Except.bind,pure,Except.pure,ih,List.reverse_cons]

def replayLinear (rs : List (Record Cli.Hash)) (s : FState) : Except String FState :=
  replayLinearGo rs s s.log.reverse

theorem replayLinear_eq (rs : List (Record Cli.Hash)) (s : FState) :
    replayLinear rs s = rs.foldlM replay s := by
  rw [replayLinear,replayLinearGo_eq,List.reverse_reverse]

def loadLinear (ob lb : ByteArray) : Except String FState := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {}
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  replayLinear rs { (default : FState) with objs := os }

theorem loadLinear_eq (ob lb : ByteArray) : loadLinear ob lb = loadB ob lb := by
  simp only [loadLinear,loadB,replayLinear_eq]
  rfl

@[csimp] theorem loadB_eq_linear : @loadB = @loadLinear := by
  funext ob lb
  exact (loadLinear_eq ob lb).symm

#print axioms replayLinear_eq
#print axioms loadLinear_eq
#print axioms loadB_eq_linear
end FState
end Mochi.Impl.Fast
