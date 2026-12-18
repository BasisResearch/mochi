import Mochi.Remote.BootArrays
import Mochi.Impl.Fast.ReplayHash
import Mochi.Impl.Fast.SharedJoin
import Mochi.Hot.BootShared

/-! Loaded boot without replaying all flag rows. The record cache, reversed
log accumulator and certified shared-history merges all preserve the original
complete loader, including errors. No loaded-state invariant is assumed. -/

namespace Mochi.Remote.LoadedReplay
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Replay the same record with the existing certified dependency merge. -/
def step (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) : Record Cli.Hash → Except String FState
  | .submit h => FState.replayHashStep cache st (.submit h)
  | .land i => do
    let some next := st.landShared i hs | throw s!"cannot land change {i}"
    pure {next with log := st.log ++ [.land i]}

theorem step_hash (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (r : Record Cli.Hash) :
    step cache st hs r = FState.replayHashStep cache st r := by
  cases r with
  | submit h => rfl
  | land i =>
    simp only [step,FState.replayHashStep,FState.landShared_eq]
    cases FState.land i st <;> rfl

theorem step_eq (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (hc : ∀ h, cache[h]? = st.objs.get h) (r : Record Cli.Hash) :
    step cache st hs r = FState.replay st r :=
  (step_hash cache st hs r).trans (FState.replayHashStep_eq cache st hc r)

theorem step_have (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (r : Record Cli.Hash) {next : FState}
    (h : step cache st hs r = .ok next) : next.SnapsHave := by
  apply replayHashStep_snapsHave cache hs r
  rw [←step_hash cache st hs r]
  exact h

def replay (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (st : FState) → st.SnapsHave →
      List (Record Cli.Hash) → Except String FState
  | [],st,_,rev => .ok {st with log := rev.reverse}
  | r::rs,st,hs,rev =>
    match h : step cache {st with log := []} hs r with
    | .error e => .error e
    | .ok next => replay cache rs next (step_have cache {st with log := []} hs r h) (r::rev)

theorem replay_hash (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (st : FState) (hs : st.SnapsHave)
    (rev : List (Record Cli.Hash)) :
    replay cache rs st hs rev = FState.replayHashGo cache rs st rev := by
  induction rs generalizing st rev with
  | nil => rfl
  | cons r rs ih =>
    simp only [replay,FState.replayHashGo]
    split
    · rename_i e he
      have he' := (step_hash cache {st with log := []} hs r).symm.trans he
      simp only [he',bind,Except.bind]
    · rename_i next hn
      have hn' := (step_hash cache {st with log := []} hs r).symm.trans hn
      simp only [hn',bind,Except.bind]
      exact ih next _ (r::rev)

theorem replay_eq (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (st : FState) (hs : st.SnapsHave)
    (hc : ∀ h, cache[h]? = st.objs.get h) (rev : List (Record Cli.Hash)) :
    replay cache rs st hs rev = rs.foldlM FState.replay {st with log := rev.reverse} := by
  rw [replay_hash,FState.replayHashGo_eq cache rs st rev hc]
  exact FState.replayLinearGo_eq rs st rev

/-- State-only shared replay. Every malformed input retains its old error. -/
def load (ob lb : ByteArray) : Except String FState := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  replay (objectHashCache os.objs) rs { (default : FState) with objs := os }
    (FState.snapsHave_default os) []

theorem load_eq (ob lb : ByteArray) : load ob lb = FState.loadB ob lb := by
  rw [←FState.loadLinear_eq,←FState.loadHash_eq]
  simp only [load,FState.loadHash,FState.replayHash,replay_hash]
  rfl

/-- Same original snapshot, with the shared replay selected explicitly. -/
def snapshot (ob lb : ByteArray) : SnapT :=
  ⟨Thunk.pure ob, .empty, lb, load ob lb⟩

theorem snapshot_eq (ob lb : ByteArray) : snapshot ob lb = SnapT.bootArrays ob lb := by
  simp only [snapshot,SnapT.bootArrays,load_eq]

/-- The recovery machine and malformed/dirty branch are unchanged. -/
def fast (ob lb : ByteArray) : Mochi.Crash.Ret → Option DStateT
  | .enoent =>
    if validB ob && validB lb then
      let S := snapshot ob lb
      some (.pub S (.wal (.serve ob.size lb.size) (some S) none false))
    else none
  | _ => none

theorem fast_eq (ob lb : ByteArray) (dirty : Mochi.Crash.Ret) :
    fast ob lb dirty = fastBootArrays ob lb dirty := by
  cases dirty <;> simp only [fast,fastBootArrays,snapshot_eq]

#print axioms step_eq
#print axioms step_have
#print axioms step_hash
#print axioms replay_hash
#print axioms replay_eq
#print axioms load_eq
#print axioms snapshot_eq
#print axioms fast_eq

end Mochi.Remote.LoadedReplay
