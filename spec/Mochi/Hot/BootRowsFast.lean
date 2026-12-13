import Mochi.Hot.BootRowsB
import Mochi.Impl.Fast.ReplayHash

/-! The cold flags loader reads byte-array frames and shares one exact object
lookup table across the replay. The complete result, including errors and the
loaded state, equals `loadRows` on the same bytes. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- The existing flags step with a shared object lookup table. -/
def bootHashStep (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (r : Record Cli.Hash) : Except String Boot := do
  let st ← FState.replayHashStep cache p.1 r
  match r with
  | .land i =>
    let a := p.2.1.catchUp st
    pure (st, a, p.2.2 ++ (rowOf i (lastRowX st a.L (st.main.size - 1))).toArray)
  | .submit _ => pure (st, p.2.1, p.2.2)

theorem bootHashStep_eq (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hC : ∀ h, cache[h]? = p.1.objs.get h) (r : Record Cli.Hash) :
    bootHashStep cache p r = bootStep p r := by
  simp only [bootHashStep, bootStep, FState.replayHashStep_eq cache p.1 hC r]
  rfl

theorem bootStep_objs {p q : Boot} {r : Record Cli.Hash} (hq : bootStep p r = .ok q) :
    q.1.objs = p.1.objs := by
  have h := bootStep_fst p r
  rw [hq] at h
  change .ok q.1 = FState.replay p.1 r at h
  exact FState.replay_objs h.symm

/-- Replay with the same cache for every record. -/
def bootHashFold (cache : Std.HashMap Cli.Hash ByteArray) :
    List (Record Cli.Hash) → Boot → Except String Boot
  | [], p => .ok p
  | r :: rs, p => do
    let q ← bootHashStep cache p r
    bootHashFold cache rs q

theorem bootHashFold_eq (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot)
    (hC : ∀ h, cache[h]? = p.1.objs.get h) :
    bootHashFold cache rs p = rs.foldlM bootStep p := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    simp only [bootHashFold, List.foldlM_cons, bootHashStep_eq cache p hC r]
    cases hq : bootStep p r with
    | error e => rfl
    | ok q =>
      simp only [bind, Except.bind]
      apply ih
      intro h
      rw [bootStep_objs hq]
      exact hC h

/-- Byte-array framing and exact hash lookups for the cold flags rebuild. -/
def loadRowsHashB (ob lb : ByteArray) : Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootHashFold (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[])
  pure (st, rows.toList)

theorem loadRowsHashB_eq_B (ob lb : ByteArray) : loadRowsHashB ob lb = loadRowsB ob lb := by
  have he (os : FObjs) (rs : List (Record Cli.Hash)) :
      bootHashFold (objectHashCache os.objs) rs
        ({ (default : FState) with objs := os }, {}, #[]) =
      rs.foldlM bootStep ({ (default : FState) with objs := os }, {}, #[]) :=
    bootHashFold_eq _ _ _ (fun h => objectHashCache_get _ h)
  simp only [loadRowsHashB, loadRowsB, buildObjectsHash_eq, he]
  rfl

/-- Exact equality of the entire result, for arbitrary bytes. -/
theorem loadRowsHashB_eq (ob lb : ByteArray) :
    loadRowsHashB ob lb = loadRows ob.toList lb.toList := by
  rw [loadRowsHashB_eq_B, loadRowsB_eq]
end Mochi.Impl.Agent
