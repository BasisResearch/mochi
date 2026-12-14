import Mochi.Hot.BootRowsFast
import Mochi.Impl.Fast.SharedJoin

/-! Cold flags replay with certified shared-history dependency merges.
All certificates are propositions and disappear from the executable. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

theorem replayHashStep_snapsHave (cache : Std.HashMap Cli.Hash ByteArray)
    {st next : FState} (hs : st.SnapsHave) (r : Record Cli.Hash)
    (h : FState.replayHashStep cache st r = .ok next) : next.SnapsHave := by
  cases r with
  | submit k =>
    unfold FState.replayHashStep at h
    cases ho : cache[k]?.bind cobjB.decode with
    | none => simp [ho] at h
    | some o =>
      simp only [ho] at h
      cases ht : st.submit o with
      | none => simp [ht] at h
      | some t =>
        simp only [ht] at h
        cases h
        have hg := FState.snapsHave_submit hs ht
        exact hg
  | land i =>
    unfold FState.replayHashStep at h
    cases ht : st.land i with
    | none => simp [ht] at h
    | some t =>
      simp only [ht] at h
      cases h
      have hg := FState.snapsHave_land hs ht
      exact hg

theorem bootHashStep_snapsHave (cache : Std.HashMap Cli.Hash ByteArray)
    {p q : Boot} (hs : p.1.SnapsHave) (r : Record Cli.Hash)
    (h : bootHashStep cache p r = .ok q) : q.1.SnapsHave := by
  unfold bootHashStep at h
  cases ht : FState.replayHashStep cache p.1 r with
  | error e => simp [ht, bind, Except.bind] at h
  | ok t =>
    have hg := replayHashStep_snapsHave cache hs r ht
    cases r <;> simp only [ht] at h <;> cases h <;> exact hg

def bootSharedStep (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hs : p.1.SnapsHave) (r : Record Cli.Hash) : Except String Boot := do
  let st ← match r with
    | .submit _ => FState.replayHashStep cache p.1 r
    | .land i => do
      let some next := p.1.landShared i hs | throw s!"cannot land change {i}"
      pure { next with log := p.1.log ++ [r] }
  match r with
  | .land i =>
    let a := p.2.1.catchUp st
    pure (st, a, p.2.2 ++ (rowOf i (lastRowX st a.L (st.main.size - 1))).toArray)
  | .submit _ => pure (st, p.2.1, p.2.2)

theorem bootSharedStep_eq (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hs : p.1.SnapsHave) (r : Record Cli.Hash) :
    bootSharedStep cache p hs r = bootHashStep cache p r := by
  cases r with
  | submit k => rfl
  | land i =>
    simp only [bootSharedStep, bootHashStep, FState.landShared_eq, FState.replayHashStep]
    cases p.1.land i <;> rfl

def bootSharedFold (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave → Except String Boot
  | [], p, _ => .ok p
  | r :: rs, p, hs =>
    match hq : bootSharedStep cache p hs r with
    | .error e => .error e
    | .ok q => bootSharedFold cache rs q
        (bootHashStep_snapsHave cache hs r ((bootSharedStep_eq cache p hs r) ▸ hq))

theorem bootSharedFold_eq (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave) :
    bootSharedFold cache rs p hs = bootHashFold cache rs p := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    simp only [bootSharedFold, bootHashFold]
    split
    · rename_i e he
      rw [bootSharedStep_eq] at he
      simp only [he, bind, Except.bind]
    · rename_i q hq
      rw [bootSharedStep_eq] at hq
      simp only [hq, bind, Except.bind]
      exact ih q _

def loadRowsSharedB (ob lb : ByteArray) : Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootSharedFold (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os)
  pure (st, rows.toList)

theorem loadRowsSharedB_eq (ob lb : ByteArray) :
    loadRowsSharedB ob lb = loadRowsHashB ob lb := by
  simp only [loadRowsSharedB, loadRowsHashB, bootSharedFold_eq]
  rfl

theorem loadRowsSharedB_eq_loadRows (ob lb : ByteArray) :
    loadRowsSharedB ob lb = loadRows ob.toList lb.toList := by
  rw [loadRowsSharedB_eq, loadRowsHashB_eq]

@[csimp] theorem loadRowsHashB_eq_shared : @loadRowsHashB = @loadRowsSharedB := by
  funext ob lb
  exact (loadRowsSharedB_eq ob lb).symm

end Mochi.Impl.Agent
