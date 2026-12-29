import Mochi.Hot.ResolveThin

/-! No reads means no stale witnesses, regardless of the state or dependency
shape. Avoid constructing a writers index or thin store in that case. -/
namespace Mochi.Impl.Agent.ReportNoReads
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

theorem stale_empty (st : FState) (c : Change R) (h : c.reads = []) :
    ResolveThin.stale st c = [] := by
  unfold ResolveThin.stale
  split <;> (try split) <;>
    simp [staleByH, staleIxH, staleIxG, staleByG, ResolveReach.staleMemo, Forge.Thin.thin, h]

def stale (st : FState) (c : Change R) : List (ChangeId × List Path) :=
  if c.reads.isEmpty then [] else ResolveThin.stale st c

theorem stale_eq (st : FState) (c : Change R) :
    stale st c = ResolveThin.stale st c := by
  unfold stale
  split
  · next h => exact (stale_empty st c (List.isEmpty_iff.1 h)).symm
  · rfl

def report (st : FState) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  let M := mainOf st
  if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match ResolveThin.change st cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := stale st c
    let cf := (keys c).filter fun p => !headClean st p
    .ok (st, c, ⟨flagList (!sb.isEmpty) (!cf.isEmpty), sb, cf⟩)

theorem report_eq (st : FState) (cid : ChangeId) :
    report st cid = ResolveThin.report st cid := by
  simp only [report, ResolveThin.report, stale_eq]
  rfl

@[csimp] theorem report_compiler : @ResolveThin.report = @report := by
  funext st cid
  exact (report_eq st cid).symm

end Mochi.Impl.Agent.ReportNoReads
