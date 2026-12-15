import Mochi.Foot.ForgeRead

/-! Local log uses the existing remote CLI text and forge JSON formats. -/
namespace Mochi.Foot.LocalLog
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def body (json : Bool) (n : Nat) (st : FState) : String :=
  if json then Wire.encode (.changes (LogF.changesF st)) ++ "\n"
  else Mochi.Remote.CliRead.displayLog (CliLoaded.logText n st)

def bodyRd (json : Bool) (n : Nat) (R : Rd) : String :=
  if json then Wire.encode (.changes (RowsRead.rows R)) ++ "\n"
  else Mochi.Remote.CliRead.displayLog (CliReadRd.logText R n)

theorem rows_eq {R : Rd} {st : FState} (h : R.Agrees st) :
    RowsRead.rows R = LogF.changesF st := by
  rw [RowsRead.rows_eq, LogF.changesF_eq]
  exact congrArg Repo.changes (ForgeRead.source_eq h)

theorem bodyRd_eq {R : Rd} {st : FState} (h : R.Agrees st) (json : Bool) (n : Nat) :
    bodyRd json n R = body json n st := by
  cases json <;> simp only [bodyRd, body, Bool.false_eq_true, ite_false, ite_true,
    CliReadRd.logText_eq h, rows_eq h]

theorem text_eq_remote (st : FState) (n : Nat) :
    some (body false n st).toUTF8 = Mochi.Remote.CliRead.body st (.log n) := rfl

theorem json_eq_remote (st : FState) (n : Nat) :
    [say (body true n st)] = LogF.serveR .changes st := rfl

#print axioms bodyRd_eq
#print axioms text_eq_remote
#print axioms json_eq_remote
end Mochi.Foot.LocalLog
