import Mochi.Remote.ReadLane
import Mochi.Remote.DaemonT
import Mochi.Remote.CliRead

/-! The serial read after a committed write uses the advanced generation.

The loaded shell must publish that generation before acknowledging the write.
`ReadLane` licenses reading a pinned bundle outside the commit queue; it does
not license pinning an older bundle after the preceding write has replied.
The IO reference/promise ordering remains shell code, tested by stalling the
flags-cache write in `tools/remote/read_after_land_test.py`.
No planner, daemon transition, response, or durability boundary is changed.
-/
namespace Mochi.Remote.ReadAfterLand

/-- The existing serial specification puts the following read on the state
advanced by the write, including an arbitrary preceding request history. -/
theorem read_after_commit {Q A : Type} (old : Nat → Q → A)
    (advance : Nat → A → Nat) (pre : List Q) (write read : Q) (g : Nat) :
    ReadLane.vals old advance (pre ++ [write, read]) g =
      ReadLane.vals old advance pre g ++
        [old (ReadLane.gen old advance pre g) write,
         old (advance (ReadLane.gen old advance pre g)
           (old (ReadLane.gen old advance pre g) write)) read] := by
  rw [ReadLane.vals_append]
  rfl

/-- The snapshot carried by the old machine's delivery is the snapshot after
the acknowledged plan. The shell publishes this very value before its reply. -/
theorem deliver_after_commit (mk : Nat → ReqB → SnapT → Plan)
    (S : SnapT) (p : Plan) (k : DStateT) :
    dNextT mk (.reply p (S.after p) k) = .deliver p (S.after p) k := rfl

/-- Publishing first changes no pure CLI response: it is the existing
reference renderer on that post-commit snapshot, for every CLI read target. -/
theorem cli_after_commit_eq (S : SnapT) (p : Plan) (t : CliRead.Target) :
    CliRead.reply (S.after p).st t =
      CliRead.replyWith CliRead.reference (S.after p).st t :=
  CliRead.reply_eq _ _

#print axioms read_after_commit
#print axioms deliver_after_commit
#print axioms cli_after_commit_eq
end Mochi.Remote.ReadAfterLand
