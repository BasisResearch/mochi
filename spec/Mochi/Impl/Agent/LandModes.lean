import Mochi.Impl.Agent.CheckoutModes

/-! # C2 over modes: a land carries the workspace's modes into the store

C27-R-spec-family, the land side of what `CheckoutModes.lean` did for the checkout. The
byte-level C2 says a land puts the workspace's edits on main; this says the same of a
file's MODE, which is exactly what a byte-only statement cannot see -- and what
C27-R-land-drops-modes showed, twice, on 1613.

The second theorem is the RENAME case, which is the one that matters most. A renamed
executable lands as a NEW key whose creation kind is a plain file, so the mode the
workspace reports differs from the mode the new state gives it and the op follows. fuzz's
note on that item put it plainly: a fix that only turned a chmod on an existing path into
a mode op would NOT have closed this half, which is why both halves were one item. Here it
is one corollary of the general statement, which is the right relationship -- the rename is
not a special case in the code, it is the general rule applied to a key with no mode yet.

`modeActs_emits` keeps these honest about scope: the op `modeOpsFor_names` names is in what
the COMMAND does, not just in a helper's output. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- **C2 over modes: a landing owes a mode op for every file whose reported mode differs
from what the new state gives it.** The byte-level C2 says a land puts the workspace's
edits on main; this says the same of the file's MODE, which is what C27-R-land-drops-modes
showed a byte-only statement cannot see. -/
theorem modeOpsFor_names (tops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc))
    (files : List (Tree.Inode × List String)) (ms : List (List String × Tree.Kind))
    (f : Tree.Inode) (p : List String) (loc : Tree.Loc)
    (hmem : (f, p) ∈ files) (hloc : t.lookup f = some loc)
    (hne : ((ms.lookup p).getD .file == (TreeK.modeOf tops f).getD .file) = false) :
    (f, loc.1, loc.2, (ms.lookup p).getD .file) ∈ modeOpsFor tops t files ms := by
  unfold modeOpsFor
  refine List.mem_filterMap.2 ⟨(f, p), hmem, ?_⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hloc, Option.map_some]

/-- **The rename case** (`C27-R-land-drops-modes`, fuzz on 1613): a renamed executable
lands as a NEW key, whose creation kind is a plain file, so the mode the workspace reports
differs from the mode the new state gives it and the op follows. This is the half a fix
that only turned a chmod on an existing path into a mode op would NOT have closed. -/
theorem modeOpsFor_rename (tops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc))
    (files : List (Tree.Inode × List String)) (ms : List (List String × Tree.Kind))
    (f : Tree.Inode) (p : List String) (loc : Tree.Loc)
    (hmem : (f, p) ∈ files) (hloc : t.lookup f = some loc)
    (hnew : TreeK.modeOf tops f = none) (hms : ms.lookup p = some .exe) :
    (f, loc.1, loc.2, Tree.Kind.exe) ∈ modeOpsFor tops t files ms := by
  have h := modeOpsFor_names tops t files ms f p loc hmem hloc (by simp [hms, hnew])
  simpa [hms] using h



/-- **And the ops become the landing's own actions.** With the walk's modes reported and
any op owed, the landing's mode step IS what `doChmods` emits -- one more change in the
same batch whose only edits are mode changes. So `modeOpsFor_names` is not a statement
about a helper: the op it names is in what the command does. -/
theorem modeActs_emits (st2 : FState) (inp : Input) (ag it : String)
    (ms : List (List String × Tree.Kind)) (hms : inp.modes = some ms)
    (s : FState) (macts : List Action)
    (hne : (modeOpsFor ((st2.headView.get treePath).treeOps.toList)
      (lenientTree ((st2.headView.get treePath).treeOps.toList))
      (((liveFiles ((st2.headView.get treePath).treeOps.toList)
          (lenientTree ((st2.headView.get treePath).treeOps.toList))).filter
        fun x => !x.2.contains ".mochi")) ms).isEmpty = false)
    (hdo : st2.doChmods (modeOpsFor ((st2.headView.get treePath).treeOps.toList)
        (lenientTree ((st2.headView.get treePath).treeOps.toList))
        (((liveFiles ((st2.headView.get treePath).treeOps.toList)
            (lenientTree ((st2.headView.get treePath).treeOps.toList))).filter
          fun x => !x.2.contains ".mochi")) ms) ag s!"{it} (file modes)" = .ok (s, macts)) :
    modeActs st2 inp ag it = macts := by
  unfold modeActs modeChange
  rw [hms]
  dsimp only
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hdo]


#print axioms modeOpsFor_names
#print axioms modeOpsFor_rename
#print axioms modeActs_emits
end Mochi.Impl.Agent
