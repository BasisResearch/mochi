import Mochi.Foot.LandView
import Mochi.Impl.Fast.Proof.StoreStable

/-!
# C27-S4-P4: the land planner on a footprint

The task, its statement and its test are on the board (`coord/tasks.json`, C27-S4-P4).
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Membership on main, without materializing the loaded state's set. -/
def Rd.onMain (R : Rd) (i : ChangeId) : Bool := R.main.toList.contains i

theorem Rd.onMain_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (i : ChangeId) : R.onMain i = st.mainSet.contains i := by
  apply Bool.eq_iff_iff.mpr
  simpa only [Rd.onMain, hR.main, List.contains_iff_mem] using (I.mainSet i).symm

/-- `Rd.snap` is specified only on main. The loaded reader returns an empty
snapshot at every other change id, including stored, unlanded changes. -/
def Rd.snapAny (R : Rd) (i : ChangeId) (p : Path) : FRC :=
  if R.onMain i then R.snap i p else FRC.empty p

theorem Rd.snapAny_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (i : ChangeId) (p : Path) : R.snapAny i p = st.snapAt i p := by
  by_cases hi : i ∈ st.main.toList
  · simpa [Rd.snapAny, Rd.onMain, hR.main, hi] using hR.snap i hi p
  · have hn : st.snaps.contains i = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hi (I.snapKeys i h)
    simpa [Rd.snapAny, Rd.onMain, hR.main, hi] using (FState.snapAt_none hn p).symm

theorem Rd.viewFiles_any_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (i : ChangeId) :
    viewFilesR R.op R.text (R.snapAny i) = viewFilesB (st.changeView i) := by
  have ho : R.op = fun x => st.env.ops[x]? := funext hR.op
  have ht : R.text = fun x => st.texts[x]? := funext hR.text
  have hg : R.snapAny i = st.snapAt i := funext (Rd.snapAny_eq I hR i)
  rw [ho, ht, hg]
  exact viewFilesR_eq (st.changeView i)

def Rd.deps (R : Rd) (i : ChangeId) : List ChangeId :=
  ((R.obj i).map (·.deps)).getD []

theorem Rd.deps_eq {R : Rd} {st : FState} (hR : R.Agrees st) (i : ChangeId) :
    R.deps i = depsOf st i := by
  simp only [Rd.deps, depsOf, hR.obj]

/-- Preserve the reference frontier's order, including on non-linear main. -/
def Rd.frontier (R : Rd) : List ChangeId :=
  let depd : Std.HashSet ChangeId := R.main.foldl (fun s i =>
    (R.deps i).foldl (fun s d => s.insert d) s) {}
  R.main.toList.filter (!depd.contains ·)

theorem Rd.frontier_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    R.frontier = st.frontier := by
  simp only [Rd.frontier, FState.frontier, hR.main, Rd.deps, hR.obj]

def Rd.baseOn (R : Rd) : Base → Option ChangeId × Bool
  | .change n => (some n, true)
  | .head fr => (none, decide (fr = R.frontier))

theorem Rd.baseOn_eq {R : Rd} {st : FState} (hR : R.Agrees st) (b : Base) :
    R.baseOn b = Agent.baseOn st b := by
  cases b <;> simp only [Rd.baseOn, Agent.baseOn, Rd.frontier_eq hR]

def Rd.ordOK (R : Rd) : Bool := ordGo R.deps {} R.storeOrder.toList

theorem Rd.ordOK_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    R.ordOK = Agent.ordOK st := by
  have hd : R.deps = depsOf st := funext (Rd.deps_eq hR)
  simp only [Rd.ordOK, Agent.ordOK, hR.storeOrder, hd]

def Rd.hotGate (R : Rd) : Bool :=
  R.ordOK &&
  (let ids := R.storeOrder.toList
   (Std.HashSet.ofList ids).size == ids.length)

theorem Rd.hotGate_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    R.hotGate = Agent.hotGate st := by
  simp only [Rd.hotGate, Agent.hotGate, Rd.ordOK_eq hR, hR.storeOrder]

end Mochi.Foot
