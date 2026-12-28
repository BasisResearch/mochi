import Mochi.Foot.Iface
import Mochi.Remote.PullB
import Mochi.Impl.Fast.FunctionalFlat
import Mochi.Foot.MergedReader

/-!
# C27-S4-P7: streamed reads and workspaces

A file is flattened with the environment of that file's own operations. The
small environment and its texts are discarded after each file. These streamed
paths do not retain a store-wide line environment or a loaded state.
The byte-based fallbacks are explicit in `reloadPlan`.
-/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge Mochi.Forge.Json

/-- The environment needed to flatten one graph. -/
def readEnv (R : Rd) (ids : List Nat) : Env :=
  let cs := KeyEnv.dedupN ((ids.filterMap R.op).map (·.chg)) {}
  ⟨KeyEnv.buildMap R.op ids,
   KeyEnv.buildMap (fun c => some (KeyEnv.keepSet cs ((R.anc c).getD {}))) cs⟩

theorem readEnv_eq {R : Rd} {st : FState} (hR : R.Agrees st) (ids : List Nat) :
    readEnv R ids = st.env.restrict ids := by
  have hop : R.op = (fun i => st.env.ops[i]?) := funext hR.op
  rw [readEnv, hop]
  simp only [Env.restrict, KeyEnv.chgsOf, hR.anc,
    Std.HashMap.getD_eq_getD_getElem?]

/-- Flatten a single graph through the reads. -/
def readFlat (R : Rd) (s : FL) : Option (List Nat) :=
  FL.flatten (readEnv R s.ops) s

/-- Flattening reads operation records, never ancestry. Ancestry is
needed to construct a graph, but the graph already records the edges. -/
theorem flatten_ops_only (E E' : Env) (s : FL) (h : E.ops = E'.ops) :
    FL.flatten E s = FL.flatten E' s := by
  have ho : FL.ordStep E = FL.ordStep E' := by
    funext acc i
    unfold FL.ordStep
    rw [h]
  simp only [FL.flatten, FL.order, ho]

def readFlatOps (R : Rd) (s : FL) : Option (List Nat) :=
  FL.flatten ⟨KeyEnv.buildMap R.op s.ops, {}⟩ s

@[csimp] theorem readFlat_eq_ops : @readFlat = @readFlatOps := by
  funext R s
  exact flatten_ops_only _ _ s rfl

/-- Read the operation once in the serial-order loop. The temporary op map
was observationally redundant even for malformed read bundles. -/
def readFlatFunctional (R : Rd) (s : FL) : Option (List Nat) := FL.flatRead R.op s

@[csimp] theorem readFlatOps_eq_functional : @readFlatOps = @readFlatFunctional := by
  funext R s
  exact (FL.flatRead_eq R.op ⟨KeyEnv.buildMap R.op s.ops,{}⟩ s
    (fun i hi => (KeyEnv.buildMap_mem R.op hi).symm)).symm

@[csimp] theorem readFlat_eq_functional : @readFlat = @readFlatFunctional :=
  readFlat_eq_ops.trans readFlatOps_eq_functional


theorem readFlat_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (s : FL) (hc : FL.Canon st.env s) : readFlat R s = FL.flatten st.env s := by
  rw [readFlat, readEnv_eq hR]
  have A := KeyEnv.restrict_agree hi.envWF s.ops
  have hinv := (KeyEnv.apply_agree A s.ops (fun _ h => h) (KeyEnv.empty_inv _)).2
  rw [← hc] at hinv
  exact (KeyEnv.flatten_agree A hinv).symm

/-- Flattening an already constructed graph needs only its operation lookup.
In particular, a transient merge need not establish the whole store invariant. -/
theorem readFlat_agrees {R : Rd} {st : FState} (hR : R.Agrees st) (s : FL) :
    readFlat R s = FL.flatten st.env s := by
  rw [congrFun (congrFun readFlat_eq_functional R) s]
  exact FL.flatRead_eq R.op st.env s (fun i _ => hR.op i)

/-- A file's line texts, read only after its graph was flattened. -/
def readLines (R : Rd) (r : FRC) : Option (List (Nat × Bytes)) := do
  let ids ← readFlat R r.asLines
  ids.mapM fun x => (R.text x).map fun b => (x, b.toList)

theorem readLines_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) (f : Nat)
    (hc : FL.Canon st.env (v.get (fileKey f)).asLines) :
    readLines R (v.get (fileKey f)) = v.fileLines f := by
  simp only [readLines, readFlat_eq hR hi _ hc, FView.fileLines, hv, ht, hR.text]

theorem readLines_agrees {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) (f : Nat) :
    readLines R (v.get (fileKey f)) = v.fileLines f := by
  simp only [readLines, readFlat_agrees hR, FView.fileLines, hv, ht, hR.text]

/-- Only the observations used by a checkout or status: the tree and files. -/
structure ReadView where
  tree : List Tree.Op
  lines : Nat → Option (List (Nat × Bytes))

def ReadView.of (v : FView) : ReadView :=
  ⟨(v.get treePath).treeOps.toList, v.fileLines⟩

def readHead (R : Rd) : ReadView :=
  ⟨(R.head treePath).treeOps.toList, fun f => readLines R (R.head (fileKey f))⟩

theorem readHead_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) :
    readHead R = ReadView.of st.headView := by
  unfold readHead ReadView.of
  congr 1
  · simp only [FState.headView, hR.head]
  · funext f
    simp only [FState.headView, hR.head]
    exact readLines_eq hR hi st.headView rfl rfl f (hi.headOK (fileKey f)).1

/-- Snapshots outside main are empty, including submitted but unlanded ids. -/
def readSnap (R : Rd) (i : ChangeId) (p : Path) : FRC :=
  if R.main.contains i then R.snap i p else FRC.empty p

theorem readSnap_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (i : ChangeId) (p : Path) : readSnap R i p = st.snapAt i p := by
  unfold readSnap
  by_cases hm : i ∈ st.main.toList
  · have hc : R.main.contains i = true := by rw [hR.main]; simpa using hm
    rw [ite_eq_left hc]
    exact hR.snap i hm p
  · have hc : R.main.contains i = false := by rw [hR.main]; simpa using hm
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hs : st.snaps.contains i = false := by
      cases he : st.snaps.contains i with
      | false => rfl
      | true => exact (hm (hi.snapKeys i he)).elim
    exact (FState.snapAt_none hs p).symm

def readView (R : Rd) (i : ChangeId) : ReadView :=
  ⟨(readSnap R i treePath).treeOps.toList, fun f => readLines R (readSnap R i (fileKey f))⟩

theorem readView_agrees_main {R : Rd} {st : FState} (hR : R.Agrees st)
    (i : ChangeId) (hi : i ∈ st.main.toList) :
    readView R i = ReadView.of (st.changeView i) := by
  have hs (p : Path) : readSnap R i p = st.snapAt i p := by
    have hc : R.main.contains i = true := by rw [hR.main]; simpa using hi
    simp only [readSnap, hc, ↓reduceIte]
    exact hR.snap i hi p
  unfold readView ReadView.of
  simp only [hs, FState.changeView]
  congr 1
  funext f
  exact readLines_agrees hR (st.changeView i) rfl rfl f

/-- **The head's own view, from the reader** (C27-R-view-mapped-merged): what a `--view` on a
main with several heads checks out. A merge change has no edits and its deps are the
frontier, so the snapshot it lands is the join of the heads -- which is the head the reader
already answers, with no merge to compute and no store to load. -/
def readHeadView (R : Rd) : ReadView :=
  ⟨(R.head treePath).treeOps.toList, fun f => readLines R (R.head (fileKey f))⟩

theorem readHeadView_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) :
    readHeadView R = ReadView.of st.headView := by
  unfold readHeadView ReadView.of
  congr 1
  · simp only [FState.headView, hR.head]
  · funext f
    simp only [FState.headView, hR.head]
    exact readLines_eq hR hi st.headView rfl rfl f (hi.headOK (fileKey f)).1

theorem readView_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) (i : ChangeId) :
    readView R i = ReadView.of (st.changeView i) := by
  unfold readView ReadView.of
  congr 1
  · simp only [FState.changeView, readSnap_eq hR hi]
  · funext f
    simp only [FState.changeView, readSnap_eq hR hi]
    exact readLines_eq hR hi (st.changeView i) rfl rfl f (hi.snapOK i (fileKey f)).1

/-- Metadata without operation pasts. -/
def readStore (R : Rd) : List (Change repoRegistry) :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).map Thin.expandT

theorem readStore_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    readStore R = Thin.storeOfT st := by
  simp only [readStore, Thin.storeOfT, hR.storeOrder, hR.obj]

/-- Conflicted files retain every side, as the current checkout does. -/
def readSides (R : Rd) (f : Nat) : List (ChangeId × Bytes) :=
  let S := readStore R
  let ws := (S.filter fun c => decide (c.id ∈ R.main.toList) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB (depPairs S) j i
  top.filterMap fun i => ((readView R i).lines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem readSides_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) (f : Nat) :
    readSides R f = sides st f := by
  rw [sides_eq_sidesT]
  simp only [readSides, sidesT, readStore_eq hR, hR.main, mainOf, readView_eq hR hi, ReadView.of]
  rfl

/-- Side selection only reads landed changes, so agreement suffices even for
the transient synthetic merge used by a read-only workspace view. -/
theorem readSides_agrees {R : Rd} {st : FState} (hR : R.Agrees st) (f : Nat) :
    readSides R f = sides st f := by
  rw [sides_eq_sidesT]
  simp only [readSides, sidesT, readStore_eq hR, hR.main, mainOf]
  have congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
      (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
  apply congr_mem
  intro i hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hi).1
  have hm : c.id ∈ st.main.toList := by
    have h := (List.mem_filter.1 hc).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  rw [readView_agrees_main hR c.id hm]
  rfl

/-- The whole-store part of a side read, as data. A conflicted checkout asks for
sides once per file and each call decoded the whole store again (`readStore R`,
measured at 2.4 s on a 16,894-change store) before looking at one inode. Lean
eta-expands a definition whose body is a lambda, so moving the work into a `let`
above `fun f` does not share it — the data has to travel as a parameter, as
`decodedCache`/`decodedReader` already do for objects. -/
structure SideData where
  store : List (Change repoRegistry)
  mainIds : List ChangeId
  edges : List (ChangeId × ChangeId)
  fuel : Nat

@[noinline] def sideData (R : Rd) : SideData :=
  let S := readStore R
  ⟨S, R.main.toList, depPairs S, R.storeOrder.size + 1⟩

/-- Sides of one inode from the shared data; the top-writer search also moves
from a pair-by-pair reachability walk to `topWritersF`'s cached pasts, and the
lines are read directly rather than through a `ReadView`, whose tree field is
eager and costs a tree snapshot (1.5 s) per side. -/
@[noinline] def sidesFrom (sd : SideData) (R : Rd) (f : Nat) : List (ChangeId × Bytes) :=
  let ws := (sd.store.filter fun c =>
    decide (c.id ∈ sd.mainIds) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := topWritersF sd.edges sd.fuel ws
  top.filterMap fun i => (readLines R (readSnap R i (fileKey f))).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sidesFrom_eq (R : Rd) : sidesFrom (sideData R) R = readSides R := by
  funext f
  simp only [sidesFrom, sideData, readSides, topWritersF_eq, readView]
  rfl


def fileActsV (side : Nat → List (ChangeId × Bytes)) (v : ReadView) (dir : String) (x : Tree.Inode × List String) : List Action :=
  let (f, p) := x
  match v.lines f with
  | some ls => [mkParent dir p, safeWrite (underDir dir p) (joinLines (ls.map (·.2)))]
  | none =>
    let sd := side f
    [mkParent dir p, safeWrite (underDir dir p) ((sd.head?.map (·.2)).getD [])] ++
      sd.flatMap fun (i, b) =>
        [mkParent dir (".mochi" :: "conflicts" :: p),
         safeWrite (underDir dir (".mochi" :: "conflicts" :: p.dropLast ++ [s!"{p.getLast?.getD ""}.{i}"])) b]

def checkoutV (now : Nat) (json : Bool) (ws : String) (side : Nat → List (ChangeId × Bytes)) (v : ReadView) (dir : String)
    (marker : Base) : List Action :=
  let tops := v.tree
  -- a conflicted tree too (`lenientTree`; the tree itself when clean, `lenientTree_clean`)
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let conflicted := (files.filter fun (f, _) => (v.lines f).isNone || (treeConflicts tops).contains f).map (·.2)
  [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
   safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++ files.flatMap (fileActsV side v dir) ++
    [safeWrite (baseFile dir) marker.render.toUTF8.toList, safeWrite (readsFile dir) [],
     safeWrite (modesFile dir) (modesText tops files)] ++
    checkoutOut json ws dir marker files.length conflicted ++
    [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

def viewFilesV (v : ReadView) : Option (List (List String × Bytes)) :=
  let tops := v.tree
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Tree.Inode × List String) =>
      (v.lines x.1).map fun (ls : List (Nat × Bytes)) => (x.2, joinLines (ls.map (·.2)))).map mkWorkspace

def viewAnyV (side : Nat → List (ChangeId × Bytes)) (v : ReadView) : List (List String × Bytes) :=
  let tops := v.tree
  let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
  mkWorkspace (fs.map fun (x : Tree.Inode × List String) => match v.lines x.1 with
    | some ls => (x.2, joinLines (ls.map (·.2)))
    | none => (x.2, ((side x.1).head?.map (·.2)).getD []))

theorem fileActsV_eq (st : FState) (v : FView) (dir : String) (x : Nat × List String) :
    fileActsV (sides st) (ReadView.of v) dir x = fileActs st v dir x := rfl

def checkoutVF (now : Nat) (json : Bool) (ws : String) (side : Nat → List (ChangeId × Bytes)) (v : ReadView) (dir : String)
    (marker : Base) : List Action :=
  let tops := v.tree
  -- a conflicted tree too (`lenientTree`; the tree itself when clean, `lenientTree_clean`)
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let tc := treeConflicts tops
  let conflicted := (files.filter fun (f, _) => (v.lines f).isNone || tc.contains f).map (·.2)
  [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
   safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++ files.flatMap (fileActsV side v dir) ++
    [safeWrite (baseFile dir) marker.render.toUTF8.toList, safeWrite (readsFile dir) [],
     safeWrite (modesFile dir) (modesText tops files)] ++
    checkoutOut json ws dir marker files.length conflicted ++
    [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

@[csimp] theorem checkoutV_eq_fast : @checkoutV = @checkoutVF := rfl

theorem checkoutV_eq (st : FState) (v : FView) (now : Nat) (j : Bool) (ws dir : String) (b : Base) :
    checkoutV now j ws (sides st) (ReadView.of v) dir b = checkoutActs now j ws st v dir b := rfl

/-- `checkoutV` over a `Marker`, so a read-only view can be answered from the
reader too (C31-G7-head-view). -/
def checkoutVMark (now : Nat) (json : Bool) (ws : String) (side : Nat → List (ChangeId × Bytes))
    (v : ReadView) (dir : String) (m : Marker) : List Action :=
  let tops := v.tree
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let conflicted := (files.filter fun (f, _) => (v.lines f).isNone || (treeConflicts tops).contains f).map (·.2)
  [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
   safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++ files.flatMap (fileActsV side v dir) ++
    [safeWrite (baseFile dir) m.render.toUTF8.toList, safeWrite (readsFile dir) [],
     safeWrite (modesFile dir) (modesText tops files)] ++
    checkoutOutMark json ws dir m files.length conflicted ++
    [event now "workspace_new" [("workspace", .str ws), ("base", m.toJ)], .exit exitOk]

/-- **It is `checkoutMark` on the state the reader agrees with**, as `checkoutV_eq`
is for `checkoutActs`. -/
theorem checkoutVMark_eq (st : FState) (v : FView) (now : Nat) (j : Bool) (ws dir : String)
    (m : Marker) :
    checkoutVMark now j ws (sides st) (ReadView.of v) dir m = checkoutMark now j ws st v dir m := rfl

theorem viewFilesV_eq (v : FView) : viewFilesV (ReadView.of v) = viewFiles v := rfl

theorem viewAnyV_eq (st : FState) (v : FView) :
    viewAnyV (sides st) (ReadView.of v) = viewFilesAny st v := rfl

def statusV (json : Bool) (ws : String) (inp : Input) (has : ChangeId → Bool) (side : Nat → List (ChangeId × Bytes)) (view : ChangeId → ReadView) : List Action :=
  let dir := wsDir ws
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !has n then failA json s!"change {n} has not landed" else
    -- C31-G11: a base with a conflicted file is compared as `workspace new` wrote it (the
    -- first side, `viewFilesAny`), and says which files are conflicted; it is never `clean`,
    -- so `workspace gc` keeps it.
    let v := view n
    let (W, conf) : List (List String × Bytes) × List (List String) := match viewFilesV v with
      | some W => (W, [])
      | none =>
        let tops := v.tree
        (viewAnyV side v, ((liveFiles tops (lenientTree tops)).filter fun (x : Tree.Inode × List String) =>
          (v.lines x.1).isNone && !x.2.contains ".mochi").map (·.2))
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    let (chg, add, rem) := wsDiff mine W
    let clean := chg.isEmpty && add.isEmpty && rem.isEmpty && conf.isEmpty
    let ps (l : List (List String)) : J := .arr (l.map fun p => .str (pathStr p))
    let confLines := conf.map fun p =>
      say s!"  conflicted on main: {pathStr p} (this workspace has its first side; the others are in .mochi/conflicts/; a landing that writes it replaces every side)\n"
    (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("base", .num n),
      ("clean", .bool clean), ("changed", ps chg), ("added", ps add), ("removed", ps rem),
      ("base_conflicted", ps conf), ("exit", .num exitOk)])]
    else if clean then [say s!"{wsId ws}: no edits on change {n} (all of it is on main)\n"]
    else [say s!"{wsId ws}: on change {n}, {chg.length} changed, {add.length} added, {rem.length} removed\n"] ++
      (chg.map fun p => say s!"  M {pathStr p}\n") ++ (add.map fun p => say s!"  A {pathStr p}\n") ++
      (rem.map fun p => say s!"  D {pathStr p}\n") ++ confLines) ++ [.exit exitOk]

theorem statusV_eq (st : FState) (j : Bool) (ws : String) (inp : Input) :
    statusV j ws inp st.mainSet.contains (sides st) (fun i => ReadView.of (st.changeView i)) =
      statusActs j ws inp st := rfl

/-- The dependency-only gate and frontier do not retain compact objects. -/
def readDeps (R : Rd) (i : ChangeId) : List ChangeId := ((R.obj i).map (·.deps)).getD []

def readGate (R : Rd) : Bool :=
  ordGo (readDeps R) {} R.storeOrder.toList &&
    ((Std.HashSet.ofList R.storeOrder.toList).size == R.storeOrder.toList.length)

def readFrontier (R : Rd) : List ChangeId :=
  let depd : Std.HashSet ChangeId := R.main.foldl (fun s i =>
    (readDeps R i).foldl (fun s d => s.insert d) s) {}
  R.main.toList.filter (!depd.contains ·)

theorem readDeps_eq {R : Rd} {st : FState} (hR : R.Agrees st) : readDeps R = depsOf st := by
  funext i; simp only [readDeps, depsOf, hR.obj]

theorem readGate_eq {R : Rd} {st : FState} (hR : R.Agrees st) : readGate R = hotGate st := by
  simp only [readGate, hotGate, ordOK, readDeps_eq hR, hR.storeOrder]

theorem readFrontier_eq {R : Rd} {st : FState} (hR : R.Agrees st) : readFrontier R = st.frontier := by
  simp only [readFrontier, FState.frontier, readDeps, hR.obj, hR.main]

/-- The reference synthetic merge, served one key at a time. -/
def readMergedCheckout (now : Nat) (json : Bool) (n : String) (R : Rd) : List Action :=
  let ds := readFrontier R
  let D := (MergedReader.reader R ds n).toRd
  checkoutVMark now json n (readSides D) (readView D R.nextChange) (wsDir n) (viewMarker ds)

theorem readMergedCheckout_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (inp : Input) (json : Bool) (n : String)
    (hf : ∀ f, st.frontier ≠ [f])
    (hh : R.hasObj (MergedReader.hash R (readFrontier R) n) = false) :
    readMergedCheckout inp.now json n R = headView inp json n ob.toList lb.toList st := by
  obtain ⟨t,hbatch,ht,hD⟩ := MergedReader.merge_facts hl I hR (readFrontier R) n
    (readFrontier_eq hR) hh
  have hm : R.nextChange ∈ t.main.toList := by
    rw [← hD.toAgrees.main]
    change R.nextChange ∈ (R.main.push R.nextChange).toList
    simp
  have hs : readSides (MergedReader.reader R (readFrontier R) n).toRd = sides t :=
    funext (readSides_agrees hD.toAgrees)
  have hv := readView_agrees_main hD.toAgrees R.nextChange hm
  have hb : mergeBatch n ob.toList lb.toList = MergedReader.acts R (readFrontier R) n := by
    unfold mergeBatch
    rw [run_mergeHeads_on (by rw [← loadB_eq]; exact hl)]
    exact hbatch
  have ha : snapAppends (MergedReader.acts R (readFrontier R) n) = true := by
    simp [MergedReader.acts, snapAppends, say, objFile, logFile]
  have hc : checkoutVMark inp.now json n
      (readSides (MergedReader.reader R (readFrontier R) n).toRd)
      (readView (MergedReader.reader R (readFrontier R) n).toRd R.nextChange)
      (wsDir n) (viewMarker (readFrontier R)) =
        checkoutMark inp.now json n t (t.changeView st.nextChange) (wsDir n) (viewMarker st.frontier) := by
    rw [hs,hv,checkoutVMark_eq,hR.nextChange,readFrontier_eq hR]
  unfold readMergedCheckout
  rw [hc]
  unfold headView
  cases he : st.frontier with
  | nil => simp only [hb,ha,Bool.not_true,Bool.false_eq_true,↓reduceIte,ht,he]
  | cons f fs =>
    cases fs with
    | nil => exact (hf f he).elim
    | cons g gs => simp only [hb,ha,Bool.not_true,Bool.false_eq_true,↓reduceIte,ht,he]

def readMainHas (R : Rd) (i : ChangeId) : Bool := R.main.contains i

theorem readMainHas_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) :
    readMainHas R = st.mainSet.contains := by
  funext i
  apply Bool.eq_iff_iff.2
  simp only [readMainHas, hR.main, Array.contains_iff_mem, Array.mem_toList_iff, hi.mainSet]

/-- A forge source whose file environment is built and released per key. -/
def readSource (R : Rd) (S : List (Change repoRegistry)) : Repo.Src :=
  ⟨S, R.main.toList, fun f => readFlat R (R.head (fileKey f)).asLines,
    (R.head treePath).treeOps.toList, fun x => (R.text x).map (·.toList)⟩

theorem readSource_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (S : List (Change repoRegistry)) : readSource R S = srcWith st S := by
  have hd : (fun f => readFlat R (R.head (fileKey f)).asLines) =
      (fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines) := by
    funext f; rw [hR.head]; exact readFlat_eq hR hi _ (hi.headOK (fileKey f)).1
  simp only [readSource, srcWith, hR.main, hR.head, hR.text]
  rw [show (fun f => readFlat R (st.head.get (fileKey f)).asLines) =
    (fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines) from by
      simpa only [hR.head] using hd]

/-- Store reachability as data. A partially applied `reachA` is eta-expanded
by the compiler and would repeat the search at every membership query. -/
def readReachSet (adj : Std.HashMap Nat (List Nat)) (n a : Nat) :
    Nat × Option (Std.HashSet Nat) := (a, pastF adj n a)

def readReachHas (es : List (Nat × Nat)) (q : Nat × Option (Std.HashSet Nat)) (b : Nat) : Bool :=
  match q.2 with
  | some s => s.contains b
  | none => reachB es q.1 b

theorem readReachHas_eq (adj : Std.HashMap Nat (List Nat)) (n a : Nat)
    (es : List (Nat × Nat)) (b : Nat) :
    readReachHas es (readReachSet adj n a) b = reachA adj n es a b := by
  unfold readReachHas readReachSet reachA
  cases pastF adj n a <;> rfl

/-- Cache each removal/resolve reachability once per file; the generic
closure otherwise repeats a cubic scan for every writer. -/
def readDroppedBy (src : Mochi.Forge.Repo.Src) (f : Nat) : List ChangeId :=
  let L := landedF src
  let es := depPairs src.store
  let adj := adjOf es
  let settlers := (L.filter fun r => removesB r f || (resolvedIds r).contains s!"F{f}").map fun r =>
    readReachSet adj (src.store.length + 1) r.id
  (L.filter fun c => decide (fileKey f ∈ c.writes) &&
    !settlers.any (fun q => readReachHas es q c.id)).map (·.id)

theorem readDroppedBy_eq (src : Mochi.Forge.Repo.Src) (f : Nat) :
    readDroppedBy src f = droppedByH src f := by
  simp only [readDroppedBy, droppedByH, landedF_eq, List.any_map, List.any_filter,
    Function.comp_def, readReachHas_eq, reachA_eq]
  rfl

def readDropped (src : Mochi.Forge.Repo.Src) : List (Nat × List ChangeId) :=
  (writtenInodesF src (fun _ => true)).filterMap fun f =>
    if gone src f then match readDroppedBy src f with
      | [] => none
      | cs => some (f, cs)
    else none

theorem readDropped_eq (src : Mochi.Forge.Repo.Src) : readDropped src = droppedH src := by
  have hw : writtenInodesF src (fun _ => true) = writtenInodes src := by
    rw [← writtenInodesF_eq, writtenInodesH_eq]
    simp
  simp only [readDropped, droppedH, hw, readDroppedBy_eq]
  rfl

/-- A change's write paths contain one entry per line edit. Cache their set
and the few tree operations once, before asking about each removed file. -/
structure ReadMeta where
  id : ChangeId
  writes : Std.HashSet Path
  tree : List Tree.Op
  resolved : List String

def readMeta (c : Change repoRegistry) : ReadMeta :=
  ⟨c.id, Std.HashSet.ofList c.writes, c.opsAt treePath, resolvedIds c⟩

theorem readMeta_writes (c : Change repoRegistry) (f : Nat) :
    (readMeta c).writes.contains (fileKey f) = decide (fileKey f ∈ c.writes) := by
  simp [readMeta, Std.HashSet.contains_ofList]

def readDroppedByCached (src : Mochi.Forge.Repo.Src) (facts : List ReadMeta) (f : Nat) : List ChangeId :=
  let es := depPairs src.store
  let adj := adjOf es
  let settlers := (facts.filter fun r =>
      r.tree.any (fun o => o.raw == .rm f) || r.resolved.contains s!"F{f}").map fun r =>
    readReachSet adj (src.store.length + 1) r.id
  (facts.filter fun c => c.writes.contains (fileKey f) &&
    !settlers.any (fun q => readReachHas es q c.id)).map (·.id)

theorem readDroppedByCached_eq (src : Mochi.Forge.Repo.Src) (f : Nat) :
    readDroppedByCached src ((landedF src).map readMeta) f = readDroppedBy src f := by
  simp only [readDroppedByCached, List.filter_map, List.map_map, Function.comp_def, readMeta_writes]
  rfl

def readDroppedFast (src : Mochi.Forge.Repo.Src) : List (Nat × List ChangeId) :=
  let facts := (landedF src).map readMeta
  (writtenInodesF src (fun _ => true)).filterMap fun f =>
    if gone src f then match readDroppedByCached src facts f with
      | [] => none
      | cs => some (f, cs)
    else none

theorem readDroppedFast_eq (src : Mochi.Forge.Repo.Src) : readDroppedFast src = readDropped src := by
  simp only [readDroppedFast, readDropped, readDroppedByCached_eq]

@[csimp] theorem readDropped_eq_fast : @readDropped = @readDroppedFast := by
  funext src
  exact (readDroppedFast_eq src).symm

/-- The kept rows table is an input, just as in daemonPlan; no correctness
hypothesis about that table is added here. -/
def readItems (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let S := readStore R
  let src := readSource R S
  let M := R.main.toList
  let fo := Repo.files src
  let es := depPairs S
  let reach := reachA (adjOf es) (S.length + 1) es
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := readDropped src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    (treeConflicts src.tree).eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnQ src fo cf dr S M reach i fs)

theorem readItems_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (rows : List (ChangeId × List Flag)) : readItems R rows = itemsC rows st := by
  rw [← itemsQ_eq]
  simp only [readItems, itemsQ, itemsWithQ, readStore_eq hR, readSource_eq hR hi, hR.main, mainOf, readDropped_eq]

/-- The same conflicts formatting, independent of how its list was obtained. -/
def itemsActs (json : Bool) (its : Except String (List Item)) : List Action :=
  match its with
  | .error e => failA json e
  | .ok its =>
    let code := if its.any (·.isOpen) then exitOpen else exitOk
    (if json then
      [outJ (.obj [("ok", .bool true), ("items", .arr (its.map (·.json))),
        ("open", .arr ((its.filter (·.isOpen)).map fun it => .str it.id)), ("exit", .num code)])]
    else if its.isEmpty then [say "nothing to resolve\n"]
    else its.flatMap fun it => it.text.map fun t => say (t ++ "\n")) ++ [.exit code]

theorem itemsActs_eq (st : FState) (j : Bool) (rows : List (ChangeId × List Flag)) :
    itemsActs j (itemsC rows st) = conflictsActsI (itemsC rows) j st := rfl

/-- A claim holder depends on metadata, never on operation pasts. -/
theorem holder_thin_read (S : List (Change repoRegistry)) (M : List ChangeId) (o : String) :
    holder (S.map Thin.thin) M o = holder S M o := by
  unfold holder
  have hf : (M.filterMap fun i => (S.map Thin.thin).find? (·.id == i)) =
      (M.filterMap fun i => S.find? (·.id == i)).map Thin.thin := by
    simp only [find_thin, List.map_filterMap]
  rw [hf, List.foldl_map]
  rfl

/-- Search's declaration source, with file reads streamed. -/
def readSearchFiles (v : ReadView) : List Search.File :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => []
  | some t => (liveFiles v.tree t).filterMap fun (f, p) => (v.lines f).map (p, ·)

def readSearch (R : Rd) : Search.Source :=
  ⟨R.storeOrder.toList.filterMap fun i => (R.obj i).map Search.ChangeRec.ofCObj,
    readSearchFiles (readHead R)⟩

theorem readSearch_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) :
    readSearch R = Search.fastSource st st.headView := by
  simp only [readSearch, Search.fastSource, Search.fastChanges, hR.storeOrder, hR.obj, readHead_eq hR hi]
  rfl

/-- Queue queries only need Lean files. Skip other files before reading
or flattening their contents, preserving the exact syntactic facts. -/
def readLeanFiles (v : ReadView) : List Search.File :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => []
  | some t => (liveFiles v.tree t).filterMap fun (f, p) =>
      if Search.isLeanPath p then (v.lines f).map (p, ·) else none

theorem readLeanFiles_eq (v : ReadView) :
    readLeanFiles v = (readSearchFiles v).filter (fun f => Search.isLeanPath f.1) := by
  unfold readLeanFiles readSearchFiles
  cases TreeK.flatten ⟨v.tree⟩ with
  | none => rfl
  | some t =>
    dsimp only
    rw [List.filter_filterMap]
    congr 1
    funext x
    obtain ⟨f, p⟩ := x
    cases hp : Search.isLeanPath p <;> cases v.lines f <;> simp [hp, Option.filter]

theorem textFacts_filter_lean (cs : List Search.ChangeRec) (fs : List Search.File) :
    textFacts ⟨cs, fs.filter (fun f => Search.isLeanPath f.1)⟩ = textFacts ⟨cs, fs⟩ := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold textFacts at ih ⊢
    simp only [List.filter_cons, List.flatMap_cons]
    cases hp : Search.isLeanPath f.1 <;> simp [hp, ih]

def readQueue (R : Rd) : List (String × DeclFact × Option String) :=
  (obligations (textFacts (readSearch R))).map fun (k, d) =>
    (k, d, holder (readStore R) R.main.toList k)

def readQueueLean (R : Rd) : List (String × DeclFact × Option String) :=
  (obligations (textFacts ⟨[], readLeanFiles (readHead R)⟩)).map fun (k, d) =>
    (k, d, holder (readStore R) R.main.toList k)

@[csimp] theorem readQueue_eq_lean : @readQueue = @readQueueLean := by
  funext R
  unfold readQueue readQueueLean
  rw [readLeanFiles_eq, textFacts_filter_lean]
  rfl

theorem readQueue_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) :
    readQueue R = queue st := by
  simp only [readQueue, queue, readSearch_eq hR hi, readStore_eq hR, hR.main,
    storeOfT_storeOf, holder_thin_read, mainOf]

def queueActs (json : Bool) (q : List (String × DeclFact × Option String)) : List Action :=
  let code := if q.isEmpty then exitOk else exitOpen
  (if json then
    [outJ (.obj [("ok", .bool true), ("obligations", .arr (q.map fun (k, d, h) =>
        .obj [("id", .str k), ("decl", .str d.id), ("path", .str (pathStr d.path)), ("line", .num d.line),
          ("holder", holderJ h)])),
      ("unclaimed", .arr ((q.filter (·.2.2.isNone)).map fun x => .str x.1)), ("exit", .num code)])]
  else if q.isEmpty then [say "no obligations\n"]
  else q.map fun (k, d, h) =>
    say s!"{k}  {pathStr d.path}:{d.line}  {match h with | some a => "claimed by " ++ a | none => "unclaimed"}\n") ++
  [.exit code]

def claimQueue (inp : Input) (json : Bool) (o l : Bytes) (q : List (String × DeclFact × Option String)) (ob a : String) : List Action :=
  match q.find? (·.1 == ob) with
  | none => failA json s!"unknown obligation {ob} (see mochi obligations)"
  | some (_, _, some h) =>
    if h = a then [if json then outJ (.obj [("ok", .bool true), ("obligation", .str ob), ("holder", .str a),
        ("exit", .num exitOk)]) else say s!"{ob}: already claimed by {a}\n", .exit exitOk]
    else failA json s!"{ob} is claimed by {h}"
  | some (_, _, none) => noteWith inp json o l a "claim" ob (some a)

def releaseQueue (inp : Input) (json : Bool) (o l : Bytes) (q : List (String × DeclFact × Option String)) (ob a : String) : List Action :=
  match q.find? (·.1 == ob) with
  | some (_, _, some h) =>
    if h = a then noteWith inp json o l a "release" ob none else failA json s!"{ob} is claimed by {h}, not {a}"
  | some (_, _, none) => failA json s!"{ob} is not claimed"
  | none => failA json s!"unknown obligation {ob} (see mochi obligations)"

/-- Keep object bytes native until a successful claim/release writes a note. -/
def claimQueueB (inp : Input) (json : Bool) (o l : ByteArray)
    (q : List (String × DeclFact × Option String)) (ob a : String) : List Action :=
  match q.find? (·.1 == ob) with
  | none => failA json s!"unknown obligation {ob} (see mochi obligations)"
  | some (_, _, some h) =>
    if h = a then [if json then outJ (.obj [("ok", .bool true), ("obligation", .str ob), ("holder", .str a),
        ("exit", .num exitOk)]) else say s!"{ob}: already claimed by {a}\n", .exit exitOk]
    else failA json s!"{ob} is claimed by {h}"
  | some (_, _, none) => noteWith inp json o.toList l.toList a "claim" ob (some a)

def releaseQueueB (inp : Input) (json : Bool) (o l : ByteArray)
    (q : List (String × DeclFact × Option String)) (ob a : String) : List Action :=
  match q.find? (·.1 == ob) with
  | some (_, _, some h) =>
    if h = a then noteWith inp json o.toList l.toList a "release" ob none
    else failA json s!"{ob} is claimed by {h}, not {a}"
  | some (_, _, none) => failA json s!"{ob} is not claimed"
  | none => failA json s!"unknown obligation {ob} (see mochi obligations)"

theorem claimQueueB_eq (inp : Input) (json : Bool) (o l : ByteArray)
    (q : List (String × DeclFact × Option String)) (ob a : String) :
    claimQueueB inp json o l q ob a = claimQueue inp json o.toList l.toList q ob a := rfl

theorem releaseQueueB_eq (inp : Input) (json : Bool) (o l : ByteArray)
    (q : List (String × DeclFact × Option String)) (ob a : String) :
    releaseQueueB inp json o l q ob a = releaseQueue inp json o.toList l.toList q ob a := rfl

theorem queueActs_eq (st : FState) (j : Bool) : queueActs j (queue st) = obligationsActs j st := rfl

theorem claimQueue_eq (st : FState) (inp : Input) (j : Bool) (o l : Bytes) (ob a : String) :
    claimQueue inp j o l (queue st) ob a = claimActs inp j o l st ob a := rfl

theorem releaseQueue_eq (st : FState) (inp : Input) (j : Bool) (o l : Bytes) (ob a : String) :
    releaseQueue inp j o l (queue st) ob a = releaseActs inp j o l st ob a := rfl

/-- Batch, server messages and client messages are all retained. -/
def actionsPlan (acts : List Action) : Plan :=
  let (b, msgs) := Crash.batchOf acts
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

/-- Explicit compatibility path for requests that still operate on bytes. -/
def reloadPlan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (S : SnapB) : Plan :=
  daemonPlan prov rows now req ⟨S.o, S.l, FState.loadB S.o S.l⟩

theorem reloadPlan_eq {st : FState} {o l : ByteArray} (hl : FState.loadB o l = .ok st)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (F : FState) :
    reloadPlan prov rows now req ⟨o, l, .ok F⟩ = daemonPlan prov rows now req ⟨o, l, .ok st⟩ := by
  simp only [reloadPlan, hl]

/-- These planners stream the reads themselves; they need no retained
FState fields. Their dynamically read files are traversed in tree order. -/
def needRead (_R : Rd) (_req : ReqB) : Need := {}
def needWs (_R : Rd) (_req : ReqB) : Need := {}
def needOther (_R : Rd) (_req : ReqB) : Need := {}

/-- State-independent command selection after the daemon's optional hot gate. -/
def restActions (hot : Bool) (rows : Option (List (ChangeId × List Flag))) (cmd : ACmd)
    (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
  match cmd with
  | .wsNew n none j =>
    if !validWsName n then failA j s!"invalid workspace name {n}" else
    if !inp.files.isEmpty || !inp.base.isEmpty then failA j s!"workspace {n} already exists" else
    headWorkspaceOnK inp j n o l st
  | .wsView n j =>
    if !validWsName n then failA j s!"invalid workspace name {n}" else
    if !inp.files.isEmpty || !inp.base.isEmpty then failA j s!"workspace {n} already exists" else
    headViewOnK inp j n o l st
  | .conflicts j =>
    match rows with
    | some rs => if hot then conflictsActsI (itemsC rs) j st else conflictsActs j st
    | none => conflictsActs j st
  | cmd => runAOnRest cmd inp o l st

theorem daemon_rest (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (cmd : ACmd) (inp : InputB) (o l : ByteArray) (st : FState)
    (hon : isAgentRead (.agent cmd inp) = true ∨ isWs (.agent cmd inp) = true) :
    daemonPlan prov rows now (.agent cmd inp) ⟨o, l, .ok st⟩ =
      actionsPlan (restActions (prov && hotGate st) rows cmd { inp.toInput with now := now }
        ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st) := by
  cases cmd <;> simp [isAgentRead, isLand, isRefreshResolve, isWs] at hon
  case wsNew n b j =>
    cases b <;>
    cases rows <;> cases hg : (prov && hotGate st) <;>
      simp [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
        refreshSides, planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
        runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, restActions, actionsPlan, hg,
        ReqB.toReq, InputB.toInput, ACmd.json]
  all_goals
    cases rows <;> cases hg : (prov && hotGate st) <;>
      simp [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
        refreshSides, planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
        runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, restActions, actionsPlan, hg,
        ReqB.toReq, InputB.toInput, ACmd.json]

def readLinesA (R : Rd) (r : FRC) : Option (List (Nat × ByteArray)) := do
  let ids ← readFlat R r.asLines
  ids.mapM fun x => (R.text x).map (x, ·)

theorem readLinesA_eq (R : Rd) (r : FRC) :
    (readLinesA R r).map (List.map fun x => (x.1, x.2.toList)) = readLines R r := by
  unfold readLinesA readLines
  cases readFlat R r.asLines with
  | none => rfl
  | some ids =>
    simp only [bind, Option.bind]
    rw [mapM_map_option]
    congr 1
    funext x
    simp only [Option.map_map]
    rfl

def readFilesB (R : Rd) (i : ChangeId) : Option WorkspaceB :=
  let tops := (readSnap R i treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Nat × List String) =>
      (readLinesA R (readSnap R i (fileKey x.1))).map fun ls =>
        (x.2, joinBA (ls.map (·.2)))).map mkWorkspaceB

theorem readFilesB_eq (R : Rd) (i : ChangeId) :
    (readFilesB R i).map WorkspaceB.toW = viewFilesV (readView R i) := by
  unfold readFilesB viewFilesV readView
  dsimp only
  cases TreeK.flatten ⟨(readSnap R i treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    rw [Option.map_map]
    have he : (WorkspaceB.toW ∘ mkWorkspaceB) = mkWorkspace ∘ WorkspaceB.toW := by
      funext W; exact mkWorkspaceB_toW W
    rw [he, ← Option.map_map]
    congr 1
    unfold WorkspaceB.toW
    rw [mapM_map_option]
    congr 1
    funext x
    rw [← readLinesA_eq, Option.map_map, Option.map_map]
    congr 1
    funext ls
    dsimp only [Function.comp_def]
    rw [joinBA_toList]
    simp only [List.map_map]
    rfl

def wsDiffB (mine base : WorkspaceB) : List (List String) × List (List String) × List (List String) :=
  ((mine.filter fun (p, b) => match base.lookup p with | some b' => !eqB b b' | none => false).map (·.1),
   (mine.filter fun (p, _) => (base.lookup p).isNone).map (·.1),
   (base.filter fun (p, _) => (mine.lookup p).isNone).map (·.1))

theorem wsDiffB_eq (mine base : WorkspaceB) : wsDiffB mine base = wsDiff mine.toW base.toW := by
  unfold wsDiffB wsDiff
  simp only [WorkspaceB.toW, List.filter_map, List.map_map, Function.comp_def]
  have hl (W : WorkspaceB) (p : List String) :
      (List.map (fun x => (x.1, x.2.toList)) W).lookup p = (W.lookup p).map (·.toList) := lookup_toW W p
  simp only [hl, Option.isNone_map]
  congr 2
  · congr 1
    funext x
    obtain ⟨p, b⟩ := x
    cases base.lookup p with
    | none => rfl
    | some bb =>
      simp only [Option.map_some]
      apply Bool.eq_iff_iff.2
      simp only [Bool.not_eq_true', bne_iff_ne]
      rw [Bool.eq_false_iff]
      exact not_congr (eqB_iff _ _)

/-- The existing status rendering, given just its three path lists. -/
def statusReport (json : Bool) (ws : String) (n : ChangeId)
    (diff : List (List String) × List (List String) × List (List String))
    (conf : List (List String)) : List Action :=
  let (chg, add, rem) := diff
    let clean := chg.isEmpty && add.isEmpty && rem.isEmpty && conf.isEmpty
    let ps (l : List (List String)) : J := .arr (l.map fun p => .str (pathStr p))
    let confLines := conf.map fun p =>
      say s!"  conflicted on main: {pathStr p} (this workspace has its first side; the others are in .mochi/conflicts/; a landing that writes it replaces every side)\n"
    (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("base", .num n),
      ("clean", .bool clean), ("changed", ps chg), ("added", ps add), ("removed", ps rem),
      ("base_conflicted", ps conf), ("exit", .num exitOk)])]
    else if clean then [say s!"{wsId ws}: no edits on change {n} (all of it is on main)\n"]
    else [say s!"{wsId ws}: on change {n}, {chg.length} changed, {add.length} added, {rem.length} removed\n"] ++
      (chg.map fun p => say s!"  M {pathStr p}\n") ++ (add.map fun p => say s!"  A {pathStr p}\n") ++
      (rem.map fun p => say s!"  D {pathStr p}\n") ++ confLines) ++ [.exit exitOk]

theorem statusV_clean (json : Bool) (ws : String) (inp : Input)
    (has : ChangeId → Bool) (side : Nat → List (ChangeId × Bytes)) (view : ChangeId → ReadView)
    (n : ChangeId) (W : Workspace) (hb : Base.parse inp.base = some (.change n))
    (hm : has n = true) (hw : viewFilesV (view n) = some W) :
    statusV json ws inp has side view = statusReport json ws n
      (wsDiff (mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) [] := by
  simp only [statusV, hb, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw, statusReport]

def statusB (R : Rd) (json : Bool) (ws : String) (inp : InputB) : List Action :=
  match Base.parse inp.base.toList with
  | none => failA json s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA json s!"change {n} has not landed" else
    match readFilesB R n with
    | some W => statusReport json ws n
        (wsDiffB (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []
    | none => statusV json ws inp.toInput (readMainHas R) (readSides R) (readView R)

theorem statusB_eq (R : Rd) (json : Bool) (ws : String) (inp : InputB) (now : Nat) :
    statusB R json ws inp = statusV json ws { inp.toInput with now := now }
      (readMainHas R) (readSides R) (readView R) := by
  have hbase : inp.toInput.base = inp.base.toList := by simp only [InputB.toInput, bl, BA.toList_eq]
  have hmine : (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")).toW =
      mkWorkspace (inp.toInput.files.filter fun (p, _) => !p.contains ".mochi") := by
    rw [mkWorkspaceB_toW]
    congr 1
    simp only [WorkspaceB.toW, InputB.toInput, List.filter_map, Function.comp_def, bl, BA.toList_eq]
  unfold statusB
  cases hb : Base.parse inp.base.toList with
  | none => simp only [statusV, hbase, hb]
  | some b =>
    cases b with
    | head hs => simp only [statusV, hbase, hb]
    | change n =>
      by_cases hm : readMainHas R n = true
      · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hf : readFilesB R n with
        | none =>
          simp only
          rfl
        | some W =>
          simp only
          have hw : viewFilesV (readView R n) = some W.toW := by
            rw [← readFilesB_eq, hf]; rfl
          rw [statusV_clean json ws _ _ _ _ n W.toW (by simpa only [hbase] using hb) hm hw]
          rw [wsDiffB_eq, hmine]
      · simp [statusV, hbase, hb, hm]

/-- Status on a base that holds a conflicted file falls through to `statusV`,
which asks for sides once per conflicted file, and each of those calls decoded
the whole store again. Bind the whole-store side data once for the request, the
same way the checkout does. The binding sits inside the fall-through branch, so
a clean base still pays nothing. -/
def statusSides (R : Rd) (json : Bool) (ws : String) (inp : InputB) : List Action :=
  match Base.parse inp.base.toList with
  | none => failA json s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA json s!"change {n} has not landed" else
    match readFilesB R n with
    | some W => statusReport json ws n
        (wsDiffB (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []
    | none => statusV json ws inp.toInput (readMainHas R) (sidesFrom (sideData R) R) (readView R)

@[csimp] theorem statusB_eq_sides : @statusB = @statusSides := by
  funext R json ws inp
  simp only [statusB, statusSides, sidesFrom_eq]

/-- Read-only agent commands on streamed reads. A cold conflicts request
retains the existing byte-based replay; the usual kept-table path streams. -/
def planReadF (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent (.conflicts j) _ =>
    match rows with
    | some rs => if prov && readGate R then actionsPlan (itemsActs j (readItems R rs))
        else reloadPlan prov rows now req S
    | none => reloadPlan prov rows now req S
  | .agent (.obligations j) _ => actionsPlan (queueActs j (readQueue R))
  | .agent (.claim ob ws j) inp =>
      actionsPlan (claimQueueB { inp.toInput with now := now } j S.o S.l (readQueue R) ob (wsId ws))
  | .agent (.release ob ws j) inp =>
      actionsPlan (releaseQueueB { inp.toInput with now := now } j S.o S.l (readQueue R) ob (wsId ws))
  | .agent (.status ws j) inp => actionsPlan (statusB R j ws inp)
  | _ => reloadPlan prov rows now req S

/-- Workspaces stream each file. A read-only multi-head view represents the
synthetic merge through reader closures, without constructing its snapshot map. -/
def planWsF (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent (.wsRm n j) inp => actionsPlan (runAOnRest (.wsRm n j)
      { inp.toInput with now := now } (Thunk.pure []) (Thunk.pure []) default)
  | .agent (.wsView n j) inp =>
      match readFrontier R with
      | [f] => actionsPlan (
          if !validWsName n then failA j s!"invalid workspace name {n}" else
          if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
          checkoutVMark now j n (readSides R) (readView R f) (wsDir n) (viewMarker [f]))
      | _ =>
          if R.hasObj (MergedReader.hash R (readFrontier R) n) then reloadPlan prov rows now req S
          else actionsPlan (
            if !validWsName n then failA j s!"invalid workspace name {n}" else
            if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
            readMergedCheckout now j n R)
  | .agent (.wsNew n (some i) j) inp => actionsPlan (
      if !validWsName n then failA j s!"invalid workspace name {n}" else
      if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
      if readMainHas R i then checkoutV now j n (readSides R) (readView R i) (wsDir n) (.change i)
      else failA j s!"change {i} has not landed")
  | .agent (.wsNew n none j) inp =>
      match readFrontier R with
      | [f] => actionsPlan (
          if !validWsName n then failA j s!"invalid workspace name {n}" else
          if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
          checkoutV now j n (readSides R) (readView R f) (wsDir n) (.change f))
      | _ => reloadPlan prov rows now req S
  | _ => reloadPlan prov rows now req S

/-- Pull, forge and search retain their permitted byte-based interface. -/
def planOtherF (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (_R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .other (.pull n h log) => ⟨none, [], pullReply n h log S.o.toList S.l.toList⟩
  | _ => reloadPlan prov rows now req S

theorem reads_part : PartSound2 isAgentRead needRead planReadF := by
  intro prov rows now R st F o l req hon hl hi hR _hF
  have hs : readSides R = sides st := funext (readSides_eq hR hi)
  have hv : readView R = fun i => ReadView.of (st.changeView i) := funext (readView_eq hR hi)
  cases req with
  | other r => simp [isAgentRead] at hon
  | agent cmd inp =>
    have hon0 := hon
    cases cmd <;> simp only [isAgentRead, isLand, isRefreshResolve, isWs,
      Bool.false_or, Bool.or_false, Bool.not_false, Bool.not_true, Bool.false_eq_true] at hon
    case conflicts j =>
      cases rows with
      | none => exact reloadPlan_eq hl prov none now _ F
      | some rs =>
        by_cases hg : (prov && readGate R) = true
        · simp only [planReadF, hg, ↓reduceIte]
          rw [daemon_rest prov (some rs) now _ inp o l st (.inl hon0)]
          rw [readGate_eq hR] at hg
          simp only [restActions, hg, ↓reduceIte, readItems_eq hR hi, itemsActs_eq]
        · simp only [planReadF, hg]
          exact reloadPlan_eq hl prov (some rs) now _ F
    all_goals
      rw [daemon_rest prov rows now _ inp o l st (.inl hon0)]
      simp only [planReadF, claimQueueB_eq, releaseQueueB_eq, statusB_eq (now := now), readQueue_eq hR hi, hs, hv, readMainHas_eq hR hi,
        restActions, runAOnRest, runAOn, queueActs_eq, claimQueue_eq, releaseQueue_eq, statusV_eq, ACmd.json] <;> rfl

theorem ws_part : PartSound2 isWs needWs planWsF := by
  intro prov rows now R st F o l req hon hl hi hR _hF
  have hs : readSides R = sides st := funext (readSides_eq hR hi)
  have hv : readView R = fun i => ReadView.of (st.changeView i) := funext (readView_eq hR hi)
  cases req with
  | other r => simp [isWs] at hon
  | agent cmd inp =>
    have hon0 := hon
    cases cmd <;> simp only [isWs, Bool.false_eq_true] at hon
    case wsRm n j =>
      rw [daemon_rest prov rows now _ inp o l st (.inr hon0)]
      rfl
    case wsView n j =>
      have multi (hns : ∀ f, st.frontier ≠ [f])
          (hh : R.hasObj (MergedReader.hash R (readFrontier R) n) = false) :
          actionsPlan (if !validWsName n then failA j s!"invalid workspace name {n}" else
            if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
            readMergedCheckout now j n R) = daemonPlan prov rows now (.agent (.wsView n j) inp) ⟨o,l,.ok st⟩ := by
        rw [daemon_rest prov rows now _ inp o l st (.inr hon0)]
        have he := readMergedCheckout_eq hl hi hR {inp.toInput with now := now} j n hns hh
        simp only [restActions]
        congr 1
        split
        · rfl
        · split
          · rfl
          · exact he.trans ((headViewOnK_eq _ _ _ _ _ _).trans
              (headViewOn_eq (by rw [← loadB_eq]; exact hl) _ _ _)).symm
      cases hf : st.frontier with
      | nil =>
        cases hh : R.hasObj (MergedReader.hash R (readFrontier R) n) with
        | false =>
          have hh' := hh
          simp only [readFrontier_eq hR, hf] at hh'
          simpa only [planWsF, readFrontier_eq hR, hf, hh', Bool.false_eq_true, ↓reduceIte]
            using multi (fun f h => by rw [hf] at h; cases h) hh
        | true =>
          simp only [planWsF, readFrontier_eq hR, hf, readFrontier_eq hR] at hh ⊢
          rw [hh, if_pos rfl]
          exact reloadPlan_eq hl prov rows now _ F
      | cons f fs =>
        cases fs with
        | nil =>
          rw [daemon_rest prov rows now _ inp o l st (.inr hon0)]
          simp only [planWsF, readFrontier_eq hR, hf, hs, hv, checkoutVMark_eq,
            restActions, runAOnRest, runAOn, ACmd.json, headViewOnK, headViewOn, hf]
        | cons g gs =>
          cases hh : R.hasObj (MergedReader.hash R (readFrontier R) n) with
          | false =>
            have hh' := hh
            simp only [readFrontier_eq hR, hf] at hh'
            simpa only [planWsF, readFrontier_eq hR, hf, hh', Bool.false_eq_true, ↓reduceIte]
              using multi (fun f h => by rw [hf] at h; cases h) hh
          | true =>
            simp only [planWsF, readFrontier_eq hR, hf, readFrontier_eq hR] at hh ⊢
            rw [hh, if_pos rfl]
            exact reloadPlan_eq hl prov rows now _ F
    case wsNew n b j =>
      cases b with
      | some i =>
        rw [daemon_rest prov rows now _ inp o l st (.inr hon0)]
        simp only [planWsF, readMainHas_eq hR hi, hs, hv, checkoutV_eq,
          restActions, runAOnRest, runAOn, ACmd.json]
      | none =>
        cases hf : st.frontier with
        | nil =>
          simp only [planWsF, readFrontier_eq hR, hf]
          exact reloadPlan_eq hl prov rows now _ F
        | cons f fs =>
          cases fs with
          | nil =>
            rw [daemon_rest prov rows now _ inp o l st (.inr hon0)]
            simp only [planWsF, readFrontier_eq hR, hf, hs, hv, checkoutV_eq,
              restActions, headWorkspaceOnK, headCheckoutOf]
          | cons g gs =>
            simp only [planWsF, readFrontier_eq hR, hf]
            exact reloadPlan_eq hl prov rows now _ F

theorem other_part : PartSound2 isOther needOther planOtherF := by
  intro prov rows now R st F o l req _hon hl _hi _hR _hF
  cases req with
  | agent c i => exact reloadPlan_eq hl prov rows now _ F
  | other r =>
    cases r with
    | pull n h log => cases rows <;> rfl
    | _ => exact reloadPlan_eq hl prov rows now _ F


/-- All plan observations, retaining the reply as native wire bytes. -/
abbrev WirePlan := Option Mochi.Crash.Batch × List Action × ByteArray

def wirePlan (p : Plan) : WirePlan :=
  (p.batch, p.server, respForB version p.reply)

def planOtherWireF (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : WirePlan :=
  match req with
  | .other (.pull n h log) => (none, [], PullB.reply version n h log S.o S.l)
  | _ => wirePlan (planOtherF prov rows now R req S)

theorem planOtherWireF_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) :
    planOtherWireF prov rows now R req S = wirePlan (planOtherF prov rows now R req S) := by
  cases req with
  | agent c i => rfl
  | other r =>
    cases r <;> try rfl
    case pull n h log => simp [planOtherWireF, wirePlan, planOtherF, PullB.reply_eq]

theorem other_wire_part (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (st F : FState) (o l : ByteArray) (req : ReqB)
    (hon : isOther req = true) (hl : FState.loadB o l = .ok st) (hi : st.Inv)
    (hR : R.Agrees st) (hF : FootOK2 F st (needOther R req)) :
    planOtherWireF prov rows now R req ⟨o, l, .ok F⟩ =
      wirePlan (daemonPlan prov rows now req ⟨o, l, .ok st⟩) := by
  rw [planOtherWireF_eq]
  exact congrArg wirePlan (other_part prov rows now R st F o l req hon hl hi hR hF)

end Mochi.Foot
#print axioms Mochi.Foot.sidesFrom_eq
