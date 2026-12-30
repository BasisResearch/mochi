import Mochi.Impl.Fast.FunctionalFlat
import Mochi.Foot.Iface
import Mochi.Foot.LandState
import Mochi.Impl.Fast.Proof.CliIOF

/-!
# C27-S4-P4: the land planner on a footprint

Read-driven routing and checks used by the landing planner. The original
loaded-state functions remain unchanged; each read-driven function below is
proved equal under `Rd.Agrees`. The full planner's contract is on the board
(`coord/tasks.json`, C27-S4-P4).
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- Dependencies read by the order check, without a loaded change map. -/
def depsRd (R : Rd) (i : ChangeId) : List ChangeId :=
  ((R.obj i).map (·.deps)).getD []

theorem depsRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) : depsRd R = depsOf st := by
  funext i
  simp only [depsRd, depsOf, hR.obj]

/-- The daemon's provenance gate from small fields and object reads. -/
def hotGateRd (R : Rd) : Bool :=
  ordGo (depsRd R) {} R.storeOrder.toList &&
    (Std.HashSet.ofList R.storeOrder.toList).size == R.storeOrder.size

theorem hotGateRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    hotGateRd R = hotGate st := by
  simp only [hotGateRd, hotGate, ordOK, depsRd_eq hR, hR.storeOrder,
    Array.length_toList]

/-- Exact frontier order, as used in the snapshot's dependency list. -/
def frontierRd (R : Rd) : List ChangeId :=
  let depd : Std.HashSet ChangeId := R.main.foldl (fun s i =>
    (depsRd R i).foldl (fun s d => s.insert d) s) {}
  R.main.toList.filter (!depd.contains ·)

theorem frontierRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    frontierRd R = st.frontier := by
  simp only [frontierRd, FState.frontier, hR.main, depsRd_eq hR, depsOf]

/-- Base validation needs the main frontier, not the loaded state. -/
def baseOnRd (R : Rd) : Base → Option ChangeId × Bool
  | .change n => (some n, true)
  | .head fr => (none, decide (fr = frontierRd R))

theorem baseOnRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    baseOnRd R = baseOn st := by
  funext b
  cases b <;> simp only [baseOnRd, baseOn, frontierRd_eq hR]

/-- A reusable exact read view. The finite environment and texts are supplied
by the footprint, so this does not materialize any global map. -/
def headViewRd (R : Rd) (env : Env) (texts : Std.HashMap Nat ByteArray) : FView :=
  ⟨env, R.head, texts⟩

theorem headViewRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) :
    headViewRd R st.env st.texts = st.headView := by
  have hh : R.head = st.head.get := funext hR.head
  exact congrArg (fun get => (⟨st.env, get, st.texts⟩ : FView)) hh

/-- Main snapshots are supplied directly by reads. -/
def changeViewRd (R : Rd) (env : Env) (texts : Std.HashMap Nat ByteArray)
    (i : ChangeId) : FView := ⟨env, R.snap i, texts⟩

theorem changeViewRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    {i : ChangeId} (hi : i ∈ st.main.toList) :
    changeViewRd R st.env st.texts i = st.changeView i := by
  have hh : R.snap i = st.snapAt i := funext (hR.snap i hi)
  exact congrArg (fun get => (⟨st.env, get, st.texts⟩ : FView)) hh


/-! File-line reads need op lookups for the graph's ids only. Flattening does
not query ancestry: those comparisons already determined the supplied graph.
This lets the planner release each file's temporary op map after reading it. -/

/-- Flattening preserves its result if lookups agree on the graph's op list. -/
theorem flatten_ops_eq {E E' : Env} (s : FL)
    (h : ∀ i ∈ s.ops, E.ops[i]? = E'.ops[i]?) : FL.flatten E s = FL.flatten E' s := by
  have hf : ∀ (ids : List Nat) (a : FL.OrdSt),
      (∀ i ∈ ids, E.ops[i]? = E'.ops[i]?) →
      ids.foldlM (FL.ordStep E) a = ids.foldlM (FL.ordStep E') a := by
    intro ids
    induction ids with
    | nil => intro a h; rfl
    | cons i ids ih =>
      intro a h
      have he : FL.ordStep E a i = FL.ordStep E' a i := by
        unfold FL.ordStep
        rw [h i List.mem_cons_self]
      simp only [List.foldlM_cons, he]
      cases FL.ordStep E' a i with
      | none => rfl
      | some a' => exact ih a' fun j hj => h j (List.mem_cons_of_mem i hj)
  have he : FL.order E s = FL.order E' s := by
    unfold FL.order
    rw [hf s.ops {} h]
  unfold FL.flatten
  rw [he]

/-- One file's lines through reads, with only that graph's ops materialized. -/
def fileLinesARd (R : Rd) (r : FRC) : Option (List (Nat × ByteArray)) := do
  let s := r.asLines
  let E : Env := { ops := KeyEnv.buildMap R.op s.ops }
  let ids ← FL.flatten E s
  ids.mapM fun x => (R.text x).map fun b => (x, b)

def fileLinesFunctional (R : Rd) (r : FRC) : Option (List (Nat × ByteArray)) := do
  let ids ← FL.flatRead R.op r.asLines
  ids.mapM fun x => (R.text x).map fun b => (x,b)

@[csimp] theorem fileLinesARd_eq_functional : @fileLinesARd = @fileLinesFunctional := by
  funext R r
  have he := FL.flatRead_eq R.op ({ops := KeyEnv.buildMap R.op r.asLines.ops} : Env) r.asLines
    (fun i hi => (KeyEnv.buildMap_mem R.op hi).symm)
  unfold fileLinesARd fileLinesFunctional
  rw [he]

/-- Exact equality to the existing file-lines read for an agreeing graph.
This does not assume a second invariant or a prebuilt global environment. -/
theorem fileLinesARd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) (f : Nat) :
    fileLinesARd R (v.get (fileKey f)) = v.fileLinesA f := by
  have he : FL.flatten ({ ops := KeyEnv.buildMap R.op (v.get (fileKey f)).asLines.ops } : Env)
      (v.get (fileKey f)).asLines = FL.flatten v.env (v.get (fileKey f)).asLines := by
    apply flatten_ops_eq
    intro i hi
    exact (KeyEnv.buildMap_mem R.op hi).trans (by rw [hv]; exact hR.op i)
  unfold fileLinesARd FView.fileLinesA
  simp only [he]
  have ht' : R.text = fun x => v.texts[x]? := by
    funext x
    rw [ht]
    exact hR.text x
  rw [ht']

def headLinesARd (R : Rd) (f : Nat) : Option (List (Nat × ByteArray)) :=
  fileLinesARd R (R.head (fileKey f))

theorem headLinesARd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (f : Nat) :
    headLinesARd R f = st.headView.fileLinesA f := by
  unfold headLinesARd
  rw [hR.head]
  exact fileLinesARd_eq hR st.headView rfl rfl f

def snapLinesARd (R : Rd) (i : ChangeId) (f : Nat) : Option (List (Nat × ByteArray)) :=
  fileLinesARd R (R.snap i (fileKey f))

theorem snapLinesARd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    {i : ChangeId} (hi : i ∈ st.main.toList) (f : Nat) :
    snapLinesARd R i f = (st.changeView i).fileLinesA f := by
  unfold snapLinesARd
  rw [hR.snap i hi]
  exact fileLinesARd_eq hR (st.changeView i) rfl rfl f


/-! The snapshot object itself can be planned from reads. `snapCore`'s view
parameter is unused by its edit builders; the tree and the per-file lines
are its only observations. Keep the supplied line texts as byte arrays. -/

/-- The edit builders carry a view parameter but do not inspect it. -/
def emptyEditView : FView := ⟨{}, FRC.empty, {}⟩

/-- Snapshot construction parameterized by the key reads of its base. -/
def snapshotWithRd (R : Rd) (get : Path → FRC) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (get treePath).treeOps.toList
  snapCore emptyEditView W cid deps info next rd tops
    (liveOf emptyEditView tops (fun f => fileLinesARd R (get (fileKey f))))
    (fun b f old bytes => b.lineOpsB emptyEditView f (old.map BA.entL) bytes)

/-- The read-driven construction is the existing snapshot object, including
its exact edit order, ids, texts, metadata, reads, and dependency list. -/
theorem snapshotWithRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts)
    (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    snapshotWithRd R v.get W cid deps info next rd = v.snapshotB W cid deps info next rd := by
  rw [← snapshotBA_eq]
  have hl : (fun f => fileLinesARd R (v.get (fileKey f))) = v.fileLinesA :=
    funext (fileLinesARd_eq hR v hv ht)
  unfold snapshotWithRd FView.snapshotBA
  rw [hl]
  rfl

/-- A head snapshot, without a loaded state or environment. -/
def snapshotHeadRd (R : Rd) (W : WorkspaceB) (agent intent : String)
    (rd : List (List String)) : CObj :=
  snapshotWithRd R R.head W R.nextChange (frontierRd R) ⟨agent, intent⟩ R.nextId rd

theorem snapshotHeadRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (W : WorkspaceB) (agent intent : String) (rd : List (List String)) :
    snapshotHeadRd R W agent intent rd =
      st.headView.snapshotB W st.nextChange st.frontier ⟨agent, intent⟩ st.nextId rd := by
  unfold snapshotHeadRd
  have hh : R.head = st.head.get := funext hR.head
  rw [hh, hR.nextChange, hR.nextId, frontierRd_eq hR]
  exact snapshotWithRd_eq hR st.headView rfl rfl W _ _ _ _ rd

/-- A snapshot on an older landed base. -/
def snapshotOnRd (R : Rd) (i : ChangeId) (W : WorkspaceB) (agent intent : String)
    (rd : List (List String)) : CObj :=
  snapshotWithRd R (R.snap i) W R.nextChange [i] ⟨agent, intent⟩ R.nextId rd

theorem snapshotOnRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    {i : ChangeId} (hi : i ∈ st.main.toList) (W : WorkspaceB) (agent intent : String)
    (rd : List (List String)) :
    snapshotOnRd R i W agent intent rd =
      (st.changeView i).snapshotB W st.nextChange [i] ⟨agent, intent⟩ st.nextId rd := by
  unfold snapshotOnRd
  have hh : R.snap i = st.snapAt i := funext (hR.snap i hi)
  rw [hh, hR.nextChange, hR.nextId]
  exact snapshotWithRd_eq hR (st.changeView i) rfl rfl W _ _ _ _ rd


/-! P4's proof merge, from the same per-file read interface. -/

def viewLiveRd (get : Path → FRC) : Option (List (Tree.Inode × List String)) :=
  let tops := (get treePath).treeOps.toList
  (TreeK.flatten ⟨tops⟩).map (liveFiles tops)

theorem viewLiveRd_eq (v : FView) : viewLiveRd v.get = viewLive v := rfl

def linesAtLRd (R : Rd) (get : Path → FRC) (lf : Option (List (Tree.Inode × List String)))
    (p : List String) : Option (List (Nat × Bytes)) :=
  lf.bind fun lf => (lf.find? (·.2 == p)).bind fun (f, _) =>
    (fileLinesARd R (get (fileKey f))).map (·.map BA.entL)

theorem linesAtLRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts)
    (lf : Option (List (Tree.Inode × List String))) (p : List String) :
    linesAtLRd R v.get lf p = linesAtL v lf p := by
  have he : (fun f => (fileLinesARd R (v.get (fileKey f))).map (·.map BA.entL)) = v.fileLines := by
    funext f
    rw [fileLinesARd_eq hR v hv ht, ← fileLines_A]
  unfold linesAtLRd linesAtL
  exact congrArg (fun lines => lf.bind fun lf =>
    (lf.find? (·.2 == p)).bind fun (f, _) => lines f) he

def p4StepRd (R : Rd) (base main : Path → FRC)
    (lb0 lm0 : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  let p := x.1
  if !Search.isLeanPath p then (x, []) else
  match linesAtLRd R base lb0 p, linesAtLRd R main lm0 p with
  | some lb, some lm =>
    if lb == lm then (x, []) else
    let bytes := x.2.toList
    let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
    let cs := contested lb lm lw p
    if cs.isEmpty then (x, []) else
    ((p, (joinLines (replaceDecls lw cs)).toByteArray), cs.map fun tc => (p, nameStr tc.1.name))
  | _, _ => (x, [])

theorem p4StepRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (base main : FView) (hb : base.env = st.env) (hm : main.env = st.env)
    (htb : base.texts = st.texts) (htm : main.texts = st.texts)
    (lb0 lm0 : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    p4StepRd R base.get main.get lb0 lm0 x = p4StepB base main lb0 lm0 x := by
  unfold p4StepRd p4StepB
  dsimp only
  simp only [linesAtLRd_eq hR base hb htb, linesAtLRd_eq hR main hm htm]
  cases linesAtL base lb0 x.1 <;> cases linesAtL main lm0 x.1 <;> rfl

def p4RebaseRd (R : Rd) (base main : Path → FRC) (W : WorkspaceB) :
    WorkspaceB × List (List String × String) :=
  let r := W.map (p4StepRd R base main (viewLiveRd base) (viewLiveRd main))
  (r.map (·.1), r.flatMap (·.2))

theorem p4RebaseRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (base main : FView) (hb : base.env = st.env) (hm : main.env = st.env)
    (htb : base.texts = st.texts) (htm : main.texts = st.texts) (W : WorkspaceB) :
    p4RebaseRd R base.get main.get W = p4RebaseB base main W := by
  have he : p4StepRd R base.get main.get (viewLive base) (viewLive main) =
      p4StepB base main (viewLive base) (viewLive main) :=
    funext (p4StepRd_eq hR base main hb hm htb htm _ _)
  unfold p4RebaseRd p4RebaseB
  simp only [viewLiveRd_eq, he]

/-- P4 before a landing, reading the base and head directly. -/
def p4OnRd (R : Rd) (files : WorkspaceB) (on : Option ChangeId) :
    WorkspaceB × List (List String × String) :=
  match on with
  | some i => if R.main.contains i then p4RebaseRd R (R.snap i) R.head files else (files, [])
  | none => (files, [])

theorem p4OnRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (files : WorkspaceB) (on : Option ChangeId) : p4OnRd R files on = p4OnB st files on := by
  cases on with
  | none => rfl
  | some i =>
    have hc : R.main.contains i = st.mainSet.contains i := by
      apply Bool.eq_iff_iff.2
      rw [hR.main]
      exact (by simpa using (hi.mainSet i).symm)
    simp only [p4OnRd, p4OnB, hc]
    split
    · next hm =>
      have hs : R.snap i = st.snapAt i := funext (hR.snap i ((hi.mainSet i).1 hm))
      have hh : R.head = st.head.get := funext hR.head
      rw [hs, hh]
      exact p4RebaseRd_eq hR (st.changeView i) st.headView rfl rfl rfl rfl files
    · rfl


/-! Rendered snapshots for the retry check. Only candidate metadata is read
until agent, intent, and dependencies match; then render that candidate. -/

def viewFilesRd (R : Rd) (get : Path → FRC) : Option WorkspaceB :=
  let tops := (get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun x => (fileLinesARd R (get (fileKey x.1))).map fun ls =>
      (x.2, joinBA (ls.map (·.2)))).map mkWorkspaceB

theorem viewFilesRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) :
    viewFilesRd R v.get = viewFilesB v := by
  rw [← viewFilesBA_eq]
  unfold viewFilesRd viewFilesBA
  simp only [fileLinesARd_eq hR v hv ht]
  cases TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ <;> rfl

/-- Retry recognition after the legacy prefix callback has supplied P4's
pre-landing state. The current store's candidate view comes from reads. -/
def p4LandedOnRd (R : Rd) (s0 : Option FState) (i : ChangeId) (b : Base)
    (files : WorkspaceB) : Bool :=
  match s0 with
  | some s0 =>
    let pr := p4OnB s0 files (baseOn s0 b).1
    !pr.2.isEmpty && (match viewFilesRd R (R.snap i) with
      | some F => eqWB F (mkWorkspaceB pr.1)
      | none => false)
  | none => false

theorem p4LandedOnRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    {i : ChangeId} (hi : i ∈ st.main.toList) (s0 : Option FState) (b : Base) (files : WorkspaceB) :
    p4LandedOnRd R s0 i b files = p4LandedOnB st s0 i b files := by
  have hs : R.snap i = st.snapAt i := funext (hR.snap i hi)
  have he : viewFilesRd R (R.snap i) = viewFilesB (st.changeView i) := by
    rw [hs]
    exact viewFilesRd_eq hR (st.changeView i) rfl rfl
  unfold p4LandedOnRd p4LandedOnB
  simp only [he]
  cases s0 <;> rfl

/-- The existing retry candidate search, over reads. The prefix callback is
kept explicit so its fallback is evaluated only for a matching candidate. -/
def priorLandingRd (R : Rd) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : WorkspaceB) : Option ChangeId :=
  let W := mkWorkspaceB files
  R.main.toList.find? fun i => match R.obj i with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b &&
        (match viewFilesRd R (R.snap i) with
         | some F => eqWB F W || (p4ShapeB F W && p4LandedOnRd R (pre i) i b files)
         | none => false)
    | none => false

theorem find_congr_mem {α : Type} (p q : α → Bool) : ∀ L : List α,
    (∀ x ∈ L, p x = q x) → L.find? p = L.find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x List.mem_cons_self]
    rw [find_congr_mem p q xs fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem priorLandingRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (pre : ChangeId → Option FState) (ag it : String) (b : Base) (files : WorkspaceB) :
    priorLandingRd R pre ag it b files = priorLandingWB st pre ag it b files := by
  unfold priorLandingRd priorLandingWB
  rw [hR.main]
  apply find_congr_mem
  intro i hi
  have hs : R.snap i = st.snapAt i := funext (hR.snap i hi)
  have he : viewFilesRd R (R.snap i) = viewFilesB (st.changeView i) := by
    rw [hs]
    exact viewFilesRd_eq hR (st.changeView i) rfl rfl
  rw [hR.obj i]
  cases st.changes[i]? with
  | none => rfl
  | some c =>
    simp only [he, p4LandedOnRd_eq hR hi]
    cases viewFilesB (st.changeView i) <;> rfl


/-! Import reads and typed-field checks use rendered files, not a loaded state. -/

def fileAtRd (R : Rd) (get : Path → FRC) (p : List String) : Option (List Bytes) :=
  (linesAtLRd R get (viewLiveRd get) p).map (·.map (·.2))

def readCache (R : Rd) (get : Path → FRC) : FileCache :=
  let fs := Thunk.mk fun _ => (viewLiveRd get).getD []
  ⟨fs, PathCache.contents fs (fun f => ((fileLinesARd R (get (fileKey f))).map (·.map BA.entL)).map (·.map (·.2)))⟩

theorem readCache_lookup (R : Rd) (get : Path → FRC) : (readCache R get).lookup = fileAtRd R get := by
  funext p
  simp only [readCache, FileCache.lookup, PathCache.contents_eq, Thunk.get, fileAtRd, linesAtLRd]
  cases viewLiveRd get with
  | none => rfl
  | some fs =>
    simp only [Option.getD_some, Option.bind_some]
    cases fs.find? (·.2 == p) <;> rfl


theorem fileAtRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) (p : List String) :
    fileAtRd R v.get p = fileAt v p := by
  unfold fileAtRd
  rw [viewLiveRd_eq, linesAtLRd_eq hR v hv ht]
  unfold linesAtL viewLive fileAt
  dsimp only
  cases he : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => simp only [Option.map_none, Option.bind_none]
  | some t =>
    simp only [Option.map_some, Option.bind_some]
    cases (liveFiles (v.get treePath).treeOps.toList t).find? (·.2 == p) <;> rfl

def viewBytesRd (R : Rd) (get : Path → FRC) (p : List String) : Option Bytes :=
  (fileAtRd R get p).map joinLines

theorem readCacheBytes_eq (R : Rd) (get : Path → FRC) :
    Agent.cacheBytes (readCache R get) = viewBytesRd R get := by
  funext p
  unfold Agent.cacheBytes viewBytesRd
  rw [readCache_lookup]


theorem viewBytesRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) (p : List String) :
    viewBytesRd R v.get p = viewBytes v p := by
  unfold viewBytesRd viewBytes
  rw [fileAtRd_eq hR v hv ht]

def viewFieldsRd (R : Rd) (get : Path → FRC) (p : List String) : Option Fields.Fs :=
  match fileAtRd R get p with
  | none => some []
  | some ls => typedFields p (joinLines ls)

theorem readCacheFields_eq (R : Rd) (get : Path → FRC) :
    Agent.cacheFields (readCache R get) = viewFieldsRd R get := by
  funext p
  unfold Agent.cacheFields viewFieldsRd
  rw [readCache_lookup] <;> rfl


theorem viewFieldsRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) (p : List String) :
    viewFieldsRd R v.get p = viewFields v p := by
  unfold viewFieldsRd viewFields
  rw [fileAtRd_eq hR v hv ht]
  cases fileAt v p <;> rfl

def typedPathsRd (R : Rd) (get : Path → FRC) (files : WorkspaceB) : List (List String) :=
  ((files.map (·.1) ++ ((viewFilesRd R get).getD []).map (·.1)).filter
    fun p => (typedKind p).isSome || isBoard p).eraseDups

theorem typedPathsRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) (files : WorkspaceB) :
    typedPathsRd R v.get files = typedPathsB v files := by
  unfold typedPathsRd typedPathsB
  rw [viewFilesRd_eq hR v hv ht]

def fieldStatusWithRd (R : Rd) (base main : Path → FRC) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  -- the board only when both sides changed it: what could conflict (and it is large)
  let both := fun (p : List String) =>
    let bb := viewBytesRd R base p
    (files.lookup p).map ByteArray.toList != bb && viewBytesRd R main p != bb
  let ps := (typedPathsRd R main files).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match viewFieldsRd R base p, viewFieldsRd R main p,
        (match (files.lookup p).map ByteArray.toList with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (viewBytesRd R base p)) (txt (viewBytesRd R main p)) (txt ((files.lookup p).map ByteArray.toList))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)

/-- Reuse each view's lazy path/content index across the loop. -/
def fieldStatusWithRdM (R : Rd) (base main : Path → FRC) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  -- the board only when both sides changed it: what could conflict (and it is large)
  let bc := readCache R base
  let hc := readCache R main
  let both := fun (p : List String) =>
    let bb := Agent.cacheBytes bc p
    (files.lookup p).map ByteArray.toList != bb && Agent.cacheBytes hc p != bb
  let ps := (typedPathsRd R main files).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match Agent.cacheFields bc p, Agent.cacheFields hc p,
        (match (files.lookup p).map ByteArray.toList with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (Agent.cacheBytes bc p)) (txt (Agent.cacheBytes hc p)) (txt ((files.lookup p).map ByteArray.toList))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)

@[csimp] theorem fieldStatusWithRd_eq_M : @fieldStatusWithRd = @fieldStatusWithRdM := by
  funext R base main files
  unfold fieldStatusWithRdM
  simp only [readCacheBytes_eq, readCacheFields_eq] <;> rfl


set_option maxHeartbeats 2000000 in
theorem fieldStatusWithRd_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (on : Option ChangeId) (files : WorkspaceB) :
    fieldStatusWithRd R (match on with | some i => st.snapAt i | none => st.head.get)
      st.head.get files = fieldStatusB st on files := by
  have hbh (p : List String) : viewBytesRd R st.head.get p = viewBytes st.headView p :=
    viewBytesRd_eq hR st.headView rfl rfl p
  have hfh (p : List String) : viewFieldsRd R st.head.get p = viewFields st.headView p :=
    viewFieldsRd_eq hR st.headView rfl rfl p
  have hph : typedPathsRd R st.head.get files = typedPathsB st.headView files :=
    typedPathsRd_eq hR st.headView rfl rfl files
  cases on with
  | none =>
    unfold fieldStatusWithRd fieldStatusB
    dsimp only
    simp only [hbh, hfh, hph]
    rfl
  | some i =>
    have hbi (p : List String) : viewBytesRd R (st.snapAt i) p = viewBytes (st.changeView i) p :=
      viewBytesRd_eq hR (st.changeView i) rfl rfl p
    have hfi (p : List String) : viewFieldsRd R (st.snapAt i) p = viewFields (st.changeView i) p :=
      viewFieldsRd_eq hR (st.changeView i) rfl rfl p
    unfold fieldStatusWithRd fieldStatusB
    dsimp only
    simp only [hbh, hfh, hph, hbi, hfi]
    rfl


/-- Complete the snapshot read outside `main` with the loader's empty view.
The original `Rd.snap` agreement deliberately only covers landed changes. -/
def landSnapRd (R : Rd) (i : ChangeId) (p : Path) : FRC :=
  if R.main.contains i then R.snap i p else FRC.empty p

theorem landSnapRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (i : ChangeId) (p : Path) : landSnapRd R i p = st.snapAt i p := by
  unfold landSnapRd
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

def baseGetRd (R : Rd) : Option ChangeId → Path → FRC
  | none => R.head
  | some i => landSnapRd R i

theorem baseGetRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (on : Option ChangeId) : baseGetRd R on =
      (match on with | some i => st.changeView i | none => st.headView).get := by
  funext p
  cases on with
  | none => exact hR.head p
  | some i => exact landSnapRd_eq hR hi i p

def fieldStatusRd (R : Rd) (on : Option ChangeId) (files : WorkspaceB) :=
  fieldStatusWithRd R (baseGetRd R on) R.head files

theorem fieldStatusRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (on : Option ChangeId) (files : WorkspaceB) : fieldStatusRd R on files = fieldStatusB st on files := by
  unfold fieldStatusRd
  have hh : R.head = st.head.get := funext hR.head
  rw [baseGetRd_eq hR hi, hh]
  have he := fieldStatusWithRd_eq hR on files
  cases on <;> exact he

def buildReadsRd (R : Rd) (inp : Input) (files : WorkspaceB) (on : Option ChangeId)
    (rd : List (List String)) : List (List String) :=
  replacedReads (baseGetRd R on treePath).treeOps.toList (R.head treePath).treeOps.toList (fileAtRd R (baseGetRd R on)) (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRootsB (fileAtRd R (baseGetRd R on)) files) rd

/-- Reuse each view's lazy path/content index across the loop. -/
def buildReadsRdM (R : Rd) (inp : Input) (files : WorkspaceB) (on : Option ChangeId)
    (rd : List (List String)) : List (List String) :=
  let vc := readCache R (baseGetRd R on)
  replacedReads (baseGetRd R on treePath).treeOps.toList (R.head treePath).treeOps.toList vc.lookup (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRootsB vc.lookup files) rd

@[csimp] theorem buildReadsRd_eq_M : @buildReadsRd = @buildReadsRdM := by
  funext R inp files on rd
  unfold buildReadsRdM
  simp only [readCache_lookup] <;> rfl


theorem buildReadsRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (inp : Input) (files : WorkspaceB) (on : Option ChangeId) (rd : List (List String)) :
    buildReadsRd R inp files on rd = buildReadsB inp files st on rd := by
  unfold buildReadsRd buildReadsB
  rw [baseGetRd_eq hR hi, hR.head treePath]
  have he : fileAtRd R (match on with | some i => st.changeView i | none => st.headView).get =
      fileAt (match on with | some i => st.changeView i | none => st.headView) := by
    funext p
    cases on with
    | none => exact fileAtRd_eq hR st.headView rfl rfl p
    | some i => exact fileAtRd_eq hR (st.changeView i) rfl rfl p
  rw [he]
  cases on <;> rfl

/-- Refuse the same unresolved file and tree conflicts as the current planner.
Only a file's cleanliness is needed, so the texts remain byte arrays. -/
def undecidedRd (R : Rd) (on : Option ChangeId) (named : List String) : List (Nat × List String) :=
  match on with
  | none => []
  | some n =>
    let get := baseGetRd R (some n)
    let tops := (get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    (fs.filter fun (f, _) => (fileLinesARd R (get (fileKey f))).isNone && !named.contains s!"F{f}") ++
    ((treeConflicts tops).eraseDups.filter fun f => !named.contains s!"F{f}").map fun f =>
      (f, (lastPath tops (tops.length + 1) f).getD [])

theorem undecidedRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (on : Option ChangeId) (named : List String) : undecidedRd R on named = undecided st on named := by
  cases on with
  | none => rfl
  | some i =>
    have he (f : Nat) :
        (fileLinesARd R (st.snapAt i (fileKey f))).isNone = ((st.changeView i).fileLines f).isNone := by
      have hlines : fileLinesARd R (st.snapAt i (fileKey f)) = (st.changeView i).fileLinesA f :=
        fileLinesARd_eq hR (st.changeView i) rfl rfl f
      rw [hlines, fileLines_A]
      simp only [Option.isNone_map]
    have hg : baseGetRd R (some i) = st.snapAt i :=
      funext (landSnapRd_eq hR hi i)
    unfold undecidedRd undecided
    dsimp only
    rw [hg]
    simp only [he]
    rfl


/-! The new-object snapshot branch emits only the snapshot object and its
records. It does not need to construct the next global state to emit them. -/

def snapshotActionsRd (o : CObj) (on : Option ChangeId) : List Action :=
  let recs : List (Record Cli.Hash) := [.submit (objHash (cobjC.enc o))] ++
    (if on.isNone then [.land o.id] else [])
  [.append objFile (frame (cobjC.enc o)),
   .append logFile (writeRecords Codec.bytes recs),
   say s!"change {o.id}{if on.isNone then " landed" else " submitted"}\n"]

theorem submit_exists_of_fresh (st : FState) (o : CObj)
    (hc : st.changes.contains o.id = false) : ∃ s, st.submit o = some s := by
  unfold FState.submit
  rw [hc]
  exact ⟨_, rfl⟩

theorem land_exists_of_ready (st : FState) (i : ChangeId) (o : CObj)
    (hc : st.changes[i]? = some o) (hm : st.mainSet.contains i = false)
    (hd : o.deps.all st.mainSet.contains = true) : ∃ s, st.land i = some s := by
  unfold FState.land
  rw [hc]
  simp only [bind, Option.bind, hm, Bool.false_eq_true, ↓reduceIte, hd, Bool.not_true]
  exact ⟨_, rfl⟩

theorem nextChange_fresh {st : FState} (hi : st.Inv) :
    st.changes.contains st.nextChange = false := by
  cases he : st.changes.contains st.nextChange with
  | false => rfl
  | true => exact (Nat.lt_irrefl _ (hi.chg_lt he)).elim

theorem nextChange_not_main {st : FState} (hi : st.Inv) :
    st.mainSet.contains st.nextChange = false := by
  cases he : st.mainSet.contains st.nextChange with
  | false => rfl
  | true =>
    have hc := hi.mainReg _ ((hi.mainSet _).1 he)
    rw [nextChange_fresh hi] at hc
    cases hc

theorem frontier_all_main {st : FState} (hi : st.Inv) :
    st.frontier.all st.mainSet.contains = true := by
  apply List.all_eq_true.2
  intro i hiF
  exact (hi.mainSet i).2 ((FState.mem_frontier st i).1 hiF).1

theorem get_lookup_eq (s : FObjs) (h : Cli.Hash) : s.get h = s.objs.lookup h := by
  rcases s with ⟨objs⟩
  induction objs with
  | nil => rfl
  | cons p objs ih =>
    obtain ⟨k,b⟩ := p
    have he : (@BEq.beq Cli.Hash instBEqOfDecidableEq h k) = (h == k) := by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq]
    change @List.lookup _ _ instBEqOfDecidableEq h objs = objs.lookup h at ih
    change (match @BEq.beq Cli.Hash instBEqOfDecidableEq h k with
      | true => some b | false => @List.lookup _ _ instBEqOfDecidableEq h objs) =
      (match h == k with | true => some b | false => objs.lookup h)
    rw [he]
    cases h == k with
    | false => exact ih
    | true => rfl

/-- A submitted snapshot that can land, without evaluating the new snapshot maps. -/
theorem snapshot_submit_ready {st st1 : FState} (hi : st.Inv) {o : CObj}
    (hid : o.id = st.nextChange) (hd : o.deps = st.frontier)
    (hs : st.submit o = some st1) : ∃ st2, st1.land st.nextChange = some st2 := by
  have facts := submit_facts hs
  apply land_exists_of_ready st1 st.nextChange o
  · rw [facts.changes, ← hid]
    exact Std.HashMap.getElem?_insert_self
  · rw [facts.mainSet]
    exact nextChange_not_main hi
  · rw [hd, facts.mainSet]
    exact frontier_all_main hi


theorem putObj_of_absent (st : FState) (o : CObj)
    (hh : st.objs.get (objHash (cobjC.enc o)) = none) :
    st.objs.putObj cobjC o = some (objHash (cobjC.enc o),
      ⟨(objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: st.objs.objs⟩) := by
  unfold FObjs.putObj FObjs.put
  rw [hh]

/-- The append actions on head, when its object is not already in the store.
The collision-or-duplicate-object case remains available to the byte-store
fallback; no assumption about the hash function's collision resistance is used. -/
theorem headSnapshot_actions_eq {st : FState} (hi : st.Inv) (W : WorkspaceB)
    (ag it : String) (rd : List (List String))
    (hh : st.objs.get (objHash (cobjC.enc
      (st.headView.snapshotB W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd))) = none) :
    (st.doSnapshotB W none ag it rd).map (·.2) =
      .ok (snapshotActionsRd
        (st.headView.snapshotB W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd) none) := by
  let o := st.headView.snapshotB W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd
  let objs : FObjs := ⟨(objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: st.objs.objs⟩
  let s0 : FState := { st with objs }
  have h0 : s0.Inv := hi.with_ol objs st.log
  have hid : o.id = s0.nextChange := rfl
  have hd : o.deps = s0.frontier := rfl
  have hc : s0.changes.contains o.id = false := by rw [hid]; exact nextChange_fresh h0
  obtain ⟨s1, hs⟩ := submit_exists_of_fresh s0 o hc
  obtain ⟨s2, hland⟩ := snapshot_submit_ready h0 hid hd hs
  have hp := putObj_of_absent st o hh
  change st.objs.putObj cobjC o = some (objHash (cobjC.enc o), objs) at hp
  dsimp only [o, s0] at hp hs hland
  unfold FState.doSnapshotB
  simp only [pure, Except.pure, bind, Except.bind, Option.isNone_none,
    ↓reduceIte, List.cons_append, List.nil_append, hp, hs, hland]
  rfl


/-- Exact append actions for a snapshot submitted on a landed older base. -/
theorem onSnapshot_actions_eq {st : FState} (hi : st.Inv) (W : WorkspaceB)
    (i : ChangeId) (hm : st.mainSet.contains i = true)
    (ag it : String) (rd : List (List String))
    (hh : st.objs.get (objHash (cobjC.enc
      ((st.changeView i).snapshotB W st.nextChange [i] ⟨ag, it⟩ st.nextId rd))) = none) :
    (st.doSnapshotB W (some i) ag it rd).map (·.2) =
      .ok (snapshotActionsRd
        ((st.changeView i).snapshotB W st.nextChange [i] ⟨ag, it⟩ st.nextId rd) (some i)) := by
  let o := (st.changeView i).snapshotB W st.nextChange [i] ⟨ag, it⟩ st.nextId rd
  let objs : FObjs := ⟨(objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: st.objs.objs⟩
  let s0 : FState := { st with objs }
  have h0 : s0.Inv := hi.with_ol objs st.log
  have hid : o.id = s0.nextChange := rfl
  have hc : s0.changes.contains o.id = false := by rw [hid]; exact nextChange_fresh h0
  obtain ⟨s1, hs⟩ := submit_exists_of_fresh s0 o hc
  have hp := putObj_of_absent st o hh
  change st.objs.putObj cobjC o = some (objHash (cobjC.enc o), objs) at hp
  dsimp only [o, s0] at hp hs
  unfold FState.doSnapshotB
  simp only [hm, ↓reduceIte, pure, Except.pure, bind, Except.bind,
    Option.isNone_some, List.append_nil, hp, hs]
  rfl

def snapshotObjRd (R : Rd) (W : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : CObj :=
  snapshotWithRd R (baseGetRd R on) W R.nextChange
    (match on with | none => frontierRd R | some i => [i]) ⟨ag, it⟩ R.nextId rd

theorem snapshotObjRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapshotObjRd R W on ag it rd =
      (match on with | some i => st.changeView i | none => st.headView).snapshotB
        W st.nextChange (match on with | none => st.frontier | some i => [i]) ⟨ag, it⟩ st.nextId rd := by
  unfold snapshotObjRd
  rw [baseGetRd_eq hR hi, hR.nextChange, hR.nextId, frontierRd_eq hR]
  cases on with
  | none => exact snapshotWithRd_eq hR st.headView rfl rfl W _ _ _ _ rd
  | some i => exact snapshotWithRd_eq hR (st.changeView i) rfl rfl W _ _ _ _ rd

theorem obj_absent_of_hasObj_false {R : Rd} {st : FState} (hR : R.Agrees st)
    (h : Cli.Hash) (hh : R.hasObj h = false) : st.objs.get h = none := by
  rw [get_lookup_eq]
  have he := (hR.hasObj h).symm.trans hh
  cases hx : st.objs.objs.lookup h with
  | none => rfl
  | some b => simp [hx] at he

/-- `none` explicitly selects the byte-store fallback for an already present
hash; it does not guess whether equal hashes contain equal object bytes. -/
def trySnapshotActionsRd (R : Rd) (W : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : Option (Except String (List Action)) :=
  if on.any (fun i => !R.main.contains i) then
    some (.error s!"change {on.getD 0} has not landed")
  else
    let o := snapshotObjRd R W on ag it rd
    if R.hasObj (objHash (cobjC.enc o)) then none
    else some (.ok (snapshotActionsRd o on))


/-- The fast selector returns exactly the existing snapshot's actions or
error. `none` only defers to the byte-store path for a present object hash. -/
theorem trySnapshotActionsRd_sound {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv)
    (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (result : Except String (List Action))
    (hr : trySnapshotActionsRd R W on ag it rd = some result) :
    (st.doSnapshotB W on ag it rd).map (·.2) = result := by
  have hmain (i : ChangeId) : R.main.contains i = st.mainSet.contains i := by
    apply Bool.eq_iff_iff.2
    rw [hR.main]
    exact (by simpa using (hi.mainSet i).symm)
  cases on with
  | none =>
    have ho : snapshotObjRd R W none ag it rd =
        st.headView.snapshotB W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd :=
      snapshotObjRd_eq hR hi W none ag it rd
    unfold trySnapshotActionsRd at hr
    simp only [Option.any, Bool.false_eq_true, ↓reduceIte, ho] at hr
    split at hr
    · cases hr
    · next hh =>
      have ha := obj_absent_of_hasObj_false hR _ (Bool.eq_false_iff.2 hh)
      exact (headSnapshot_actions_eq hi W ag it rd ha).trans (Option.some.inj hr)
  | some i =>
    by_cases hm : st.mainSet.contains i = true
    · have hmR : R.main.contains i = true := (hmain i).trans hm
      have ho : snapshotObjRd R W (some i) ag it rd =
          (st.changeView i).snapshotB W st.nextChange [i] ⟨ag, it⟩ st.nextId rd :=
        snapshotObjRd_eq hR hi W (some i) ag it rd
      unfold trySnapshotActionsRd at hr
      simp only [Option.any, hmR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ho] at hr
      split at hr
      · cases hr
      · next hh =>
        have ha := obj_absent_of_hasObj_false hR _ (Bool.eq_false_iff.2 hh)
        exact (onSnapshot_actions_eq hi W i hm ag it rd ha).trans (Option.some.inj hr)
    · have hmF : st.mainSet.contains i = false := Bool.eq_false_iff.2 hm
      have hmR : R.main.contains i = false := (hmain i).trans hmF
      unfold trySnapshotActionsRd at hr
      simp only [Option.any, hmR, Bool.not_false, ↓reduceIte, Option.getD_some] at hr
      have he := Option.some.inj hr
      apply Eq.trans _ he
      simp [FState.doSnapshotB, hmF, Except.map, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind]

end Mochi.Foot
