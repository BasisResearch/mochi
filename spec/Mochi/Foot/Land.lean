import Mochi.Foot.LandView
import Mochi.Impl.Fast.Proof.StoreStable
import Mochi.Foot.Build
import Mochi.Impl.Fast.Proof.CliIOF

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

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-!
## The plan itself

The reads above answer what the land path asks outside one key or one change
(`Rd.baseOn`, `Rd.frontier`, `Rd.hotGate`, `Rd.viewFiles_any_eq`). What follows
is the plan.

A land request is planned on the reads `Rd` and a footprint state `F`
(`Parts2.planR`: `planF prov rows now R req ⟨o, l, .ok (build R (need R req))⟩`),
and must plan what `daemonPlan` plans on the loaded state (`PartSound2`).

## The object store the footprint does not carry

`FootOK2.objs` fixes only *presence* (`isSome`), and P3's builder meets it with
an inventory of empty payloads (`buildWithInventory`: `objs := hashes.map (h,
ByteArray.empty)`). The land path reads object *values* at two places:

* the snapshot's object write, `FObjs.put` (`Fast/Store.lean`), which compares
  the bytes already stored under the new object's hash, and
* the retry check's pre-landing replay, `preSt` (`Impl/Agent/Cli.lean`), which
  replays the log prefix on `{default with objs := st.objs}`.

`objs_not_determined` and `put_not_determined` below show that `FootOK2` leaves
both free: a store with one object and the footprint built for it differ on the
object's bytes, and `FObjs.put` of those bytes refuses on the footprint and
succeeds on the store. So no footprint planner that reads `F.objs` by value can
be proved sound from `FootOK2` alone.

`objsOfB` closes this without touching the interface: the planner is given the
store's own bytes in the snapshot (`SnapB.o`, the daemon's mapped objects
file), and `objsOfB_load` proves the object table read from them *is* the
loaded state's (`FState.loadB`'s own prefix, before any replay). `planLandF`
plans on the footprint with that table in place, so `preSt` and `FObjs.put`
agree with the loaded state's (`preSt_objs`).

## What `land_part` still needs from the interface

`land_part` is **not** proved here. `planLandF_onState` closes the gap between
this planner and the daemon's on the loaded state, so what is left is the
footprint against the state; three things in the interface stand in the way.
The board cannot be landed while `coord/tasks.json` is conflicted, so they are
in the workspace's `BOARD-PENDING.md` (C27-S4-P4, Q1 to Q3) for the
integrator:

1. the objects above: closed here by `objsOfB`, at the price of the objects'
   index; an `objAt : Cli.Hash -> Option ByteArray` read in `Rd` (P1 already
   maps that file) would close it with nothing resident.
2. `ReplySound2` is about the reads **after** the landing (`R2.Agrees st2`),
   and a planner part is given only the reads before it, so the hypothesis
   `hR` cannot be instantiated: `planLandF` has no way to build `R2` without
   P8's extension (`AfterSound`). It passes `Rd.ofState F2` meanwhile.
3. `Need` names changes and keys; `FootOK2` then asks for each named change's
   snapshot at each named key, and gives a line's text only through a named
   change. A land renders the whole base and head views, so every writer of
   every live key has to be named, and a land on the head has to name every
   landed change as well (`baseOn` and `FState.frontier` read every landed
   change's dependencies). On Cove that is 16,894 changes by about 2,000 keys
   of snapshots. The reads at the top of this file answer both from `Rd`
   instead (`Rd.frontier_eq`, `Rd.baseOn_eq` for the frontier;
   `Rd.viewFiles_any_eq` for a change's files), so a planner built on them
   needs neither `main` nor those snapshots in its `Need`. `planLandF` below
   still plans those steps on the footprint and so names them; moving it onto
   those reads is the next step, and it needs no interface change.
-/


/-! ## The object table from the objects file -/

/-- The store's object table, from the objects file alone: the prefix of
`FState.loadB` that runs before the log is replayed. -/
def objsOfB (ob : ByteArray) : Option FObjs :=
  let (objs, oend) := readFramesB ob 0
  if oend == ob.size then objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {} else none

/-- **The object table read from the bytes is the loaded state's.** -/
theorem objsOfB_load {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) :
    objsOfB ob = some st.objs := by
  unfold FState.loadB at h
  unfold objsOfB
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rcases hf : readFramesB ob 0 with ⟨objs, oend⟩
  rw [hf] at h
  simp only at h
  split at h
  · next he =>
    simp only [he, ↓reduceIte]
    cases hp : objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) ({} : FObjs) with
    | none => rw [hp] at h; cases h
    | some os =>
      rw [hp] at h
      simp only [Option.some.injEq]
      rcases hr : readRecords Codec.bytes lb.toList with ⟨rs, ok⟩
      rw [hr] at h
      simp only at h
      split at h
      · split at h
        · next rs' hrs =>
          exact (FState.foldlM_replay_objs h).symm
        · cases h
      · cases h
  · cases h

/-! ## What `preSt` reads -/

/-- `preSt` is a function of the log and the object table alone. -/
theorem preSt_objs {F st : FState} (hl : F.log = st.log) (ho : F.objs = st.objs) (i : ChangeId) :
    preSt F i = preSt st i := by
  unfold preSt; rw [hl, ho]

/-! ## What `FootOK2` leaves free: the objects' bytes

`oneObjState` below is a store holding one object; P3's builder makes a
footprint for it holding the same hash with no bytes (`buildWithInventory`),
and the contract between them (`FootOK2`) holds for every `Need`. -/

/-! ## A store holding one object

`Foot/BuildAudit.lean` (P3) records the same store for the inventory question,
but that file is not on every `main` (a re-creating landing dropped it; it is
absent at change 616), so the fixture is repeated here under its own names
rather than imported. -/

/-- A store whose objects file holds one object and whose log is empty. -/
def oneObjState (b : Bytes) : FState :=
  { (default : FState) with objs := ⟨[(objHash b, b.toByteArray)]⟩ }

/-- Loading accepts an object no record names. -/
theorem oneObj_load (b : Bytes) :
    FState.loadB (frame b).toByteArray ByteArray.empty = .ok (oneObjState b) := by
  rw [loadB_eq]
  simp only [BA.toList_toByteArray]
  have he : ByteArray.empty.toList = [] := by rw [BA.toList_eq]; rfl
  rw [he]
  have hf : readFrames [] = ([], []) := readFrames_none rfl
  have hr : readRecords Codec.bytes [] = (some [], true) := by
    simp [readRecords, hf]
  have hp : FObjs.put b {} = some (objHash b, ⟨[(objHash b, b.toByteArray)]⟩) := by
    simp [FObjs.put, FObjs.get, List.lookup]
  unfold FState.load
  rw [readFrames_frame, hr]
  simp only [List.isEmpty_nil, ↓reduceIte,
    List.foldlM_cons, List.foldlM_nil, hp, Option.map_some]
  rfl

/-- The store invariant holds of it. -/
theorem oneObj_inv (b : Bytes) : (oneObjState b).Inv :=
  FState.inv_empty.with_ol _ []

theorem lookup_one_isSome {α β : Type} [BEq α] (k : α) (v : β) (h : α) :
    (List.lookup h [(k, v)]).isSome = (h == k) := by
  simp only [List.lookup]; cases (h == k) <;> simp

theorem contains_one {α : Type} [BEq α] (k h : α) : [k].contains h = (h == k) := by
  simp only [List.contains, List.elem]; cases (h == k) <;> simp

theorem fobjs_get_one (h : Cli.Hash) (v : ByteArray) : (⟨[(h, v)]⟩ : FObjs).get h = some v := by
  unfold FObjs.get
  simp [List.lookup]

theorem oneObj_objs (b : Bytes) : (oneObjState b).objs.objs = [(objHash b, b.toByteArray)] := by
  unfold oneObjState; rfl

theorem oneObj_objsE (b : Bytes) : (oneObjState b).objs = ⟨[(objHash b, b.toByteArray)]⟩ := by
  unfold oneObjState; rfl

/-- The complete inventory of the one-object store. -/
theorem oneObj_inventory (b : Bytes) : HashInventory (Rd.ofState (oneObjState b)) [objHash b] := by
  intro h
  show ((oneObjState b).objs.objs.lookup h).isSome = _
  rw [oneObj_objs, lookup_one_isSome, contains_one]

/-- P3's footprint for the one-object store. -/
def oneObjFoot (b : Bytes) (N : Need) : FState :=
  buildWithInventory [objHash b] (Rd.ofState (oneObjState b)) N

theorem oneObjFoot_ok (b : Bytes) (N : Need) : FootOK2 (oneObjFoot b N) (oneObjState b) N :=
  buildWithInventory_ok (oneObj_load b) (oneObj_inv b) _ (ofState_agrees _) N [objHash b]
    (oneObj_inventory b)

theorem oneObjFoot_objsE (b : Bytes) (N : Need) :
    (oneObjFoot b N).objs = ⟨[(objHash b, ByteArray.empty)]⟩ := by
  unfold oneObjFoot buildWithInventory; rfl

theorem empty_toList : ByteArray.empty.toList = ([] : Bytes) := by rw [BA.toList_eq]; rfl

theorem oneObjFoot_get (b : Bytes) (N : Need) :
    (oneObjFoot b N).objs.get (objHash b) = some ByteArray.empty := by
  rw [oneObjFoot_objsE, fobjs_get_one]

theorem oneObj_get (b : Bytes) : (oneObjState b).objs.get (objHash b) = some b.toByteArray := by
  rw [oneObj_objsE, fobjs_get_one]

/-- **`FootOK2` does not fix the objects' bytes.** The footprint and the store
it stands for meet every field of the contract and differ on the one object. -/
theorem objs_not_determined (b : Bytes) (hb : b ≠ []) (N : Need) :
    FootOK2 (oneObjFoot b N) (oneObjState b) N ∧ (oneObjFoot b N).objs ≠ (oneObjState b).objs := by
  refine ⟨oneObjFoot_ok b N, fun h => hb ?_⟩
  have e1 := oneObjFoot_get b N
  rw [h, oneObj_get] at e1
  have e2 : b.toByteArray = ByteArray.empty := Option.some.inj e1
  have e3 := congrArg ByteArray.toList e2
  rw [BA.toList_toByteArray, empty_toList] at e3
  exact e3

/-- **`FootOK2` does not fix the snapshot's object write.** Storing the store's
own object refuses on the footprint (the hash is there with no bytes) and
succeeds on the store (what is stored is already the object). -/
theorem put_not_determined (b : Bytes) (hb : b ≠ []) (N : Need) :
    FObjs.put b (oneObjFoot b N).objs = none ∧
      FObjs.put b (oneObjState b).objs = some (objHash b, (oneObjState b).objs) := by
  constructor
  · unfold FObjs.put
    rw [oneObjFoot_get b N]
    dsimp only
    rw [empty_toList]
    exact if_neg fun h => hb h.symm
  · unfold FObjs.put
    rw [oneObj_get b]
    dsimp only
    rw [BA.toList_toByteArray]
    exact if_pos rfl

/-! ## The land request's footprint

Every field the land path reads outside one key or one change is read from
`Rd`; the footprint carries the base's and the head's keys, and the changes the
retry check and `FState.frontier` read. -/

/-- The keys a view over the tree record `rc` can read: the tree key, and the
key of every inode its operations mention. -/
def viewNeedKeys (rc : FRC) : List Path :=
  treePath :: (Tree.support rc.treeOps.toList).map fileKey

/-- Keys without repeats (`List.eraseDups` is quadratic in the tree's size). -/
def dedupKeys (ps : List Path) : List Path :=
  (ps.foldl (fun (acc : Std.HashSet Path × List Path) p =>
    if acc.1.contains p then acc else (acc.1.insert p, p :: acc.2)) ({}, [])).2

/-- The changes a retry check can match: those on `main` carrying this
landing's agent, intent and dependencies. A change the footprint does not hold
makes the check's test false (`FootOK2.changesSub` allows the omission), which
is what a change that does not match does on the loaded state, so only these
changes need their snapshots in the footprint. -/
def landCandidates (Rs : Rd) (ag it : String) (b : Base) : List ChangeId :=
  Rs.main.toList.filter fun i => match Rs.obj i with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b
    | none => false

/-- **The footprint a land request needs**, from the reads alone: the head's
keys, the base's and each retry candidate's keys, the base change, the
candidates, the change the landing makes, and what the reply needs (`needR`).

A land on the head also needs every landed change, because `baseOn` compares
the workspace's frontier with the store's and `FState.frontier` reads every
landed change's dependencies. `Need` cannot ask for a change's dependencies
without its snapshots at every needed key, so that case carries |main| × |keys|
snapshots; a `frontier` read in `Rd` (it is one list of a few ids) would remove
it. -/
def needLand (needR : Rd → ChangeId → Need) (Rs : Rd) (req : ReqB) : Need :=
  match req with
  | .agent (.land ws ag it _ _) i =>
    match Base.parse (bl i.base) with
    | none => {}
    | some b =>
      let cands := landCandidates Rs (ag.getD (wsId ws)) it b
      let onC : List ChangeId := match b with | .change n => [n] | .head _ => []
      let front : List ChangeId := match b with | .change _ => [] | .head _ => Rs.main.toList
      let keys := viewNeedKeys (Rs.head treePath) ++
        (onC ++ cands).flatMap fun n => viewNeedKeys (Rs.snap n treePath)
      let nr := needR Rs Rs.nextChange
      ⟨dedupKeys (keys ++ nr.keys), cands ++ onC ++ front ++ [Rs.nextChange] ++ nr.changes⟩
  | _ => {}

/-! ## The land plan on a footprint

`planLandF` is the daemon's land plan (`planLandXKG` with neither cache) with
two changes:

* the object table comes from the snapshot's own bytes (`objsOfB`, the mapped
  objects file the daemon already holds), not from the footprint, which carries
  hashes without bytes; and
* the landing reply is P5's (`replyF`), which computes it from reads of the
  store after the landing instead of scanning every change. -/

/-- The type of P5's landing reply (the `replyF` of `Iface.ReplySound`). -/
abbrev LandReplyF := Rd → Input → Bool → String → String → ChangeId →
  (FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat) →
  List (List String × String) → Bool → Except String (FState × Change R × Report) → List Action

/-- `landWithOnHKG` without the line-id table, the reply through `replyF`. -/
def landWithOnF (replyF : LandReplyF) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (F : FState) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let sa := landStoreOnKG none o l F pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn F sa with
  | some (.ok F2) => noOut json sa ++
      replyF (Rd.ofState F2) inp json ws dir cid extra pr.2 false (reportDataOnH F2 (HotIx.build F2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnF` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnFFolded (replyF : LandReplyF) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (F : FState) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat)
    (pr : WorkspaceB × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKGFolded none o l F pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn F sa with
  | some (.ok F2) => noOut json sa ++
      replyF (Rd.ofState F2) inp json ws dir cid extra pr.2 false (reportDataOnH F2 (HotIx.build F2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landCheckedOnHKG` on a footprint. -/
def landCheckedOnF (replyF : LandReplyF) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (F : FState) (dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat) :
    List Action :=
  let pr := p4OnB F files on
  let acts := landWithOnF replyF inp json ws o l F dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match F.extend (readLog x) (readLog y) with
  | .ok F2 =>
    let mode := modeStep F acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB F2 (preHint F F2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match F.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok stN =>
        if priorLandingWB stN (preHint2 F stN cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

/-- `runLandHKG` on a footprint. -/
def runLandF (replyF : LandReplyF) (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (F : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    match priorLandingWB F (preSt F) (ag.getD (wsId ws)) it b files with
    | some c => retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk)
    | none =>
    if !(baseOn F b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files F (baseOn F b).1 rd
      let fs := fieldStatusB F (baseOn F b).1 files
      let us := undecided F (baseOn F b).1 []
      if !us.isEmpty then failA json (undecidedMsg us) else
      landCheckedOnF replyF inp files json (wsId ws) o l F dir (ag.getD (wsId ws)) it (rd ++ gr)
        b (baseOn F b).1 F.nextChange
        (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))

/-- The footprint state with the store's own object table in place of the
hashes-without-bytes inventory (`objs_not_determined`). -/
def withStoreObjs (S : SnapB) : SnapB :=
  match objsOfB S.o with
  | some os => { S with st := S.st.map fun F => { F with objs := os } }
  | none => S

/-- `agentLandG` on a footprint. -/
def agentLandF (replyF : LandReplyF) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) : List Action :=
  match (withStoreObjs S).st with
  | .error e => failA j e
  | .ok F =>
    if prov && hotGate F then
      runLandF replyF inp files ws ag it rd j ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ F
    else runAOnFK (.land ws ag it rd j) { inp with files := files.toW }
      ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ F

/-- `planLandG` on a footprint. -/
def planLandGF (replyF : LandReplyF) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandF replyF prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

/-- `planLandXKG` on a footprint, with neither of the daemon's caches. -/
def planLandXKF (replyF : LandReplyF) (prov : Bool) (now : Nat) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandB prov none ws ag it rd j inp i.files (withStoreObjs S) fun _ =>
    planLandGF replyF prov ws ag it rd j inp i.files S

/-- **The land planner on a footprint** (C27-S4-P4): a landing is planned on
the footprint, with the object table from the store's bytes and the reply from
P5; any other request is the daemon's own plan (`isLand` picks the landings). -/
def planLandF (replyF : LandReplyF) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (_Rs : Rd) : ReqB → SnapB → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKF replyF prov now ws ag it rd j i S
  | r, S => daemonPlan prov rows now r S

/-! ## What the object table from the bytes buys

On the store's own bytes the patched snapshot carries the loaded state's object
table, so the two reads `FootOK2` leaves free (`preSt`, `FObjs.put`) agree with
the loaded state's. -/

theorem withStoreObjs_ok {o l : ByteArray} {st F : FState} (h : FState.loadB o l = .ok st) :
    withStoreObjs ⟨o, l, .ok F⟩ = ⟨o, l, .ok { F with objs := st.objs }⟩ := by
  unfold withStoreObjs
  show (match objsOfB o with
    | some os => ({ o := o, l := l, st := (Except.ok F).map fun G : FState => { G with objs := os } } : SnapB)
    | none => ⟨o, l, .ok F⟩) = _
  rw [objsOfB_load h]
  rfl

/-- On the loaded state the patch changes nothing. -/
theorem withStoreObjs_self {o l : ByteArray} {st : FState} (h : FState.loadB o l = .ok st) :
    withStoreObjs ⟨o, l, .ok st⟩ = ⟨o, l, .ok st⟩ := withStoreObjs_ok h

/-- **The pre-landing replay agrees** on the patched footprint of a state the
footprint contract holds for (`FootOK2.log` gives the log). -/
theorem preSt_withStore {st F : FState} {N : Need} (hF : FootOK2 F st N) (i : ChangeId) :
    preSt { F with objs := st.objs } i = preSt st i :=
  preSt_objs (F := { F with objs := st.objs }) (st := st) hF.toFootOK.log rfl i

/-- **The snapshot's object write agrees** on the patched footprint. -/
theorem put_withStore (st F : FState) (b : Bytes) :
    FObjs.put b (FState.objs { F with objs := st.objs }) = FObjs.put b st.objs := rfl

/-! ## The planner is the daemon's planner on the loaded state

With P5's reply instantiated by the daemon's own (`daemonReplyF`), the
footprint planner run on the loaded state is `daemonPlan` itself
(`planLandF_onState`): all that is left between them is the state they are
given, which is what `PartSound2` is about. -/

/-- P5's reply, instantiated by the landing reply over the state. -/
def daemonReplyF : LandReplyF :=
  fun _ inp json ws dir cid extra dr rf r => landReplyOfO inp json ws dir cid extra dr rf r

theorem landWithOnF_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (F : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat)
    (pr : WorkspaceB × List (List String × String)) :
    landWithOnF daemonReplyF inp json ws o l F dir ag it rd on cid extra pr =
      landWithOnHKG none inp json ws o l F dir ag it rd on cid extra pr := by
  unfold landWithOnF landWithOnHKG daemonReplyF
  rfl

theorem landCheckedOnF_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (F : FState) (dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat) :
    landCheckedOnF daemonReplyF inp files json ws o l F dir ag it rd b on cid extra =
      landCheckedOnHKG none inp files json ws o l F dir ag it rd b on cid extra := by
  unfold landCheckedOnF landCheckedOnHKG
  simp only [landWithOnF_eq]
  rfl

theorem runLandF_eq (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (F : FState) :
    runLandF daemonReplyF inp files ws ag it rd json o l F =
      runLandHKG none inp files ws ag it rd json o l F := by
  unfold runLandF runLandHKG
  simp only [landCheckedOnF_eq]
  rfl

theorem agentLandF_eq {o l : ByteArray} {st : FState} (h : FState.loadB o l = .ok st) (prov : Bool)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) :
    agentLandF daemonReplyF prov ws ag it rd j inp files ⟨o, l, .ok st⟩ =
      agentLandG none prov ws ag it rd j inp files ⟨o, l, .ok st⟩ := by
  unfold agentLandF agentLandG
  rw [withStoreObjs_self h]
  simp only [runLandF_eq]

theorem planLandXKF_eq {o l : ByteArray} {st : FState} (h : FState.loadB o l = .ok st) (prov : Bool)
    (now : Nat) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) :
    planLandXKF daemonReplyF prov now ws ag it rd j i ⟨o, l, .ok st⟩ =
      planLandXKG none prov none now ws ag it rd j i ⟨o, l, .ok st⟩ := by
  have hp : (fun _ : Unit => planLandGF daemonReplyF prov ws ag it rd j
        { i.meta with now := now } i.files ⟨o, l, .ok st⟩) =
      (fun _ : Unit => planLandG none prov ws ag it rd j
        { i.meta with now := now } i.files ⟨o, l, .ok st⟩) := by
    funext _
    unfold planLandGF planLandG
    rw [agentLandF_eq h]
  unfold planLandXKF planLandXKG
  simp only [withStoreObjs_self h, hp]

/-- **The footprint planner on the loaded state is the daemon's planner.** -/
theorem planLandF_onState {o l : ByteArray} {st : FState} (h : FState.loadB o l = .ok st)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (Rs : Rd) (req : ReqB) :
    planLandF daemonReplyF prov rows now Rs req ⟨o, l, .ok st⟩ =
      daemonPlan prov rows now req ⟨o, l, .ok st⟩ := by
  unfold planLandF daemonPlan mkOfG
  split
  · rw [planLandXKF_eq h]
  · rfl

end Mochi.Foot
