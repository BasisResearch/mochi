import Mochi.Remote.DaemonB
import Mochi.Hot.Index
import Mochi.Hot.Lin
import Mochi.Impl.Fast.Proof.StoreInv
import Mochi.Impl.Fast.LoadB
import Mochi.Hot.ReplyOwn
import Mochi.Hot.KeyEnv
import Mochi.Remote.PlanTabI

/-!
# C27-S4 step 4: planning without the loaded state — the shared interface

The daemon holds the whole loaded state (`FState`, 4.7 GB on Cove). Step 4
replaces it by **reads** (`Rd`): functions the daemon answers from mapped
tables, each specified against the loaded state it stands for (`Rd.Agrees`).
A request is planned on a **footprint state** `F`: an `FState` holding only
what the request can touch (`Need`), equal to the full state there (`FootOK`).

Every part of the split (board: C27-S4-P1 … P11) proves one statement of the
forms below. None of them assumes another part's proof: the parts meet only
in the hypotheses stated here (`Rd.Agrees`, `FootOK`, `ReplySound`).

* A **read part** (P1–P3, P10, P11) builds some fields of an `Rd` and proves
  their `Rd.Agrees` fields.
* The **build part** (P4) proves `FootOK (Foot.build R N) st N` from `R.Agrees st`.
* A **planner part** (P5–P9) gives, for its commands, a footprint planner
  `planF : Rd → Req → SnapB → Plan` (it may read `R` for store-wide facts:
  writers, dependencies, the main list) and a `need : Rd → Req → Need`, and
  proves `FootSound need planF plan` against the daemon's planner `plan`.

The integrator (mochid2) writes the daemon machine over `Rd` (proved to run
as `dNextT`), wires the parts in as they land, and measures Cove.

Nothing here changes an existing definition or statement.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-! ## The reads -/

/-- The store, as the reads a planner may use. Small fields are values (the
main list is 17k ids on Cove); per-change, per-key and per-id facts are
functions, answered behind the daemon from mapped tables. -/
structure Rd where
  main : Array ChangeId
  storeOrder : Array ChangeId
  nextId : Nat
  nextChange : ChangeId
  headIs : Option ChangeId
  log : List (Record Cli.Hash)
  /-- a stored change, decoded (P1: `Disk/ObjB`, the mapped objects file) -/
  obj : ChangeId → Option CObj
  /-- whether an object with this hash is stored (the collision check of `putB`) -/
  hasObj : Cli.Hash → Bool
  /-- a key's writers, in store order (P1: `Disk/KeyLsm`) -/
  writers : Path → List ChangeId
  /-- the head at a key (P1: `Disk/HeadAt`) -/
  head : Path → FRC
  /-- a change's snapshot at a key, for changes on main (P3) -/
  snap : ChangeId → Path → FRC
  /-- a line op by id, and a change's ancestor changes (`env.anc` is indexed by change id) (P2) -/
  op : Nat → Option COp
  anc : Nat → Option NSet
  /-- a line text by id (P1: `Disk/TextOwn`) -/
  text : Nat → Option ByteArray

/-- What each read must answer: the loaded state's value. -/
structure Rd.Agrees (R : Rd) (st : FState) : Prop where
  main : R.main = st.main
  storeOrder : R.storeOrder = st.storeOrder
  nextId : R.nextId = st.nextId
  nextChange : R.nextChange = st.nextChange
  headIs : R.headIs = st.headIs
  log : R.log = st.log
  obj : ∀ i, R.obj i = st.changes[i]?
  hasObj : ∀ h, R.hasObj h = (st.objs.objs.lookup h).isSome
  writers : ∀ p, R.writers p = (writersIx st).getD p []
  head : ∀ p, R.head p = st.head.get p
  snap : ∀ i ∈ st.main.toList, ∀ p, R.snap i p = st.snapAt i p
  op : ∀ x, R.op x = st.env.ops[x]?
  anc : ∀ x, R.anc x = st.env.anc[x]?
  text : ∀ x, R.text x = st.texts[x]?

/-! ## The footprint -/

/-- What a request's plan reads: keys and changes. -/
structure Need where
  keys : List Path := []
  changes : List ChangeId := []

/-- Line op `x` is one of a change's line ops at a key in `keys`. -/
def OpAt (st : FState) (keys : List Path) (x : Nat) : Prop :=
  ∃ i p ids, p ∈ keys ∧ (p, ids) ∈ st.lineOps.getD i [] ∧ x ∈ ids

/-- `F` is `st` on the footprint `N`, and holds nothing `st` does not. -/
structure FootOK (F st : FState) (N : Need) : Prop where
  main : F.main = st.main
  mainSet : ∀ i, F.mainSet.contains i = st.mainSet.contains i
  storeOrder : F.storeOrder = st.storeOrder
  nextId : F.nextId = st.nextId
  nextChange : F.nextChange = st.nextChange
  headIs : F.headIs = st.headIs
  log : F.log = st.log
  objs : ∀ h, (F.objs.objs.lookup h).isSome = (st.objs.objs.lookup h).isSome
  /-- the needed changes, as stored and as expanded at load -/
  changes : ∀ i ∈ N.changes, F.changes[i]? = st.changes[i]?
  treeOps : ∀ i ∈ N.changes, F.treeOps[i]? = st.treeOps[i]?
  treeIds : ∀ i ∈ N.changes, F.treeIds[i]? = st.treeIds[i]?
  lineOps : ∀ i ∈ N.changes, F.lineOps[i]? = st.lineOps[i]?
  /-- nothing else: every change `F` holds is `st`'s -/
  changesSub : ∀ (i : ChangeId) (c : CObj), F.changes[i]? = some c → st.changes[i]? = some c
  /-- snapshots and head at the needed keys -/
  snaps : ∀ i ∈ N.changes, ∀ p ∈ N.keys, F.snapAt i p = st.snapAt i p
  head : ∀ p ∈ N.keys, F.head.get p = st.head.get p
  /-- the line ops at the needed keys, their ancestors, and the needed changes' texts -/
  env : KeyEnv.Agree (OpAt st N.keys) F.env st.env
  anc : ∀ x, OpAt st N.keys x → F.env.anc[x]? = st.env.anc[x]?
  texts : ∀ i ∈ N.changes, ∀ o, st.changes[i]? = some o → ∀ t ∈ o.texts.map (·.1),
    F.texts[t]? = st.texts[t]?
  textsSub : ∀ (t : Nat) (b : ByteArray), F.texts[t]? = some b → st.texts[t]? = some b

/-! ## What a planner part proves -/

/-- The daemon's planner (`Mochid`'s worker), without its two caches: the kept
pre-landing state and the line-id table are proved optional (`planOnXKP_eq`,
`mkOfG_eq`), so a footprint planner is compared with the planner without them. -/
def daemonPlan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) :
    ReqB → SnapB → Plan :=
  mkOfG prov rows none none now

/-! ### The parts' commands -/

def isLand : ReqB → Bool
  | .agent (.land ..) _ => true
  | _ => false

def isRefreshResolve : ReqB → Bool
  | .agent (.refresh ..) _ | .agent (.resolve ..) _ => true
  | _ => false

def isWs : ReqB → Bool
  | .agent (.wsNew ..) _ | .agent (.wsView ..) _ | .agent (.wsRm ..) _ => true
  | _ => false

/-- Every other agent command: conflicts, status, obligations, claim, release, … -/
def isAgentRead (r : ReqB) : Bool :=
  match r with
  | .agent _ _ => !(isLand r || isRefreshResolve r || isWs r)
  | .other _ => false

/-- Pull and the other non-agent requests the worker plans. -/
def isOther : ReqB → Bool
  | .other _ => true
  | _ => false

/-- **A footprint planner is the daemon's planner, on the requests `on` picks.**
For every store the daemon can hold (`st`, loaded from its bytes `o`, `l`),
reads that agree with it, and every footprint state `F` for what the planner
says it needs, `planF` on `F` plans what `daemonPlan` plans on the full state:
the same batch, server actions and reply. -/
def PartSound (on : ReqB → Bool) (need : Rd → ReqB → Need)
    (planF : Bool → Option (List (ChangeId × List Flag)) → Nat → Rd → ReqB → SnapB → Plan) : Prop :=
  ∀ (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (st F : FState) (o l : ByteArray) (req : ReqB),
    on req = true → FState.loadB o l = .ok st → st.Inv → R.Agrees st → FootOK F st (need R req) →
      planF prov rows now R req ⟨o, l, .ok F⟩ = daemonPlan prov rows now req ⟨o, l, .ok st⟩

/-- **The landing reply on a footprint** (P6 proves it; P5 assumes it). After a
landing, the reply `landReplyOfO` computes over the whole store; `replyF`
computes it from the reads `R2` of the store after the landing and its
footprint `F2`. -/
def ReplySound (needR : Rd → ChangeId → Need)
    (replyF : Rd → Input → Bool → String → String → ChangeId →
      (FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat) →
      List (List String × String) → Bool → Except String (FState × Change R × Report) → List Action) : Prop :=
  ∀ (R2 : Rd) (st2 F2 : FState) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    extra dropped retry (c : Change R) (r : Report),
    st2.Inv → R2.Agrees st2 → FootOK F2 st2 (needR R2 c.id) →
    (∀ st S c r, extra st S c r = extra st (Forge.Thin.storeOfT st) c r) →
      replyF R2 inp json ws dir cid extra dropped retry (.ok (F2, c, r)) =
        Agent.landReplyOfO inp json ws dir cid extra dropped retry (.ok (st2, c, r))

/-! ## Reads answered from a loaded state (for tests before the disk reads land) -/

/-- The reads of a loaded state: what a planner part tests against until P1's
mapped reads land (`ofState_agrees`). -/
def Rd.ofState (st : FState) : Rd where
  main := st.main
  storeOrder := st.storeOrder
  nextId := st.nextId
  nextChange := st.nextChange
  headIs := st.headIs
  log := st.log
  obj i := st.changes[i]?
  hasObj h := (st.objs.objs.lookup h).isSome
  writers p := (writersIx st).getD p []
  head p := st.head.get p
  snap i p := st.snapAt i p
  op x := st.env.ops[x]?
  anc x := st.env.anc[x]?
  text x := st.texts[x]?

theorem ofState_agrees (st : FState) : (Rd.ofState st).Agrees st where
  main := rfl
  storeOrder := rfl
  nextId := rfl
  nextChange := rfl
  headIs := rfl
  log := rfl
  obj _ := rfl
  hasObj _ := rfl
  writers _ := rfl
  head _ := rfl
  snap _ _ _ := rfl
  op _ := rfl
  anc _ := rfl
  text _ := rfl

/-! ## Version 2 (C27-S4, 2026-12-11): what the tasks prove

Two corrections, under new names (the definitions above stay as landed):

* `FootOK.anc` asks for ancestors at line-op ids, but `env.anc` is indexed by
  **change** id (`Inv.ancEq`: a change's ancestor changes). `FootOK2` adds the
  ancestors of every needed change.
* A snapshot's reads must follow the store's errors as well as its states:
  `BootSound` and `AfterSound` say the reads at boot and after a batch fail
  exactly when loading or extending does, with the same message, and otherwise
  agree with the state; the store invariant is assumed where it holds, not
  required of every batch (`DaemonF`'s `drunF_drunT2`). -/

/-- `FootOK`, with the ancestor changes of every needed change. -/
structure FootOK2 (F st : FState) (N : Need) : Prop extends FootOK F st N where
  ancC : ∀ i ∈ N.changes, F.env.anc[i]? = st.env.anc[i]?

/-- `PartSound` over `FootOK2`. -/
def PartSound2 (on : ReqB → Bool) (need : Rd → ReqB → Need)
    (planF : Bool → Option (List (ChangeId × List Flag)) → Nat → Rd → ReqB → SnapB → Plan) : Prop :=
  ∀ (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (st F : FState) (o l : ByteArray) (req : ReqB),
    on req = true → FState.loadB o l = .ok st → st.Inv → R.Agrees st → FootOK2 F st (need R req) →
      planF prov rows now R req ⟨o, l, .ok F⟩ = daemonPlan prov rows now req ⟨o, l, .ok st⟩

/-- `ReplySound` over `FootOK2`. -/
def ReplySound2 (needR : Rd → ChangeId → Need)
    (replyF : Rd → Input → Bool → String → String → ChangeId →
      (FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat) →
      List (List String × String) → Bool → Except String (FState × Change R × Report) → List Action) : Prop :=
  ∀ (R2 : Rd) (st2 F2 : FState) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    extra dropped retry (c : Change R) (r : Report),
    st2.Inv → R2.Agrees st2 → FootOK2 F2 st2 (needR R2 c.id) →
    (∀ st S c r, extra st S c r = extra st (Forge.Thin.storeOfT st) c r) →
      replyF R2 inp json ws dir cid extra dropped retry (.ok (F2, c, r)) =
        Agent.landReplyOfO inp json ws dir cid extra dropped retry (.ok (st2, c, r))

/-- The reads stand for the state, or both are the same error. -/
def ReadsFor : Except String Rd → Except String FState → Prop
  | .ok R, .ok st => R.Agrees st
  | .error e, .error e' => e = e'
  | _, _ => False

/-- **The reads at boot** (C27-S4-P8): for any store bytes, what loading gives. -/
def BootSound (boot : ByteArray → ByteArray → Except String Rd) : Prop :=
  ∀ ob lb, ReadsFor (boot ob lb) (FState.loadB ob lb)

/-- **The reads after a batch** (C27-S4-P8): for reads of a loaded state with the
store invariant, what extending it gives (its objects and records, as
`FState.extend` takes them). -/
def AfterSound (after : Rd → List Bytes → List Bytes → Except String Rd) : Prop :=
  ∀ (R : Rd) (st : FState) (ob lb : ByteArray) (xs ys : List Bytes),
    FState.loadB ob lb = .ok st → st.Inv → R.Agrees st →
      ReadsFor (after R xs ys) (st.extend xs ys)

/-- The builder's property over `FootOK2` (C27-S4-P3). -/
def BuildSound2 (build : Rd → Need → FState) : Prop :=
  ∀ {ob lb : ByteArray} {st : FState}, FState.loadB ob lb = .ok st → st.Inv →
    ∀ R : Rd, R.Agrees st → ∀ N, FootOK2 (build R N) st N

end Mochi.Foot
