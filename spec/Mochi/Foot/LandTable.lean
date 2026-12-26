import Mochi.Foot.FlatAdvance
import Mochi.Foot.RefreshFramed
import Mochi.Foot.TypedPaths

/-! Fresh landings can read line ids from the already valid prefix table.
The complete actions and guarded planner remain the canonical ones. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def snapshotTab (tab : Option TabI) (R : Rd) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) : CObj :=
  let tops := (baseGetRd R on treePath).treeOps.toList
  snapCore emptyEditView W R.nextChange
    (match on with | none => frontierRd R | some i => [i]) ⟨ag,it⟩ R.nextId rd tops
    (liveOf emptyEditView tops (fileLinesTab tab R on))
    (fun b f old bytes => b.lineOpsB emptyEditView f (old.map BA.entL) bytes)

theorem snapshotTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (W on ag it rd) :
    snapshotTab tab R W on ag it rd = snapshotObjRd R W on ag it rd := by
  have he : fileLinesTab tab R on = fun f => fileLinesARd R (baseGetRd R on (fileKey f)) :=
    funext (fileLinesTab_eq tab I hR ht on)
  simp only [snapshotTab,snapshotObjRd,snapshotWithRd,he]
  rfl

def undecidedTab (tab : Option TabI) (R : Rd) (on : Option ChangeId) (named : List String) : List (Nat × List String) :=
  match on with
  | none => []
  | some n =>
    let get := baseGetRd R (some n)
    let tops := (get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    (fs.filter fun (f, _) => (fileLinesTab tab R (some n) f).isNone && !named.contains s!"F{f}") ++
    ((treeConflicts tops).eraseDups.filter fun f => !named.contains s!"F{f}").map fun f =>
      (f, (lastPath tops (tops.length + 1) f).getD [])

theorem undecidedTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (on named) :
    undecidedTab tab R on named = undecidedRd R on named := by
  cases on <;> simp only [undecidedTab,undecidedRd,fileLinesTab_eq tab I hR ht]


/-! ## The undecided scan without the pair list (C27-R-mapped-refresh)

`undecidedTab` asks only whether each live file's lines READ -- `.isNone` -- and
with a matching table that answer is whether every line id of the entry has a
text. The definition gets there by building the whole list of (id, bytes) pairs
for every file and throwing it away: two scans of a production view per refresh,
3.7M pairs each. `ids.all` is the same answer without the list
(`mapM_pair_isNone`, by induction, for every reader and every id list), so the
compiled scan is that one.
-/

theorem mapM_pair_isNone (g : Nat → Option ByteArray) : ∀ ids : List Nat,
    (ids.mapM fun x => (g x).map fun b => (x,b)).isNone = !ids.all fun x => (g x).isSome := by
  intro ids
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, List.all_cons]
    cases hx : g x with
    | none => simp
    | some b =>
      simp only [Option.isSome_some, Bool.true_and, Option.map_some, Option.bind_eq_bind,
        Option.bind_some]
      cases hr : (xs.mapM fun x => (g x).map fun b => (x,b)) with
      | none => rw [hr] at ih; simpa using ih
      | some l => rw [hr] at ih; simpa using ih

/-- `(fileLinesTab ...).isNone` without building the pair list. -/
def fileLinesNone (tab : Option TabI) (R : Rd) (on : Option ChangeId) (f : Nat) : Bool :=
  match tab with
  | none => (fileLinesARd R (baseGetRd R on (fileKey f))).isNone
  | some t =>
    if flatBaseMatches R on t.c then
      match t.m[f]? with
      | none => (fileLinesARd R (baseGetRd R on (fileKey f))).isNone
      | some ids => !ids.all fun x => (R.text x).isSome
    else (fileLinesARd R (baseGetRd R on (fileKey f))).isNone

/-- **The same answer, for any table, any reader, any base and any file.** -/
theorem fileLinesNone_eq (tab : Option TabI) (R : Rd) (on : Option ChangeId) (f : Nat) :
    fileLinesNone tab R on f = (fileLinesTab tab R on f).isNone := by
  unfold fileLinesNone fileLinesTab
  cases tab with
  | none => rfl
  | some t =>
    dsimp only
    split
    · cases hm : t.m[f]? with
      | none => rfl
      | some ids => simp only [mapM_pair_isNone]
    · rfl

def undecidedTabFast (tab : Option TabI) (R : Rd) (on : Option ChangeId) (named : List String) :
    List (Nat × List String) :=
  match on with
  | none => []
  | some n =>
    let get := baseGetRd R (some n)
    let tops := (get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    (fs.filter fun (f, _) => fileLinesNone tab R (some n) f && !named.contains s!"F{f}") ++
    ((treeConflicts tops).eraseDups.filter fun f => !named.contains s!"F{f}").map fun f =>
      (f, (lastPath tops (tops.length + 1) f).getD [])

theorem undecidedTabFast_eq (tab : Option TabI) (R : Rd) (on : Option ChangeId) (named : List String) :
    undecidedTabFast tab R on named = undecidedTab tab R on named := by
  cases on <;> simp only [undecidedTabFast, undecidedTab, fileLinesNone_eq]

@[csimp] theorem undecidedTab_eq_fast : @undecidedTab = @undecidedTabFast := by
  funext tab R on named
  exact (undecidedTabFast_eq tab R on named).symm

#print axioms mapM_pair_isNone
#print axioms fileLinesNone_eq
#print axioms undecidedTabFast_eq
#print axioms undecidedTab_eq_fast

end Mochi.Foot
namespace Mochi.Foot.PreviewRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
def checkedTabKeys (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (b : Base) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (extra : ReadCallback) : Option (List Action) :=
  let pr := p4OnRd R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := snapshotTab tab R (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := result R o
  let added := cache.add o
  let acts := landResultKeys added A o inp json ws dir on pr.2 extra
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if RetryRd.findKeys added A ag it b files == some (some o.id) then some acts else none
  else none

theorem checkedTabKeys_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache inp json ws dir files b on ag it rd extra) :
    checkedTabKeys tab cache R inp json ws dir files b on ag it rd extra =
      checkedKeys cache R inp json ws dir files b on ag it rd extra := by
  rw [checkedKeys_eq_shared]
  simp only [checkedTabKeys,checkedSharedKeys,snapshotTab_eq tab I hR ht]

end Mochi.Foot.PreviewRd
namespace Mochi.Foot.NativeLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
def actsTabKeys (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    match RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files with
    | some none =>
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := buildReadsRd R inp files on rd
        let fs := fieldStatusRd R on files
        let us := undecidedTab tab R on []
        if !us.isEmpty then some (failA json (undecidedMsg us)) else
        PreviewRd.checkedTabKeys tab cache R inp json (wsId ws) dir files b on (ag.getD (wsId ws)) it (rd ++ gr)
          (callback inp files json gr fs.1 fs.2.1 fs.2.2)
    | _ => none

theorem actsTabKeys_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache inp files ws ag it rd json) :
    actsTabKeys tab cache R inp files ws ag it rd json = actsKeys cache R inp files ws ag it rd json := by
  simp only [actsTabKeys,actsKeys,undecidedTab_eq tab I hR ht,PreviewRd.checkedTabKeys_eq tab I hR ht]
  rfl

def tryLandTabKeys (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) : Option (List Action) :=
  actsTabKeys tab cache R {PreviewRd.replyInput inp with now} inp.files ws ag it rd json

theorem tryLandTabKeys_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache now ws ag it rd json inp) :
    tryLandTabKeys tab cache R now ws ag it rd json inp = tryLandKeys cache R now ws ag it rd json inp :=
  actsTabKeys_eq tab I hR ht _ _ _ _ _ _ _ _

end Mochi.Foot.NativeLand
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def FlatTabFor (S : SnapF) (tab : Option TabI) : Prop :=
  ∀ D, S.rd = .ok D → ∃ st : FState, st.Inv ∧ D.reads.Agrees st ∧ TabIFor st tab

theorem flatTabFor_of_rel (S T tab) (h : RelF2 S T) (I : InvSnap T)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) : FlatTabFor S tab := by
  intro D hr
  have hd := h.2.2.2.1
  cases hs : T.st with
  | error e => rw [hr,hs] at hd; exact hd.elim
  | ok st =>
    rw [hr,hs] at hd
    exact ⟨st,I st hs,hd.reads,ht st hs⟩

def planNativeTabKeys (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match NativeLand.tryLandTabKeys tab cache D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else planIndexed prov rows now req S
      | none => planIndexed prov rows now req S
    else planIndexed prov rows now req S
  | _,_ => planIndexed prov rows now req S

theorem planNativeTabKeys_eq (tab cache prov rows now req S) (ht : FlatTabFor S tab) :
    planNativeTabKeys tab cache prov rows now req S = planNativeKeys cache prov rows now req S := by
  cases hr : S.rd with
  | error e => simp only [planNativeTabKeys,planNativeKeys,hr]
  | ok D =>
    obtain ⟨st,I,hR,hTab⟩ := ht D hr
    cases req with
    | other r => simp only [planNativeTabKeys,planNativeKeys,hr]
    | agent cmd inp =>
      cases cmd <;> simp only [planNativeTabKeys,planNativeKeys,hr,
        NativeLand.tryLandTabKeys_eq tab I hR hTab] <;> rfl

theorem planNativeTabKeys_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planNativeTabKeys tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  rw [planNativeTabKeys_eq _ _ _ _ _ _ _ (flatTabFor_of_rel S T tab h I ht)]
  exact planNativeKeys_sound cache prov rows now req S T h I hc

theorem memoSnapshotFor_eq (S T) (h : RelF2 S T) (I : InvSnap T) :
    ({S with rd := S.rd.map requestStore} : SnapF) = S := by
  have hD := h.2.2.2.1
  cases hr : S.rd with
  | error e =>
    simp only [hr,Except.map]
    cases S; cases hr; rfl
  | ok D =>
    cases hs : T.st with
    | error e => rw [hr,hs] at hD; exact hD.elim
    | ok st =>
      rw [hr,hs] at hD
      simp only [hr,Except.map,requestStore_eq (I st hs) hD]
      cases S; cases hr; rfl

def planTableLand (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match req with
  | .agent (.land ..) _ =>
    planNativeTabKeys tab cache prov rows now req {S with rd := S.rd.map requestStore}
  | _ => planRefreshFramed cache prov rows now req S

theorem planTableLand_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planTableLand tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  have he := memoSnapshotFor_eq S T h I
  cases req with
  | other r => simpa only [planTableLand] using planRefreshFramed_sound cache prov rows now (.other r) S T h I hc
  | agent cmd inp =>
    cases cmd <;> try simpa only [planTableLand] using planRefreshFramed_sound cache prov rows now _ S T h I hc
    case land ws ag it rd j =>
      simpa only [planTableLand,he] using planNativeTabKeys_sound tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I hc ht

theorem planTableLand_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planTableLand tab cache prov rows now req S = planRefreshFramed cache prov rows now req S := by
  rw [planTableLand_sound tab cache prov rows now req S T h I hc ht,
    planRefreshFramed_sound cache prov rows now req S T h I hc]

#print axioms planNativeTabKeys_eq
#print axioms planTableLand_sound
#print axioms planTableLand_eq
end Mochi.Remote.RdMachine
