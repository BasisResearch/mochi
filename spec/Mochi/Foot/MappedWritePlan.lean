import Mochi.Foot.UFlatRetry
import Mochi.Foot.P4TabRead
import Mochi.Foot.WriteReadCache
import Mochi.Foot.WriteTreeMemo

namespace Mochi.Foot.MappedWritePlan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def acts (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    if RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files == some none &&
        UntouchedRd.retry cache R (ag.getD (wsId ws)) it b files == some none then
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := WriteReadCache.graph tab R inp files on rd
        let fs := WriteReadCache.fields tab R on files
        let pr := P4TabRead.on tab R files on
        let us := Foot.undecidedTab tab R on []
        let la := PatchFlatLand.leftAloneIf tab R (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us))) else
        UFlatRetry.checked tab cache R (UntouchedRd.patch R la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
          (NativeThin.callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)
    else none


theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache inp files ws ag it rd json) :
    acts tab cache R inp files ws ag it rd json = UFlatRetry.acts tab cache R inp files ws ag it rd json := by
  simp only [acts,UFlatRetry.acts,P4TabRead.on_eq tab I hR ht,
    WriteReadCache.graph_eq tab I hR ht,WriteReadCache.fields_eq tab I hR ht]
  rfl

def tryLand (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) := acts tab cache R {inp.meta with now} inp.files ws ag it rd json


theorem tryLand_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache now ws ag it rd json inp) :
    tryLand tab cache R now ws ag it rd json inp = UFlatRetry.tryLand tab cache R now ws ag it rd json inp := by
  simp only [tryLand,UFlatRetry.tryLand,acts_eq tab I hR ht]

@[noinline] def nativePlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match tryLand tab cache D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else RdMachine.compatibilityPlanU prov rows now req S
      | none => RdMachine.compatibilityPlanU prov rows now req S
    else RdMachine.compatibilityPlanU prov rows now req S
  | _,_ => RdMachine.compatibilityPlanU prov rows now req S


theorem nativePlan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    nativePlan tab cache prov rows now req S = UFlatRetry.nativePlan tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => simp only [nativePlan,UFlatRetry.nativePlan,hr]
  | ok D =>
    have hd := h.2.2.2.1
    cases hs : T.st with
    | error e => rw [hr,hs] at hd; exact hd.elim
    | ok st =>
      rw [hr,hs] at hd
      cases req with
      | other r => simp only [nativePlan,UFlatRetry.nativePlan,hr]
      | agent cmd inp =>
        cases cmd <;> simp only [nativePlan,UFlatRetry.nativePlan,hr,
          tryLand_eq tab (I st hs) hd.reads (ht st hs)] <;> rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) inp =>
    let U := RdMachine.keyLandSnapshot cache S
    let V : RdMachine.SnapF := {U with rd := U.rd.map fun D => WriteTreeMemo.store inp (requestStore D)}
    nativePlan tab cache prov rows now req V
  | _ => RdMachine.planBoundedReads tab cache prov rows now req S


theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = UFlatRetry.plan tab cache prov rows now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case land ws ag it rd j =>
      simp only [plan,UFlatRetry.plan,WriteTreeMemo.store_eq]
      rw [RdMachine.keyLandSnapshot_eq cache S T h I hc,
        RdMachine.memoSnapshotFor_eq S T h I]
      exact nativePlan_eq tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I ht

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact UFlatRetry.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms acts_eq
#print axioms tryLand_eq
#print axioms nativePlan_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.MappedWritePlan
