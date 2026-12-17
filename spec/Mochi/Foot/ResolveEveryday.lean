import Mochi.Foot.TreeHeadMemo
import Mochi.Foot.SnapshotRootMemo
import Mochi.Foot.CheckoutNumbered
import Mochi.Foot.ResolveStreamItems

/-! Request-local compact resolve roots and streamed named-item enumeration.
All admitted and fallback plans retain the original complete actions. -/
namespace Mochi.Foot.ResolveEveryday
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def tryResolve (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) :=
  ResolveStreamItems.acts R rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json

theorem tryResolve_eq : @tryResolve = @ResolveRd.tryResolve := by
  funext R rows now ids ws it rd json inp
  simp only [tryResolve,ResolveRd.tryResolve,ResolveStreamItems.acts_eq,← ResolveSelected.acts_eq]

def rrActions (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) : Option (List Action) :=
  match rows, req with
  | some rs, .agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then RefreshRd.tryRefresh R rs now ws j inp else none
  | some rs, .agent (.resolve ids ws it rd j) inp =>
    if prov && cachedGate cache R then tryResolve R rs now ids ws it rd j inp else none
  | _, _ => none

theorem rrActions_eq : @rrActions = @rrActionsCached := by
  funext cache prov rows now R req
  simp only [rrActions,rrActionsCached,tryResolve_eq]
  rfl

def rrPlan (cache : KeyCache) (reply : PreviewRd.ReplyFn) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent cmd inp =>
    match RefreshRd.early R cmd inp.base.toList with
    | some acts => actionsPlan acts
    | none =>
      match rrPlanCached cache prov rows now R req with
      | some p => p
      | none =>
        match rrActions cache prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlanHash prov rows now req S
  | _ => reloadPlanHash prov rows now req S

theorem rrPlan_eq : @rrPlan = @planRRFCached := by
  funext cache reply prov rows now R req S
  simp only [rrPlan,planRRFCached,rrActions_eq]
  rfl

@[noinline] def readStore (cache : KeyCache) (inp : InputB) (D : StoreRd) : StoreRd :=
  let M := {TreeHeadMemo.reader cache D.reads with head := D.reads.head}
  let F := SnapshotPrefix.framed cache (memoHeads (SnapshotRootMemo.head M))
  let R := {F with snap := fun i p => if p = treePath then M.snap i p else F.snap i p}
  let E := {D with reads := tipRead R}
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if E.reads.main.contains n then {E with reads := SnapshotRootMemo.snapshot E.reads n} else E
  | _ => E

theorem readStore_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hd : D.Agrees st)
    (cache : KeyCache) (hc : cache.Valid D.reads) (inp : InputB) : readStore cache inp D = D := by
  unfold readStore
  simp only [TreeHeadMemo.reader_eq hl I hd.reads cache hc,memoHeads_eq,
    SnapshotRootMemo.head_eq,SnapshotPrefix.framed_eq cache hl I hd.reads hc]
  have hs : (fun i p => if p = treePath then D.reads.snap i p else D.reads.snap i p) = D.reads.snap := by
    funext i p
    split <;> rfl
  simp only [hs]
  rw [tipRead_eq I hd.reads]
  simp only [SnapshotRootMemo.snapshot_eq]
  split <;> simp

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd, req with
  | .ok D,.agent (.resolve ..) inp =>
    let E := readStore cache inp D
    let p := rrPlan cache replyF prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩
    if admitRd E (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
    else RdMachine.planResolveIndexed tab cache prov rows now req S
  | _,_ => CheckoutNumbered.nativePlan tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = CheckoutNumbered.nativePlan tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [plan,hr]
  | ok D =>
    cases req with
    | other q => simp only [plan,hr]
    | agent cmd inp =>
      cases cmd <;> try simp only [plan,hr]
      case resolve ids ws it rd j =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          have he : LandTextCache.plan tab cache prov rows now (.agent (.resolve ids ws it rd j) inp) S =
              RdMachine.planResolveSharedAdmission tab cache prov rows now (.agent (.resolve ids ws it rd j) inp) S := by
            cases rows <;> simp only [LandTextCache.plan,LandTreeMemo.plan,RdMachine.planBoundedReads,hr]
          rw [CheckoutNumbered.nativePlan_eq tab cache prov rows now _ S T h I hc ht,he]
          simp only [plan,hr,RdMachine.planResolveSharedAdmission,rrPlan_eq,
            readStore_eq (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr),
            RdMachine.resolveSharedRootStore_eq (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr)]

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact CheckoutNumbered.nativePlan_sound tab cache prov rows now req S T h I hc ht

#print axioms tryResolve_eq
#print axioms rrActions_eq
#print axioms rrPlan_eq
#print axioms readStore_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.ResolveEveryday
