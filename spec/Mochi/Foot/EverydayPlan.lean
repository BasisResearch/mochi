import Mochi.Foot.ResolvePrepared
import Mochi.Foot.CheckoutMergeTab

namespace Mochi.Foot.EverydayPlan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def tryResolve (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (rows : List (ChangeId × List Flag)) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (json : Bool) (inp : InputB) : Option (List Action) :=
  ResolvePrepared.acts tab cache R rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json

theorem tryResolve_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (rows now ids ws it rd json inp) :
    tryResolve tab cache R rows now ids ws it rd json inp =
      ResolveEveryday.tryResolve R rows now ids ws it rd json inp := by
  unfold tryResolve ResolveEveryday.tryResolve
  exact ResolvePrepared.acts_eq tab I hR ht cache hc _ _ _ _ _ _ _ _

def rrActions (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (R : Rd) (req : ReqB) : Option (List Action) :=
  match rows, req with
  | some rs,.agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then RefreshRd.tryRefresh R rs now ws j inp else none
  | some rs,.agent (.resolve ids ws it rd j) inp =>
    if prov && cachedGate cache R then tryResolve tab cache R rs now ids ws it rd j inp else none
  | _,_ => none

theorem rrActions_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (prov rows now req) : rrActions tab cache prov rows now R req =
      ResolveEveryday.rrActions cache prov rows now R req := by
  simp only [rrActions,ResolveEveryday.rrActions,tryResolve_eq tab I hR ht cache hc]
  rfl

def rrPlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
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
        match rrActions tab cache prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlanHash prov rows now req S
  | _ => reloadPlanHash prov rows now req S

theorem rrPlan_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (prov rows now req S) : rrPlan tab cache prov rows now R req S =
      ResolveEveryday.rrPlan cache replyF prov rows now R req S := by
  simp only [rrPlan,ResolveEveryday.rrPlan,rrActions_eq tab I hR ht cache hc]
  rfl

@[noinline] def readStore (tab : Option TabI) (cache : KeyCache) (inp : InputB) (D : StoreRd) : StoreRd :=
  let E := ResolveEveryday.readStore cache inp D
  {E with reads := LandTextCache.reader tab E.reads}

theorem readStore_eq (tab : Option TabI) {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hd : D.Agrees st)
    (cache : KeyCache) (hc : cache.Valid D.reads) (inp : InputB) : readStore tab cache inp D = D := by
  simp only [readStore,ResolveEveryday.readStore_eq hl I hd cache hc,LandTextCache.reader_eq]

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.resolve ..) inp =>
    let E := readStore tab cache inp D
    let p := rrPlan tab cache prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩
    if admitRd E (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
    else RdMachine.planResolveIndexed tab cache prov rows now req S
  | .ok D,.agent (.wsNew n none j) inp =>
    match CheckoutMergeTab.route tab cache now D.reads (.wsNew n none j) inp with
    | some acts => actionsPlan acts
    | none => CheckoutMerge.plan tab cache prov rows now req S
  | _,_ => CheckoutMerge.plan tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = CheckoutMerge.plan tab cache prov rows now req S := by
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
          simp only [plan,CheckoutMerge.plan,CheckoutMerge.route,ResolveEveryday.plan,hr,
            readStore_eq tab (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr),
            ResolveEveryday.readStore_eq (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr),
            rrPlan_eq tab (I st hs) hd.reads (ht st hs) cache (hc D hr)]
      case wsNew n base j =>
        cases base with
        | some i => rfl
        | none =>
          have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            simp only [plan,hr,CheckoutMergeTab.route_eq tab (h.2.2.2.2 st hs)
              (I st hs) hd.reads (ht st hs) cache (hc D hr)]
            cases ha : CheckoutMerge.route cache now D.reads (.wsNew n none j) inp with
            | none => rfl
            | some acts => simp only [CheckoutMerge.plan,hr,ha]

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact CheckoutMerge.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms tryResolve_eq
#print axioms rrActions_eq
#print axioms rrPlan_eq
#print axioms readStore_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.EverydayPlan
