import Mochi.Foot.ResolveTabReply
import Mochi.Foot.EverydayPlan

namespace Mochi.Foot.EverydayIndexed
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def tryResolve (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (rows : List (ChangeId × List Flag)) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (json : Bool) (inp : InputB) : Option (List Action) :=
  ResolveTabReply.acts tab cache R rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json

theorem tryResolve_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (rows now ids ws it rd json inp) :
    tryResolve tab cache R rows now ids ws it rd json inp =
      EverydayPlan.tryResolve tab cache R rows now ids ws it rd json inp := by
  unfold tryResolve EverydayPlan.tryResolve
  rw [ResolveTabReply.acts_eq tab hl I hR ht cache hc]
  exact ResolveIndexed.acts_eq tab hl I hR ht cache hc _ _ _ _ _ _ _ _

def rrActions (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (R : Rd) (req : ReqB) : Option (List Action) :=
  match rows,req with
  | some rs,.agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then RefreshRd.tryRefresh R rs now ws j inp else none
  | some rs,.agent (.resolve ids ws it rd j) inp =>
    if prov && cachedGate cache R then tryResolve tab cache R rs now ids ws it rd j inp else none
  | _,_ => none

theorem rrActions_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (prov rows now req) :
    rrActions tab cache prov rows now R req = EverydayPlan.rrActions tab cache prov rows now R req := by
  simp only [rrActions,EverydayPlan.rrActions,tryResolve_eq tab hl I hR ht cache hc]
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

theorem rrPlan_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (prov rows now req S) :
    rrPlan tab cache prov rows now R req S = EverydayPlan.rrPlan tab cache prov rows now R req S := by
  simp only [rrPlan,EverydayPlan.rrPlan,rrActions_eq tab hl I hR ht cache hc]
  rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.resolve ..) inp =>
    let E := EverydayPlan.readStore tab cache inp D
    let p := rrPlan tab cache prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩
    if admitRd E (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
    else RdMachine.planResolveIndexed tab cache prov rows now req S
  | _,_ => EverydayPlan.plan tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = EverydayPlan.plan tab cache prov rows now req S := by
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
          simp only [plan,EverydayPlan.plan,hr,EverydayPlan.readStore_eq tab (h.2.2.2.2 st hs)
            (I st hs) hd cache (hc D hr),rrPlan_eq tab (h.2.2.2.2 st hs) (I st hs) hd.reads (ht st hs) cache (hc D hr)]

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact EverydayPlan.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms tryResolve_eq
#print axioms rrActions_eq
#print axioms rrPlan_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.EverydayIndexed
