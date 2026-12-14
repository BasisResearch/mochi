import Mochi.Foot.RefreshRows

/-! Refresh shares its head/base reader values for one attempt and uses the
existing compact metadata gate. The result remains the original guarded
planner under the existing pinned-reader and cache contracts. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

@[noinline] def memoSnapshot (R : Rd) (c : ChangeId) : Rd :=
  let Q := memoHeads {R with head := R.snap c}
  {R with snap := fun i => if i == c then Q.head else R.snap i}

theorem memoSnapshot_eq (R : Rd) (c : ChangeId) : memoSnapshot R c = R := by
  unfold memoSnapshot
  rw [memoHeads_eq]
  have he : (fun i => if i == c then R.snap c else R.snap i) = R.snap := by
    funext i
    by_cases hi : i = c <;> simp [hi]
  change {R with snap := (fun i => if i == c then R.snap c else R.snap i)} = R
  rw [he]

@[noinline] def refreshReadStore (D : StoreRd) (inp : InputB) : StoreRd :=
  let E := requestStore D
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if E.reads.main.contains n then {E with reads := memoSnapshot E.reads n} else E
  | _ => E

theorem refreshReadStore_eq {D : StoreRd} {st : FState} (I : st.Inv) (hd : D.Agrees st)
    (inp : InputB) : refreshReadStore D inp = D := by
  unfold refreshReadStore
  rw [requestStore_eq I hd]
  split <;> simp [memoSnapshot_eq]


def rrActionsCached (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) : Option (List Action) :=
  match rows, req with
  | some rs, .agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then RefreshRd.tryRefresh R rs now ws j inp else none
  | some rs, .agent (.resolve ids ws it rd j) inp =>
    if prov && cachedGate cache R then ResolveRd.tryResolve R rs now ids ws it rd j inp else none
  | _, _ => none

def rrPlanCached (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) : Option Plan :=
  match rows, req with
  | some rs, .agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then RefreshRd.tryPlan R rs now ws j inp else none
  | _, _ => none

def planRRFCached (cache : KeyCache) (_reply : PreviewRd.ReplyFn) (prov : Bool)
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
        match rrActionsCached cache prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlanHash prov rows now req S
  | _ => reloadPlanHash prov rows now req S

theorem planRRFCached_eq (cache : KeyCache) (reply prov rows now R req S)
    (hc : cache.Valid R) :
    planRRFCached cache reply prov rows now R req S = planRRF reply prov rows now R req S := by
  simp only [planRRFCached,planRRF,rrPlanCached,rrPlan,rrActionsCached,rrActions,
    cachedGate_eq cache R hc,reloadPlanHash_eq]
  rfl

end Mochi.Foot
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planRefreshCached (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.refresh _ _) inp =>
    let E := refreshReadStore D inp
    RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req)
      (Thunk.mk fun _ => guardStateHash S)
      (planRRFCached cache replyF prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩)
  | _,_ => planMemoKeys cache prov rows now req S

theorem planRefreshCached_sound (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshCached cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  cases hr : S.rd with
  | error e =>
    cases req <;> simpa only [planRefreshCached,hr] using planMemoKeys_sound cache prov rows now _ S T h I hc
  | ok D =>
    cases req with
    | other r => simpa only [planRefreshCached,hr] using planMemoKeys_sound cache prov rows now _ S T h I hc
    | agent cmd inp =>
      cases cmd <;> try simpa only [planRefreshCached,hr] using planMemoKeys_sound cache prov rows now _ S T h I hc
      case refresh ws j =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          have hb : S.bytes = T.bytes := by simp only [SnapF.bytes,SnapT.bytes,h.1,h.2.1]
          have hl : FState.loadB S.bytes S.l = .ok st := by rw [hb,h.2.2.1]; exact h.2.2.2.2 st hs
          simp only [planRefreshCached,hr,refreshReadStore_eq (I st hs) hd]
          rw [planRRFCached_eq cache _ _ _ _ _ _ _ (hc D hr),
            planRRF_eq replyF hl (I st hs) hd.reads,
            RepairGate.guardLazy_eq,guardStateHash_eq,guardStateLinear_eq,guardState_eq S T h,
            mkOfGT_eq]
          simp only [RepairGate.guardB,SnapT.ofT,hs,hb,h.2.2.1]
          rfl

theorem planRefreshCached_eq (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshCached cache prov rows now req S = planMemoKeys cache prov rows now req S := by
  rw [planRefreshCached_sound cache prov rows now req S T h I hc,
    planMemoKeys_sound cache prov rows now req S T h I hc]

#print axioms memoSnapshot_eq
#print axioms refreshReadStore_eq
#print axioms planRRFCached_eq
#print axioms planRefreshCached_sound
#print axioms planRefreshCached_eq
end Mochi.Remote.RdMachine

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot
def planRefreshRowsCached (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,rows,req with
  | .ok D,none,.agent (.refresh ws _) _ =>
    if !hasWorkspaceCached cache D.reads (wsId ws) then
      match cachedFrontier cache D.reads with
      | [_] => planRefreshCached cache prov (some []) now req S
      | _ => planRefreshCached cache prov rows now req S
    else planRefreshCached cache prov rows now req S
  | _,_,_ => planRefreshCached cache prov rows now req S

theorem planRefreshRowsCached_sound (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshRowsCached cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  have hp := planRefreshCached_sound cache prov rows now req S T h I hc
  cases hr : S.rd with
  | error e =>
    cases rows <;> cases req <;> simpa only [planRefreshRowsCached,hr] using hp
  | ok D =>
    cases rows with
    | some rs =>
      cases req <;> simpa only [planRefreshRowsCached,hr] using hp
    | none =>
      cases req with
      | other r => simpa only [planRefreshRowsCached,hr] using hp
      | agent cmd inp =>
        cases cmd <;> try simpa only [planRefreshRowsCached,hr] using hp
        case refresh ws j =>
          have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            simp only [planRefreshRowsCached,hr]
            split
            · next hn =>
              have hn' : hasWorkspace st (wsId ws) = false := by
                simpa [hasWorkspaceCached_eq cache (hc D hr) hd.reads] using hn
              cases hf : cachedFrontier cache D.reads with
              | nil => exact hp
              | cons f fs =>
                cases fs with
                | nil =>
                  have hf' : st.frontier = [f] := by
                    simpa only [cachedFrontier_eq cache D.reads (hc D hr),readFrontier_eq hd.reads] using hf
                  rw [planRefreshCached_sound cache prov (some []) now _ S T h I hc,
                    mkOfGT_refresh_nil_eq prov now ws j inp T st f hs hf' hn']
                | cons x xs => exact hp
            · exact hp

theorem planRefreshRowsCached_eq (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshRowsCached cache prov rows now req S = planRefreshRows cache prov rows now req S := by
  rw [planRefreshRowsCached_sound cache prov rows now req S T h I hc,
    planRefreshRows_sound cache prov rows now req S T h I hc]


#print axioms planRefreshRowsCached_sound
#print axioms planRefreshRowsCached_eq
end Mochi.Remote.RdMachine
