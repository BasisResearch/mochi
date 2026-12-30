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

/-- **The baseline definition, kept under a stable name** (POLICY-A, Kiran 2026-12-23).
`rrPlan` below is proved equal to it by `rrPlan_eq_stock`. -/
def rrPlan_stock (tab : Option TabI) (cache : KeyCache) (prov : Bool)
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

/-- The same cascade, saying which arm answered.
WHY. On production's conflicted head this function is 10,436 MB of the resolve child's
13,707 MB and 190,858 ms of its 203,888 ms request -- measured with the stage markers in
`plan`, which showed `readStore` costing 4 s and 313 MB and `admitRd` returning true, so
`planResolveIndexed` never runs and everything else is here. The cascade has four exits and
the last one, `reloadPlanHash`, is handed `⟨S.bytes,S.l,.ok default⟩` by `plan`: a DEFAULT
state, so it reloads the whole store from bytes inside the request. These markers say
whether that is the exit being taken, instead of inferring it from the size. -/
def rrPlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent cmd inp =>
    match RefreshRd.early R cmd inp.base.toList with
    | some acts =>
      dbg_trace s!"mochid: rrPlan arm: early answered acts={acts.length}"
      actionsPlan acts
    | none =>
      dbg_trace "mochid: rrPlan arm: early declined"
      match rrPlanCached cache prov rows now R req with
      | some p =>
        dbg_trace s!"mochid: rrPlan arm: cached answered batch={p.batch.isSome}"
        p
      | none =>
        dbg_trace "mochid: rrPlan arm: cached declined"
        match rrActions tab cache prov rows now R req with
        | some acts =>
          dbg_trace s!"mochid: rrPlan arm: actions answered acts={acts.length}"
          actionsPlan acts
        | none =>
          dbg_trace "mochid: rrPlan arm: actions declined -- falling back to reloadPlanHash (RELOADS THE WHOLE STORE)"
          reloadPlanHash prov rows now req S
  | _ =>
    dbg_trace "mochid: rrPlan arm: not an agent request -- reloadPlanHash"
    reloadPlanHash prov rows now req S

/-- **The same plan.** `dbg_trace` is `dbgTrace`, which is `fun _ f => f ()`. -/
theorem rrPlan_apply_stock (tab cache prov rows now R req S) :
    rrPlan tab cache prov rows now R req S = rrPlan_stock tab cache prov rows now R req S := by
  unfold rrPlan rrPlan_stock dbgTrace
  rfl

theorem rrPlan_eq_stock : @rrPlan = @rrPlan_stock := by
  funext tab cache prov rows now R req S
  exact rrPlan_apply_stock tab cache prov rows now R req S

theorem rrPlan_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (prov rows now req S) :
    rrPlan tab cache prov rows now R req S = EverydayPlan.rrPlan tab cache prov rows now R req S := by
  rw [rrPlan_apply_stock]
  simp only [rrPlan_stock,EverydayPlan.rrPlan,rrActions_eq tab hl I hR ht cache hc]
  rfl

/-- **The baseline definition, kept under a stable name** so the instrumented one can be
proved equal to it (POLICY-A, Kiran 2026-12-23). Nothing calls this; it exists to be the
right-hand side of `plan_eq_stock`, and every proof below goes through it. -/
@[noinline] def plan_stock (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.resolve ..) inp =>
    let E := EverydayPlan.readStore tab cache inp D
    let p := rrPlan_stock tab cache prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩
    if admitRd E (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
    else RdMachine.planResolveIndexed tab cache prov rows now req S
  | _,_ => EverydayPlan.plan tab cache prov rows now req S

/-- The same plan, with the resolve arm's four stages named in the journal.
WHY HERE. A resolve on production's conflicted head reaches 11,938-13,703 MB of child
private memory -- the pair `mochid_fork.c` caps on -- while the parent peaks at 467 MB, and
the fork-boundary markers put all of it after the store read and before any plan exists.
Every wrapper above this point is an identity for a resolve: `MappedLand.ready` is the
identity, `MappedLand.numberedBase` is `none` (it opens on `.land`), so its `run` is unreachable,
and `AttemptMemo.refresh` takes its `| _ => f S` branch. This arm is therefore the whole of
a resolve's plan, and these four stages are the only places the memory can be.

What each marker answers, in order:
* `readStore` rebuilds readers and a framed prefix that `EverydayPlan.readStore_eq` proves
  equal to the `D` it was handed -- so it is worth knowing what it costs to reproduce it;
* `rrPlan` tries `early`, then `rrPlanCached`, then `rrActions`, and FALLS BACK to
  `reloadPlanHash` on `⟨S.bytes,S.l,.ok default⟩` -- a default state, so that fallback
  reloads the whole store from bytes inside this request;
* `admitRd` decides whether the plan just computed is kept at all. Note it is TRUE whenever
  `p.batch` is `none`, whatever the base tree, so a batchless plan is kept even on a
  tree-conflicted base. `batch=` is printed next to it because the two together are what
  make the last stage reachable;
* `planResolveIndexed` is a SECOND full planner over `S`, run only when the first result is
  discarded. The marker says plainly when a resolve pays for two.

`dbg_trace` is legal in pure code and writes to the stderr a forked plan child inherits,
which is the daemon's journal; journald timestamps each line, so the per-stage wall-clock
comes from the journal. Each marker interpolates a field of the value before it, so the
stages are ordered by data dependency rather than by `let` happening to be strict. -/
@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.resolve ..) inp =>
    dbg_trace "mochid: resolve stage: begin"
    let E := EverydayPlan.readStore tab cache inp D
    dbg_trace s!"mochid: resolve stage: readStore main={E.reads.main.size}"
    let p := rrPlan tab cache prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩
    dbg_trace s!"mochid: resolve stage: rrPlan batch={p.batch.isSome} server={p.server.length}"
    let a := admitRd E (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
    dbg_trace s!"mochid: resolve stage: admitRd={a}"
    if a then p
    else
      dbg_trace "mochid: resolve stage: planResolveIndexed (a SECOND full planner)"
      RdMachine.planResolveIndexed tab cache prov rows now req S
  | _,_ => EverydayPlan.plan tab cache prov rows now req S

/-- **The same plan.** `dbg_trace` is `dbgTrace`, which is `fun _ f => f ()`, and a `let`
is zeta-reducible, so the instrumented arm reduces to the stock one definitionally.
POLICY-A's canonical orientation: the new definition on the left. -/
theorem plan_apply_stock (tab cache prov rows now req S) :
    plan tab cache prov rows now req S = plan_stock tab cache prov rows now req S := by
  unfold plan plan_stock dbgTrace
  simp only [rrPlan_apply_stock]

theorem plan_eq_stock : @plan = @plan_stock := by
  funext tab cache prov rows now req S
  exact plan_apply_stock tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = EverydayPlan.plan tab cache prov rows now req S := by
  rw [plan_apply_stock]
  cases hr : S.rd with
  | error e => cases req <;> simp only [plan_stock,hr]
  | ok D =>
    cases req with
    | other q => simp only [plan_stock,hr]
    | agent cmd inp =>
      cases cmd <;> try simp only [plan_stock,hr]
      case resolve ids ws it rd j =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          simp only [plan_stock,EverydayPlan.plan,hr,EverydayPlan.readStore_eq tab (h.2.2.2.2 st hs)
            (I st hs) hd cache (hc D hr),← rrPlan_apply_stock,
            rrPlan_eq tab (h.2.2.2.2 st hs) (I st hs) hd.reads (ht st hs) cache (hc D hr)]

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht]
  exact EverydayPlan.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms tryResolve_eq
#print axioms rrActions_eq
#print axioms rrPlan_apply_stock
#print axioms rrPlan_eq_stock
#print axioms rrPlan_eq
#print axioms plan_apply_stock
#print axioms plan_eq_stock
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.EverydayIndexed
