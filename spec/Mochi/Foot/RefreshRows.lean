import Mochi.Foot.RequestHeads

/-! A single-frontier refresh only observes open landing IDs of its own
workspace. If compact metadata shows that this workspace has never landed,
that projection is empty even when no historical flags table is available.
This does not assert that the global flag table is empty. All other requests
retain the original planner. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def hasWorkspace (st : FState) (w : String) : Bool :=
  st.storeOrder.toList.any fun i => (st.changes[i]?.map fun o => o.info.agent == w).getD false

theorem store_agent_ne (st : FState) (w : String) (hn : hasWorkspace st w = false) :
    ∀ c ∈ storeOf st, c.info.agent ≠ w := by
  intro c hc
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hc
  cases ho : st.changes[i]? with
  | none => simp only [ho,Option.map_none] at he; cases he
  | some o =>
    simp only [ho,Option.map_some,Option.some.injEq] at he
    subst c
    have h := (List.any_eq_false.mp hn) i hi
    have ha : o.info.agent ≠ w := by simpa [ho] using h
    exact ha

def workspaceOpenFlag (w : String) (it : Item) : Bool :=
  it.isOpen && it.id.startsWith "L" &&
    (match it.json with
     | .obj fs => match fs.lookup "workspace" with
       | some (.str x) => x == w
       | _ => false
     | _ => false)

def chooseWorkspaceOpen (w : String) (it : Item) : Option String :=
  if workspaceOpenFlag w it then some it.id else none

theorem chooseWorkspaceOpen_list (w : String) (its : List Item) :
    its.filterMap (chooseWorkspaceOpen w) = (its.filter (workspaceOpenFlag w)).map (·.id) := by
  induction its with
  | nil => rfl
  | cons it its ih =>
    simp only [List.filterMap_cons,List.filter_cons,chooseWorkspaceOpen]
    split <;> simp_all

theorem chooseWorkspaceOpen_file (w : String) (f : Nat) (p : List String) :
    chooseWorkspaceOpen w (fileItem f p) = none := by
  simp [chooseWorkspaceOpen,workspaceOpenFlag,fileItem,List.lookup]

theorem chooseWorkspaceOpen_tree (w : String) (src : Repo.Src) (f : Nat) :
    chooseWorkspaceOpen w (treeItem src f) = none := by
  simp [chooseWorkspaceOpen,workspaceOpenFlag,treeItem,List.lookup]

theorem chooseWorkspaceOpen_dropped (w : String) (src : Repo.Src) (f : Nat) (cs : List ChangeId) :
    chooseWorkspaceOpen w (droppedItem src f cs) = none := by
  simp [chooseWorkspaceOpen,workspaceOpenFlag,droppedItem,List.lookup]

theorem landing_workspace_none (st : FState) (S : List (Change R)) (M : List ChangeId)
    (w : String) (hn : ∀ c ∈ S, c.info.agent ≠ w) (i : ChangeId) (fs : List Flag) :
    (landingItem st S M i fs).bind (chooseWorkspaceOpen w) = none := by
  unfold landingItem
  cases hf : S.find? (·.id == i) with
  | none => rfl
  | some c =>
    have ha := hn c (List.mem_of_find?_eq_some hf)
    simp [chooseWorkspaceOpen,workspaceOpenFlag,List.lookup,ha]

theorem openOf_none (st : FState) (w : String) (hn : hasWorkspace st w = false) :
    openOf st w = [] := by
  unfold openOf items
  dsimp only
  cases hr : replay (storeOf st) (mainOf st) with
  | error e => rfl
  | ok ins =>
    change List.map (fun it : Item => it.id) (List.filter (workspaceOpenFlag w) _) = []
    rw [← chooseWorkspaceOpen_list]
    simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,
      chooseWorkspaceOpen_file,chooseWorkspaceOpen_tree,chooseWorkspaceOpen_dropped,
      List.filterMap_filterMap,
      landing_workspace_none st (storeOf st) (mainOf st) w (store_agent_ne st w hn)]
    simp



theorem openOfI_nil_rows (st : FState) (w : String) :
    openOfI (itemsC []) st w = [] := by
  rw [← openOfRows_eq]
  rfl

theorem refreshOnFIK_nil_eq (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n h : ChangeId)
    (hn : hasWorkspace st (wsId ws) = false) :
    refreshOnFIK (itemsC []) rep inp json ws o l st n h =
      refreshOnFHK rep inp json ws o l st n h := by
  unfold refreshOnFIK refreshOnFHK
  rw [openOfI_nil_rows,openOf_none st (wsId ws) hn]

theorem refreshActsOnRK_nil_eq (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (h : ChangeId)
    (hf : st.frontier = [h]) (hn : hasWorkspace st (wsId ws) = false) :
    refreshActsOnRK [] rep inp json ws o l st = refreshActsOnHK rep inp json ws o l st := by
  simp only [refreshActsOnRK,refreshActsOnHK,hf,refreshOnFIK_nil_eq rep inp json ws o l st _ _ hn]
  rfl

theorem runAOnGRR_refresh_nil_eq (hot : Bool) (inp : Input) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (h : ChangeId)
    (hf : st.frontier = [h]) (hn : hasWorkspace st (wsId ws) = false) :
    runAOnGRR hot [] (.refresh ws json) inp o l st = runAOnGHK hot (.refresh ws json) inp o l st := by
  cases hot with
  | false => rfl
  | true => exact refreshActsOnRK_nil_eq _ inp json ws o l st h hf hn

#print axioms refreshActsOnRK_nil_eq
#print axioms runAOnGRR_refresh_nil_eq
end Mochi.Impl.Agent

namespace Mochi.Remote
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem mkOfGT_refresh_nil_eq (prov : Bool) (now : Nat) (ws : String) (json : Bool) (inp : InputB)
    (S : SnapT) (st : FState) (h : ChangeId) (hs : S.st = .ok st)
    (hf : st.frontier = [h]) (hn : hasWorkspace st (wsId ws) = false) :
    mkOfGT prov (some []) none none now (.agent (.refresh ws json) inp) S =
      mkOfGT prov none none none now (.agent (.refresh ws json) inp) S := by
  have hr (hot : Bool) (rows : Option (List (ChangeId × List Flag))) (i : Input) :
      retryFixKP hot rows none (.refresh ws json) i ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st = none := by
    cases hot <;> rfl
  simp only [mkOfGT,ReqB.toReq,planOnXKPT,fixPlanKPT,hs,hr]
  simp only [planOnBRRT,planOnBHT,agentOnBRRT,agentOnBHT,hs,
    runAOnGRR_refresh_nil_eq _ _ json ws _ _ st h hf hn]

#print axioms mkOfGT_refresh_nil_eq
end Mochi.Remote

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def workspaceAt (cache : KeyCache) (R : Rd) (w : String) (i : ChangeId) : Bool :=
  match cache.entries[i]? with
  | some m => m.info.agent == w
  | none => (R.obj i |>.map fun o => o.info.agent == w).getD false

theorem workspaceAt_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (w : String) (i : ChangeId) :
    workspaceAt cache R w i = (R.obj i |>.map fun o => o.info.agent == w).getD false := by
  unfold workspaceAt
  cases hi : cache.entries[i]? with
  | none => rfl
  | some m =>
    obtain ⟨o,ho,hm⟩ := hc i m hi
    rw [← hm]
    simp only [changeKeys,ho,Option.map_some,Option.getD_some]

def hasWorkspaceCached (cache : KeyCache) (R : Rd) (w : String) : Bool :=
  R.storeOrder.toList.any (workspaceAt cache R w)

theorem hasWorkspaceCached_eq (cache : KeyCache) {R : Rd} {st : FState}
    (hc : cache.Valid R) (hR : R.Agrees st) (w : String) :
    hasWorkspaceCached cache R w = hasWorkspace st w := by
  unfold hasWorkspaceCached hasWorkspace
  rw [hR.storeOrder]
  congr 1
  funext i
  rw [workspaceAt_eq cache R hc,hR.obj i]

end Mochi.Foot

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planRefreshRows (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,rows,req with
  | .ok D,none,.agent (.refresh ws _) _ =>
    if !hasWorkspaceCached cache D.reads (wsId ws) then
      match cachedFrontier cache D.reads with
      | [_] => planMemoKeys cache prov (some []) now req S
      | _ => planMemoKeys cache prov rows now req S
    else planMemoKeys cache prov rows now req S
  | _,_,_ => planMemoKeys cache prov rows now req S

theorem planRefreshRows_sound (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshRows cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  have hp := planMemoKeys_sound cache prov rows now req S T h I hc
  cases hr : S.rd with
  | error e =>
    cases rows <;> cases req <;> simpa only [planRefreshRows,hr] using hp
  | ok D =>
    cases rows with
    | some rs =>
      cases req <;> simpa only [planRefreshRows,hr] using hp
    | none =>
      cases req with
      | other r => simpa only [planRefreshRows,hr] using hp
      | agent cmd inp =>
        cases cmd <;> try simpa only [planRefreshRows,hr] using hp
        case refresh ws j =>
          have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            simp only [planRefreshRows,hr]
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
                  rw [planMemoKeys_sound cache prov (some []) now _ S T h I hc,
                    mkOfGT_refresh_nil_eq prov now ws j inp T st f hs hf' hn']
                | cons x xs => exact hp
            · exact hp

theorem planRefreshRows_eq (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshRows cache prov rows now req S = planMemoKeys cache prov rows now req S := by
  rw [planRefreshRows_sound cache prov rows now req S T h I hc,
    planMemoKeys_sound cache prov rows now req S T h I hc]

#print axioms openOf_none
#print axioms hasWorkspaceCached_eq
#print axioms planRefreshRows_sound
#print axioms planRefreshRows_eq
end Mochi.Remote.RdMachine
