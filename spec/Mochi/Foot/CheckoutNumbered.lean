import Mochi.Foot.TreeHeadMemo
import Mochi.Foot.CheckoutSaved
import Mochi.Foot.WsNewLocal
import Mochi.Foot.LandTextCache
import Mochi.Foot.SnapshotPrefix
import Mochi.Foot.CheckoutTree
import Mochi.Foot.ClientPlan

/-! Numbered workspace creation uses the same saved/flat checkout as the head
route. A missing saved base retains compact historical reconstruction. -/
namespace Mochi.Foot.CheckoutNumbered
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def checkout (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) : List Action :=
  ((Direct.checkoutItemsSaved old tab now json ws R i (wsDir ws) (.change i)).map WsNewB.Item.toAct).dropLast ++
    [event now "workspace_new" [("workspace", .str ws), ("base", (Base.change i).toJ)], .exit exitOk]

theorem query_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old tab now json ws i) :
    CheckoutTree.actions cache old tab now json ws R i = checkout old tab now json ws R i :=
  CheckoutTree.actions_eq hl I hR cache hc old tab now json ws i

theorem checkout_eq (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (ho : ∀ c rows, old = some (c,rows) → rows = FlatBootReuse.canonical R c)
    (now json ws i) :
    checkout old tab now json ws R i =
      checkoutActs now json ws st (st.changeView i) (wsDir ws) (.change i) := by
  unfold checkout
  rw [Direct.checkoutItemsSaved_eq I hR old tab ht now json ws i _ _]
  · exact checkoutActsTab_eq tab I hR ht now json ws i (wsDir ws) (.change i)
  · intro c rows hs hc
    simpa only [← hc] using ho c rows hs

@[noinline] def numbered (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (cache : KeyCache) (now : Nat) (R : Rd) (n : String) (i : Nat) (j : Bool)
    (inp : InputB) : Plan :=
  let Q := LandTextCache.reader tab (TreeHeadMemo.reader cache R)
  actionsPlan (
    if !validWsName n then failA j s!"invalid workspace name {n}" else
    if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
    if readMainHas Q i then CheckoutTree.actions cache old tab now j n Q i
    else failA j s!"change {i} has not landed")

theorem numbered_eq (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    {R : Rd} {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache : KeyCache)
    (hc : cache.Valid R)
    (ho : ∀ c rows, old = some (c,rows) → rows = FlatBootReuse.canonical R c)
    (prov rows now n i j inp S) :
    numbered old tab cache now R n i j inp =
      RdMachine.planWsKey prov rows now R (.agent (.wsNew n (some i) j) inp) S := by
  have hs : readSides R = sides st := funext (readSides_eq hR I)
  simp only [numbered,LandTextCache.reader_eq,TreeHeadMemo.reader_eq hl I hR cache hc,
    query_eq hl I hR cache hc,RdMachine.planWsKey,checkout_eq old tab I hR ht ho,readViewKey_eq I hR,
    readView_eq hR I,hs,checkoutV_eq]

theorem old_numbered_eq_key (tab cache prov rows now n i j inp S T D)
    (h : RdMachine.RelF2 S T) (I : InvSnap T) (hd : S.rd = .ok D)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    LandTextCache.plan tab cache prov rows now (.agent (.wsNew n (some i) j) inp) S =
      RdMachine.planWsKey prov rows now D.reads (.agent (.wsNew n (some i) j) inp) S := by
  rw [LandTextCache.plan_sound tab cache prov rows now _ S T h I hc ht,
    RdMachine.mkOfGTU_nonland prov rows now _ T rfl]
  simp only [RepairGate.guardB,TreeGate.checkedReqB,TextGate.checked,
    RepairGate.guard,Bool.false_eq_true,ite_false]
  symm
  simpa only [RdMachine.planKey,RdMachine.planWsCached,hd,isWs,ite_true] using
    RdMachine.planKey_sound prov rows now (.agent (.wsNew n (some i) j) inp) S T h I

@[noinline] def plan (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.wsNew n (some i) j) inp => numbered old tab cache now D.reads n i j inp
  | _,_ => LandTextCache.plan tab cache prov rows now req S

theorem plan_eq (old tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab)
    (ho : ∀ D c rs, S.rd = .ok D → old = some (c,rs) → rs = FlatBootReuse.canonical D.reads c) :
    plan old tab cache prov rows now req S = LandTextCache.plan tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [plan,hr]
  | ok D =>
    cases req with
    | other q => simp only [plan,hr]
    | agent cmd inp =>
      cases cmd <;> try (simp only [plan,hr])
      case wsNew n base j =>
        cases base with
        | none => rfl
        | some i =>
          simp only [plan,hr]
          have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            rw [numbered_eq old tab (h.2.2.2.2 st hs) (I st hs) hd.reads (ht st hs)
              cache (hc D hr) (fun c rs => ho D c rs hr)]
            exact (old_numbered_eq_key tab cache prov rows now n i j inp S T D h I hr hc ht).symm

theorem plan_sound (old tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab)
    (ho : ∀ D c rs, S.rd = .ok D → old = some (c,rs) → rs = FlatBootReuse.canonical D.reads c) :
    plan old tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq old tab cache prov rows now req S T h I hc ht ho]
  exact LandTextCache.plan_sound tab cache prov rows now req S T h I hc ht

def nativePlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan := plan none tab cache prov rows now req S

theorem nativePlan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    nativePlan tab cache prov rows now req S = LandTextCache.plan tab cache prov rows now req S := by
  apply plan_eq none tab cache prov rows now req S T h I hc ht
  intro D c rs hd he
  cases he

theorem nativePlan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    nativePlan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [nativePlan_eq tab cache prov rows now req S T h I hc ht]
  exact LandTextCache.plan_sound tab cache prov rows now req S T h I hc ht

/-- The local client's numbered checkout: the daemon's `numbered`, so each file
is read off the key cache rather than by its own walk of main. -/
def clientPlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.wsNew n (some i) j) inp => numbered none tab cache now D.reads n i j inp
  | _,_ => clientPlanTab tab prov rows now req S

theorem clientPlan_eq {D : Mochi.Disk.RdTables} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (tab : Option TabI) (hT : TabIFor st tab)
    (cache : KeyCache) (hc : cache.Valid (clientStore D).reads)
    (prov rows now req) :
    clientPlan tab cache prov rows now req (clientSnap D objects lb) =
      loadedPlan prov rows now req (loadedSnap objects lb) st := by
  have hrd : (clientSnap D objects lb).rd = .ok (clientStore D) := rfl
  have hT' : ∀ s, (loadedSnap objects lb).st = .ok s → TabIFor s tab := by
    intro s hs
    rw [loadedSnap, hl] at hs
    cases hs
    exact hT
  have hc' : ∀ A, (clientSnap D objects lb).rd = .ok A → cache.Valid A.reads := by
    intro A hA
    rw [hrd] at hA
    cases hA
    exact hc
  cases req with
  | other q => exact clientPlanTab_eq hl I hD tab hT prov rows now _
  | agent cmd inp =>
    cases cmd <;> try exact clientPlanTab_eq hl I hD tab hT prov rows now _
    case wsNew n base j =>
      cases base with
      | none => exact clientPlanTab_eq hl I hD tab hT prov rows now _
      | some i =>
        exact nativePlan_sound tab cache prov rows now (.agent (.wsNew n (some i) j) inp) _ _
          (clientSnap_rel hl I hD) (invSnap_loadedSnap hl I) hc' hT'

#print axioms clientPlan_eq
#print axioms checkout_eq
#print axioms query_eq
#print axioms numbered_eq
#print axioms old_numbered_eq_key
#print axioms plan_eq
#print axioms plan_sound
#print axioms nativePlan_eq
#print axioms nativePlan_sound
end Mochi.Foot.CheckoutNumbered
