import Mochi.Foot.LocalLandPrepared
import Mochi.Foot.LandTreeMemo
import Mochi.Foot.ConflictsCold

/-! A local refresh/resolve shares the existing prepared reader. The original
client builds a flat prefix table that neither command's planner reads. -/
namespace Mochi.Foot.LocalRefreshResolve
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

theorem refresh_table_irrelevant (tab : Option TabI) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (S : RdMachine.SnapF) :
    clientPlanTab tab prov rows now (.agent (.refresh ws json) inp) S =
      clientPlanTab none prov rows now (.agent (.refresh ws json) inp) S := by
  rfl

theorem resolve_table_irrelevant (tab : Option TabI) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ids : List String) (ws it : String) (reads : List (List String))
    (json : Bool) (inp : InputB) (S : RdMachine.SnapF) :
    clientPlanTab tab prov rows now (.agent (.resolve ids ws it reads json) inp) S =
      clientPlanTab none prov rows now (.agent (.resolve ids ws it reads json) inp) S := by
  rfl

/-- Share expanded tree operations between the head and historical roots.
Per-file snapshots retain P2's existing bounded key-at-a-time reader. -/
@[noinline] def rootReader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let get := LandTreeMemo.lookup Q (LandTreeMemo.ops Q)
  let root := Thunk.mk fun _ => LandTreeMemo.head Q get
  let trees := Thunk.mk fun _ => LandTreeMemo.table cache R get treePath
  let K := snapshotKeysReader cache R
  {K with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => match p with
      | [] => if R.main.contains i then trees.get.getD i (FRC.empty []) else R.snap i []
      | _::_ => K.snap i p}

theorem rootReader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : rootReader cache R = R := by
  have hh := congrArg Rd.head (LandTreeMemo.reader_eq cache hl I hR hc)
  change (fun p => if p = treePath then
    (Thunk.mk fun _ => LandTreeMemo.head (snapshotTreeReader cache R)
      (LandTreeMemo.lookup (snapshotTreeReader cache R) (LandTreeMemo.ops (snapshotTreeReader cache R)))).get
    else R.head p) = R.head at hh
  unfold rootReader
  dsimp only
  rw [hh, LandTreeMemo.table_eq cache R _ (LandTreeMemo.lookup_eq _)]
  change LocalLand.treeReader cache R = R
  rw [LocalLand.treeReader_eq, snapshotKeysReader_eq hl I hR cache hc]

/-- Share the prepared reader between cold flags and the complete plan. -/
@[noinline] def prepare (D : RdTables) (tm : Option Mmap) : PreparedCompact :=
  let data := LocalLand.fusedData D tm
  {data with store := {data.store with reads := tipRead (memoHeads (rootReader data.keys data.store.reads))}}

theorem prepare_eq {D : RdTables} {tm : Option Mmap} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb)
    (hT : TextIndexWritten D tm) : prepare D tm = LocalLand.fusedData D tm := by
  let data := LocalLand.fusedData D tm
  have hd : data.store = clientStoreTexts D tm := by
    change (LocalLand.fusedData D tm).store = _
    rw [LocalLand.fusedData_eq]
    exact LocalLand.compactStore_eq hl I hD hT
  have ha : data.store.reads.Agrees st := by
    rw [hd]
    exact (clientStoreTexts_agrees hl I hD hT).reads
  change {data with store := {data.store with reads := tipRead (memoHeads (rootReader data.keys data.store.reads))}} = data
  rw [memoHeads_eq, rootReader_eq hl I ha data.keys (LocalLand.fused_keys_valid D tm), tipRead_eq I ha]

@[noinline] def fromPrepared (data : PreparedCompact) (objects : Thunk ByteArray)
    (lb : ByteArray) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) : Plan :=
  LocalLand.plan none data.keys prov rows now req
    ⟨objects, .empty, lb, .ok data.store⟩

theorem fromPrepared_eq (data : PreparedCompact) (objects : Thunk ByteArray)
    (lb : ByteArray) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) :
    fromPrepared data objects lb prov rows now req =
      LocalLand.plan none data.keys prov rows now req ⟨objects, .empty, lb, .ok data.store⟩ := rfl

/-- Complete local plan; no table or reader producer is changed here. -/
@[noinline] def preparedPlan (D : RdTables) (tm : Option Mmap)
    (objects : Thunk ByteArray) (lb : ByteArray) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) : Plan :=
  fromPrepared (prepare D tm) objects lb prov rows now req

theorem preparedPlan_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    preparedPlan D tm objects lb prov rows now req =
      clientPlanTab none prov rows now req (clientSnap D objects lb) := by
  unfold preparedPlan fromPrepared
  rw [prepare_eq hl I hD hT]
  exact LocalLand.prepared_plan_eq hl I hD hT none (tabIFor_none st) prov rows now req

/-- A cold local flags table is the existing exact checker, not an empty table
or a stamp asserting that a previously served copy was healthy. -/
def coldRows (cache : KeyCache) (R : Rd) : Option (List (ChangeId × List Flag)) :=
  ConflictsCold.cold cache R

theorem coldRows_eq (cache : KeyCache) (R : Rd) : coldRows cache R = ColdRows.cold cache R :=
  ConflictsCold.cold_eq cache R

theorem coldRows_sound {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (rs : List (ChangeId × List Flag))
    (hr : coldRows cache R = some rs) : TabOK st rs := by
  rw [coldRows_eq] at hr
  exact ColdRows.cold_sound hl I hR cache hc rs hr

/-- The existing C27-G provenance and exact flags contracts preserve the entire
plan, including retries and replies, when the local client selects hot tables.
The saved origin does not prove these contracts; it is the existing local-land
operational assertion, whose scope is recorded separately on the board. -/
theorem bytePlan_policy_eq (hF : NoCollisionF) (hR : NoCollisionR)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) {S : SnapB}
    (h : SnapOK S.toSnap)
    (hp : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (ht : ∀ st, S.st = .ok st → (prov && hotGate st) = true →
      ∀ rs, rows = some rs → TabOK st rs) (now : Nat) (req : ReqB) :
    mkOfB prov rows none now req S = mkOfB false none none now req S := by
  have hk : PreOK none S.o.toList S.l.toList := by
    intro k hk
    cases hk
  have hp0 : false = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd := by
    intro h0
    cases h0
  have ht0 : ∀ st, S.st = .ok st → (false && hotGate st) = true →
      ∀ rs, (none : Option (List (ChangeId × List Flag))) = some rs → TabOK st rs := by
    intro st hs hg
    cases hg
  have hb : ∀ n r, planOnBH prov n r S = planOnBH false n r S := by
    intro n r
    rw [planOnBH_eq, planOnGH_eq, planOnG_eq hF hR prov h hp,
      planOnBH_eq, planOnGH_eq, planOnG_eq hF hR false h hp0]
  have normalize (rs : Option (List (ChangeId × List Flag)))
      (base : Nat → Req → SnapB → Plan)
      (hbase : ∀ n r, base n r S = planOnBH prov n r S)
      (hrows : ∀ st, S.st = .ok st → (prov && hotGate st) = true →
        ∀ rr, rs = some rr → TabOK st rr) :
      planOnXKP prov rs none base now req.toReq S =
        planOnX (planOnBH false) now req.toReq S := by
    rw [planOnXKP_eq prov rs base h hk, planOnXK_eq prov rs base hk,
      planOnXH_eq hF hR prov rs base h hp hrows]
    cases req.toReq with
    | agent cmd inp => simp only [planOnX, hbase, hb]
    | pull n hash log => exact (hbase now _).trans (hb now _)
    | forge q => exact (hbase now _).trans (hb now _)
    | search a => exact (hbase now _).trans (hb now _)
  have right : mkOfB false none none now req S =
      planOnX (planOnBH false) now req.toReq S := by
    rw [mkOfB_none, planOnXKP_eq false none (planOnBH false) h hk,
      planOnXK_eq false none (planOnBH false) hk,
      planOnXH_eq hF hR false none (planOnBH false) h hp0 ht0]
  apply Eq.trans _ right.symm
  cases rows with
  | none =>
    rw [mkOfB_none]
    exact normalize none (planOnBH prov) (fun _ _ => rfl) ht
  | some rs =>
    rw [mkOfB_some]
    exact normalize (some rs) (planOnBRR prov rs)
      (fun n r => planOnBRR_H hF hR prov rs h hp (fun st hs hg => ht st hs hg rs rfl) n r) ht

theorem thunkPlan_policy_eq (hF : NoCollisionF) (hR : NoCollisionR)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (T : SnapT)
    (h : SnapOK T.ofT.toSnap)
    (hp : prov = true → ∃ rd, Twin ⟨T.ofT.toSnap.o, T.ofT.toSnap.l⟩ rd)
    (ht : ∀ st, T.st = .ok st → (prov && hotGate st) = true →
      ∀ rs, rows = some rs → TabOK st rs) (now : Nat) (req : ReqB)
    (hn : isLand req = false) :
    mkOfGTU prov rows none none now req T = mkOfGTU false none none none now req T := by
  rw [RdMachine.mkOfGTU_nonland prov rows now req T hn,
    RdMachine.mkOfGTU_nonland false none now req T hn,
    mkOfGT_eq, mkOfGT_eq,
    mkOfG_eq (fun st _ => tabIFor_none st), mkOfG_eq (fun st _ => tabIFor_none st)]
  exact bytePlan_policy_eq hF hR prov rows h hp ht now req

theorem loadedPlan_policy_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList, lb.toList⟩ rd)
    (ht : ∀ rs, rows = some rs → TabOK st rs) (now : Nat) (req : ReqB)
    (hn : isLand req = false) :
    loadedPlan prov rows now req (loadedSnap objects lb) st =
      loadedPlan false none now req (loadedSnap objects lb) st := by
  have hs : SnapOK (loadedSnap objects lb).ofT.toSnap := by
    change FState.loadB objects.get lb =
      FState.load (loadedSnap objects lb).bytes.toList lb.toList
    rw [loadedSnap_bytes, loadB_eq]
  have hp' : prov = true → ∃ rd,
      Twin ⟨(loadedSnap objects lb).ofT.toSnap.o, (loadedSnap objects lb).ofT.toSnap.l⟩ rd := by
    have hb : (loadedSnap objects lb).l = lb := rfl
    simpa only [SnapT.ofT, SnapB.toSnap, loadedSnap_bytes, hb] using hp
  have ht' : ∀ s, (loadedSnap objects lb).st = .ok s →
      (prov && hotGate s) = true → ∀ rs, rows = some rs → TabOK s rs := by
    intro s he hg rs hr
    change FState.loadB objects.get lb = .ok s at he
    rw [hl] at he
    cases he
    exact ht rs hr
  unfold loadedPlan
  rw [thunkPlan_policy_eq hF hR prov rows (loadedSnap objects lb) hs hp' ht' now req hn]

/-- The actual prepared local entry equals the previous cold client entry.
All existing provenance/collision and canonical-table premises stay explicit. -/
theorem preparedPlan_reference_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList, lb.toList⟩ rd)
    (ht : ∀ rs, rows = some rs → TabOK st rs) (now : Nat) (req : ReqB)
    (hn : isLand req = false) :
    preparedPlan D tm objects lb prov rows now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  rw [preparedPlan_eq hl I hD hT,
    clientPlanTab_eq hl I hD none (tabIFor_none st),
    clientPlanTab_eq hl I hD none (tabIFor_none st)]
  exact loadedPlan_policy_eq hF hR hl prov rows hp ht now req hn

/-- The actual cold-row producer discharges the flags contract of the
complete local entry. Only the pre-existing store/provenance premises remain. -/
theorem coldPreparedPlan_reference_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList, lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    fromPrepared (prepare D tm) objects lb prov
      (coldRows (prepare D tm).keys (prepare D tm).store.reads) now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  have hd : (prepare D tm).store = clientStoreTexts D tm := by
    rw [prepare_eq hl I hD hT, LocalLand.fusedData_eq]
    exact LocalLand.compactStore_eq hl I hD hT
  have ha : (prepare D tm).store.Agrees st := by
    rw [hd]
    exact clientStoreTexts_agrees hl I hD hT
  have hk : (prepare D tm).keys.Valid (prepare D tm).store.reads := by
    rw [prepare_eq hl I hD hT]
    exact LocalLand.fused_keys_valid D tm
  apply preparedPlan_reference_eq hF hR hl I hD hT prov _ hp _ now req hn
  intro rs hrs
  exact coldRows_sound hl I ha.reads _ hk rs hrs

#print axioms coldPreparedPlan_reference_eq
#print axioms refresh_table_irrelevant
#print axioms resolve_table_irrelevant
#print axioms preparedPlan_eq
#print axioms rootReader_eq
#print axioms prepare_eq
#print axioms fromPrepared_eq
#print axioms coldRows_eq
#print axioms coldRows_sound
#print axioms bytePlan_policy_eq
#print axioms thunkPlan_policy_eq
#print axioms loadedPlan_policy_eq
#print axioms preparedPlan_reference_eq
end Mochi.Foot.LocalRefreshResolve
