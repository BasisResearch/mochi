import Mochi.Foot.LocalRRQueries
import Mochi.Foot.LocalQueryCache
import Mochi.Foot.LocalQueryRefresh
import Mochi.Foot.LocalRefreshResolveRows

namespace Mochi.Foot.LocalQueryRR
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

def fresh (P : LocalLandQueries.Prepared) (req : ReqB) : Bool :=
  match req with
  | .agent (.refresh ws _) _ =>
    !hasWorkspaceCached P.keys P.source.reads (wsId ws) &&
      (cachedFrontier P.keys P.source.reads).length == 1
  | _ => false

def rows (P : LocalLandQueries.Prepared) (req : ReqB) : Option (List (ChangeId × List Flag)) :=
  if fresh P req then some [] else TreeQueryCold.cold P.keys P.source.reads

def inner (P : LocalLandQueries.Prepared) (prov : Bool)
    (rs : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.refresh ws j) inp => LocalQueryRefresh.refresh P.keys P.queries prov rs now ws j inp S P.source
  | .agent (.resolve ids ws it rd j) inp => LocalQueryResolve.resolve P.keys P.queries prov rs now ids ws it rd j inp S P.source
  | _ => LocalRefreshResolveStream.inner P.keys prov rs now req S

@[noinline] def entry (P : LocalLandQueries.Prepared) (objects : Thunk ByteArray) (lb : ByteArray)
    (prov : Bool) (rs : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) : Plan :=
  let S := LocalLandQueries.snapshot P objects lb
  let Q : StoreRd := {P.source with reads := P.queries}
  ResolveSidesRd.addB req (.ok Q)
    (ResolveSeen.reads req (.ok Q) (ResolveAtomic.guardB req (inner P prov rs now req S)))

/-- Keep each requested compact tree snapshot once; text snapshots retain the
shared producer's bounded per-file implementation. -/
def roots (N : Rd) : Thunk (Std.HashMap Nat (Thunk FRC)) := Thunk.mk fun _ =>
  KeyEnv.buildMap (fun i => some (Thunk.mk fun _ => N.snap i [])) N.main.toList

def root (N : Rd) (memo : Thunk (Std.HashMap Nat (Thunk FRC))) (i : Nat) : FRC :=
  match memo.get[i]? with
  | some t => t.get
  | none => N.snap i []

theorem root_eq (N : Rd) : root N (roots N) = fun i => N.snap i [] := by
  funext i
  let get := fun i => some (Thunk.mk fun _ => N.snap i [])
  let memo := KeyEnv.buildMap get N.main.toList
  have h := KeyEnv.buildMap_inv get N.main.toList {} (fun _ => .inl (by simp)) i
  change memo[i]? = none ∨ memo[i]? = get i at h
  change (match memo[i]? with | some t => t.get | none => N.snap i []) = _
  rcases h with h | h
  · rw [h]
  · rw [h]; rfl

@[noinline] def reuse (P : LocalLandQueries.Prepared) : LocalLandQueries.Prepared :=
  let memo := roots P.queries
  {P with queries := {P.queries with snap := fun i p => match p with
    | [] => root P.queries memo i
    | _::_ => P.queries.snap i p}}

theorem reuse_eq (P : LocalLandQueries.Prepared) : reuse P = P := by
  have hs : (fun i p => match p with
      | [] => root P.queries (roots P.queries) i
      | _::_ => P.queries.snap i p) = P.queries.snap := by
    funext i p
    cases p with
    | nil => exact congrFun (root_eq P.queries) i
    | cons k ks => rfl
  unfold reuse
  dsimp only
  rw [hs]

@[noinline] def plan (P : LocalLandQueries.Prepared) (objects : Thunk ByteArray) (lb : ByteArray)
    (prov : Bool) (now : Nat) (req : ReqB) : Plan :=
  let Q := reuse P
  let Q := {Q with queries := LocalQueryCache.reader Q.queries req}
  entry Q objects lb prov (rows Q req) now req

theorem entry_eq {P : LocalLandQueries.Prepared} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) (hs : P.source.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId P.source.reads)
    (B : TreePastSafe.KeyBound index st.nextId)
    (hq : P.queries = reader (TreePastSafe.retain index) P.source.reads)
    (prov : Bool) (rs : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    entry P objects lb prov rs now req =
      LocalRefreshResolveStream.fromPrepared ⟨P.source,P.keys,0⟩ objects lb prov rs now req := by
  let S := LocalLandQueries.snapshot P objects lb
  have hi : inner P prov rs now req S = LocalRefreshResolveStream.inner P.keys prov rs now req S := by
    unfold inner
    rw [hq]
    cases req with
    | other r => rfl
    | agent cmd inp =>
      cases cmd <;> try rfl
      case refresh ws j => exact LocalQueryRefresh.refresh_eq hl I hs index H B P.keys prov rs now ws j inp S rfl
      case resolve ids ws it rd j => exact LocalQueryResolve.resolve_eq hl I hs index H B P.keys prov rs now ids ws it rd j inp S rfl
  unfold entry
  change ResolveSidesRd.addB req (.ok {P.source with reads := P.queries})
    (ResolveSeen.reads req (.ok {P.source with reads := P.queries}) (ResolveAtomic.guardB req (inner P prov rs now req S))) = _
  rw [hi,hq,TreeQueryRefresh.addSides _ P.source (TreePastSafe.valid H),TreeQueryRefresh.seen]
  rfl

theorem stream_loaded {D : StoreRd} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) (hs : D.Agrees st)
    (cache : KeyCache) (hc : cache.Valid D.reads)
    (prov : Bool) (rs : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    LocalRefreshResolveStream.fromPrepared ⟨D,cache,0⟩ objects lb prov rs now req =
      loadedPlan prov rs now req (loadedSnap objects lb) st := by
  let S : RdMachine.SnapF := ⟨objects,.empty,lb,.ok D⟩
  let T := loadedSnap objects lb
  have hrel : RdMachine.RelF2 S T := by
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · change StoreReadsFor (.ok D) (FState.loadB objects.get lb)
      rw [hl]
      exact hs
    · intro s he
      rw [loadedSnap_bytes]
      change (loadedSnap objects lb).st = .ok s at he
      rw [loadedSnap,hl] at he
      cases he
      exact hl
  have hcache : ∀ E, S.rd = .ok E → cache.Valid E.reads := by intro E he; cases he; exact hc
  have ht : ∀ s, T.st = .ok s → TabIFor s none := fun s _ => tabIFor_none s
  rw [LocalRefreshResolveStream.fromPrepared_eq _ _ _ _ _ _ _ T hrel (invSnap_loadedSnap hl I) hc]
  change LocalLand.plan none cache prov rs now req S = _
  rw [LocalLand.plan_eq none cache prov rs now req S T hrel (invSnap_loadedSnap hl I) hcache ht]
  unfold clientPlanTab loadedPlan
  have hrd : S.rd = .ok D := rfl
  rw [hrd,addB_reads_eq hs I,ResolveSeen.reads_eq_loaded hs,
    RdMachine.planTableLandKeysU_sound none ⟨{}⟩ prov rs now req S T hrel (invSnap_loadedSnap hl I)
      (fun E _ => emptyKeyCache_valid E.reads) ht]

theorem plan_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) (prov : Bool)
    (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList,lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    plan (LocalLandQueries.prepare D tm) objects lb prov now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  let P := LocalLandQueries.prepare D tm
  have hs : P.source.Agrees st := LocalLandQueries.source_agrees hl I hD hT
  have hd : (LocalLand.fusedData D tm).store = clientStoreTexts D tm := by
    rw [LocalLand.fusedData_eq]
    exact LocalLand.compactStore_eq hl I hD hT
  have hr : (LocalLand.fusedData D tm).store.reads.Agrees st := by
    rw [hd]
    exact (clientStoreTexts_agrees hl I hD hT).reads
  have H := TreeQueryReader.known_safe I hr
  have B := TreePastIndex.bound I hr
  have hc : P.keys.Valid P.source.reads := LocalLand.fused_keys_valid D tm
  have hq : P.queries = reader (TreePastSafe.retain (TreePastIndex.index (LocalLand.fusedData D tm).store.reads)) P.source.reads :=
    LocalLandQueries.queries_eq hl I hD hT
  unfold plan
  dsimp only
  rw [LocalQueryCache.reader_eq,reuse_eq P]
  change entry P objects lb prov (rows P req) now req = _
  rw [entry_eq hl I hs _ H B hq,stream_loaded hl I hs P.keys hc,
    clientPlanTab_eq hl I hD none (tabIFor_none st)]
  by_cases hfresh : fresh P req = true
  · have hrows : rows P req = some [] := by simp only [rows,hfresh,ite_true]
    rw [hrows]
    cases req with
    | other r => cases hfresh
    | agent cmd inp =>
      cases cmd <;> try cases hfresh
      case refresh ws j =>
        have hh : (!hasWorkspaceCached P.keys P.source.reads (wsId ws)) = true ∧
            ((cachedFrontier P.keys P.source.reads).length == 1) = true := by
          simpa only [fresh,Bool.and_eq_true] using hfresh
        have hw : hasWorkspace st (wsId ws) = false := by
          simpa only [hasWorkspaceCached_eq P.keys hc hs.reads,Bool.not_eq_true'] using hh.1
        have hf : (cachedFrontier P.keys P.source.reads).length = 1 := beq_iff_eq.mp hh.2
        obtain ⟨h,he⟩ := List.length_eq_one_iff.mp hf
        have hfront : st.frontier = [h] := by
          simpa only [cachedFrontier_eq P.keys P.source.reads hc,readFrontier_eq hs.reads] using he
        have he := LocalRefreshResolveRows.fresh_entry_eq hl I hD hT prov now ws j inp h hfront hw
        rw [LocalRefreshResolveRows.entry_eq hl I hD hT,
          LocalRefreshResolveRows.entry_eq hl I hD hT,
          clientPlanTab_eq hl I hD none (tabIFor_none st),
          clientPlanTab_eq hl I hD none (tabIFor_none st)] at he
        rw [he]
        exact LocalRefreshResolve.loadedPlan_policy_eq hF hR hl prov none hp
          (fun _ he => by cases he) now _ rfl
  · have he : rows P req = TreeQueryCold.cold P.keys P.source.reads := by simp only [rows,hfresh,Bool.false_eq_true,ite_false]
    rw [he]
    apply LocalRefreshResolve.loadedPlan_policy_eq hF hR hl prov _ hp _ now req hn
    intro rs he
    exact LocalRefreshResolve.coldRows_sound hl I hs.reads P.keys hc rs
      ((TreeQueryCold.cold_eq I hs.reads P.keys hc).symm.trans he)

/-- P2's shared historical roots are a representation-only preparation change. -/
theorem plan_prepare_eq (D tm objects lb prov now req) :
    plan (LocalRRQueries.prepare D tm) objects lb prov now req =
      plan (LocalLandQueries.prepare D tm) objects lb prov now req := by
  rw [LocalRRQueries.prepare_eq]

#print axioms plan_prepare_eq
#print axioms entry_eq
#print axioms plan_eq
end Mochi.Foot.LocalQueryRR
