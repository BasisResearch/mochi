import Mochi.Foot.LocalResolveProjection
namespace Mochi.Foot.LocalRRSelected
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

def tryResolve (cache : KeyCache) (N : Rd) (D : StoreRd) (prov : Bool) (now : Nat)
    (rows : List (ChangeId × List Flag)) (ids : List String) (ws it : String)
    (rd : List (List String)) (json : Bool) (inp : InputB) : Option Plan :=
  let req := ReqB.agent (.resolve ids ws it rd json) inp
  if prov && cachedGate cache N then
    match RefreshRd.early N (.resolve ids ws it rd json) inp.base.toList with
    | some _ => none
    | none =>
      match LocalResolveFlat.acts cache N rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json with
      | none => none
      | some (a,co) =>
        let p := actionsPlan a
        let admitted := match co with
          | none => admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
          | some o => TreeQueryAdmission.prepared D N
              (WriteTreeMemo.reader (PreviewRd.result N o) o.id) o
              (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
        if admitted then some p else none
  else none

theorem tryResolve_project (cache N D prov now rows ids ws it rd json inp) :
    tryResolve cache N D prov now (LocalResolveProjection.project ids rows) ids ws it rd json inp =
      tryResolve cache N D prov now rows ids ws it rd json inp := by
  unfold tryResolve
  simp only [LocalResolveProjection.acts_eq]

theorem tryResolve_sound (cache N D prov now rows ids ws it rd json inp)
    (S : RdMachine.SnapF) (p : Plan)
    (h : tryResolve cache N D prov now rows ids ws it rd json inp = some p) :
    LocalQueryResolve.resolve cache N prov (some rows) now ids ws it rd json inp S D = p := by
  unfold tryResolve at h
  unfold LocalQueryResolve.resolve
  dsimp only
  cases hg : (prov && cachedGate cache N) with
  | false => simp only [hg,Bool.false_eq_true,ite_false] at h; contradiction
  | true =>
    simp only [hg,ite_true] at h ⊢
    cases he : RefreshRd.early N (.resolve ids ws it rd json) inp.base.toList with
    | some a => simp only [he] at h; contradiction
    | none =>
      simp only [he] at h ⊢
      cases ha : LocalResolveFlat.acts cache N rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json with
      | none => simp only [ha] at h; contradiction
      | some pair =>
        obtain ⟨a,co⟩ := pair
        simp only [ha] at h ⊢
        cases co <;> try dsimp only at h ⊢
        all_goals
          split at h
          · next had =>
            simp only [had,ite_true]
            exact Option.some.inj h
          · contradiction

def finish (P : LocalLandQueries.Prepared) (req : ReqB) (p : Plan) : Plan :=
  let Q : StoreRd := {P.source with reads := P.queries}
  ResolveSidesRd.addB req (.ok Q) (ResolveSeen.reads req (.ok Q) (ResolveAtomic.guardB req p))

theorem finish_resolve (P : LocalLandQueries.Prepared) (objects : Thunk ByteArray) (lb : ByteArray)
    (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB)
    (p : Plan) (h : tryResolve P.keys P.queries P.source prov now rows ids ws it rd json inp = some p) :
    finish P (.agent (.resolve ids ws it rd json) inp) p =
      LocalRRPair.entry P objects lb prov (some rows) now (.agent (.resolve ids ws it rd json) inp) := by
  unfold finish LocalRRPair.entry LocalRRPair.inner LocalQueryRR.inner
  dsimp only
  rw [tryResolve_sound _ _ _ _ _ _ _ _ _ _ _ _ (LocalLandQueries.snapshot P objects lb) p h]

def cached (P : LocalLandQueries.Prepared) (req : ReqB) : LocalLandQueries.Prepared :=
  let Q := LocalQueryRR.reuse (LocalRRPair.files P)
  {Q with queries := LocalQueryCache.reader Q.queries req}

theorem cached_eq {P : LocalLandQueries.Prepared} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hs : P.source.Agrees st)
    (hc : P.keys.Valid P.source.reads) (g : Tree.Op → Tree.Op)
    (hq : P.queries = reader g P.source.reads) (req : ReqB) : cached P req = P := by
  unfold cached
  simp only [LocalQueryCache.reader_eq,LocalQueryRR.reuse_eq,LocalRRPair.files_eq hl I hs hc g hq]

@[noinline] def plan (P : LocalLandQueries.Prepared) (objects : Thunk ByteArray) (lb : ByteArray)
    (prov : Bool) (now : Nat) (req : ReqB) : Plan :=
  let fallback := Thunk.mk fun _ => LocalRRPair.plan P objects lb prov now req
  match req with
  | .agent (.resolve ids ws it rd json) inp =>
    if prov then
      let Q := cached P req
      match SelectedColdRows.cold Q.keys Q.source.reads ids with
      | none => fallback.get
      | some rows =>
        match tryResolve Q.keys Q.queries Q.source prov now rows ids ws it rd json inp with
        | none => fallback.get
        | some p => finish Q req p
    else fallback.get
  | _ => fallback.get

theorem canonical_entry_ref (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) (hD : D.Written objects.get lb)
    {P : LocalLandQueries.Prepared} (hs : P.source.Agrees st) (hc : P.keys.Valid P.source.reads)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId P.source.reads)
    (B : TreePastSafe.KeyBound index st.nextId)
    (hq : P.queries = reader (TreePastSafe.retain index) P.source.reads)
    (prov : Bool) (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList,lb.toList⟩ rd)
    (hcold : Agent.TabOK st (flagTab (storeOf st) (mainOf st)))
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    LocalRRPair.entry P objects lb prov (some (flagTab (storeOf st) (mainOf st))) now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  rw [LocalRRPair.entry_eq hl I hs hc _ hq,LocalQueryRR.entry_eq hl I hs index H B hq,
    LocalQueryRR.stream_loaded hl I hs P.keys hc,
    clientPlanTab_eq hl I hD none (tabIFor_none st)]
  apply LocalRefreshResolve.loadedPlan_policy_eq hF hR hl prov _ hp _ now req hn
  intro rs he
  cases he
  exact hcold

theorem prepared_cold_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) (prov : Bool)
    (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList,lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    plan (LocalRRPair.prepare D tm) objects lb prov now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  rw [LocalRRPair.prepare_eq]
  let P := LocalRRQueries.prepare D tm
  change plan P objects lb prov now req = _
  have hold : LocalRRPair.plan P objects lb prov now req =
      clientPlanTab none false none now req (clientSnap D objects lb) :=
    LocalRRPair.plan_cold_eq hF hR hl I hD hT prov hp now req hn
  have hs : P.source.Agrees st := LocalRRQueries.source_agrees hl I hD hT
  have hc : P.keys.Valid P.source.reads := LocalRRQueries.keys_valid D tm
  have hq := LocalRRQueries.queries_eq hl I hD hT
  change P.queries = reader (TreePastSafe.retain (TreePastIndex.index (LocalLand.fusedData D tm).store.reads))
      P.source.reads at hq
  have hd : (LocalLand.fusedData D tm).store = clientStoreTexts D tm := by
    rw [LocalLand.fusedData_eq]
    exact LocalLand.compactStore_eq hl I hD hT
  have hr : (LocalLand.fusedData D tm).store.reads.Agrees st := by
    rw [hd]
    exact (clientStoreTexts_agrees hl I hD hT).reads
  let index := TreePastIndex.index (LocalLand.fusedData D tm).store.reads
  have H : TreePastSafe.ReadsSafe index st.nextId P.source.reads := TreeQueryReader.known_safe I hr
  have B : TreePastSafe.KeyBound index st.nextId := TreePastIndex.bound I hr
  cases req with
  | other r => simpa only [plan,Thunk.get] using hold
  | agent cmd inp =>
    cases cmd <;> try (simpa only [plan,Thunk.get] using hold)
    case resolve ids ws it rd json =>
      cases prov with
      | false => simpa only [plan,Bool.false_eq_true,ite_false,Thunk.get] using hold
      | true =>
        simp only [plan,ite_true,cached_eq hl I hs hc _ hq]
        cases hsel : SelectedColdRows.cold P.keys P.source.reads ids with
        | none => simp only [hsel,Thunk.get]; exact hold
        | some rs =>
          simp only [hsel]
          cases htry : tryResolve P.keys P.queries P.source true now rs ids ws it rd json inp with
          | none => simp only [htry,Thunk.get]; exact hold
          | some p =>
            simp only [htry]
            obtain ⟨hcanon,hproj⟩ := SelectedColdRows.cold_sound hl I hs.reads P.keys hc ids rs hsel
            have hproj' : rs = LocalResolveProjection.project ids (flagTab (storeOf st) (mainOf st)) := by
              simpa only [LocalResolveProjection.project,SelectedColdRows.named] using hproj
            have htry' : tryResolve P.keys P.queries P.source true now
                (flagTab (storeOf st) (mainOf st)) ids ws it rd json inp = some p := by
              simpa only [hproj',tryResolve_project] using htry
            rw [finish_resolve P objects lb true (flagTab (storeOf st) (mainOf st)) now ids ws it rd json inp p htry']
            exact canonical_entry_ref hF hR hl I hD hs hc index H B hq true hp hcanon now _ rfl

#print axioms tryResolve_sound
#print axioms finish_resolve
#print axioms cached_eq
#print axioms canonical_entry_ref
#print axioms prepared_cold_eq
end Mochi.Foot.LocalRRSelected
