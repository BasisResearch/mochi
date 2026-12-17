import Mochi.Foot.TreeQueryResolve
import Mochi.Foot.LocalResolveFlat
import Mochi.Foot.TreeQueryCold
import Mochi.Foot.LocalRefreshResolveStream
import Mochi.Foot.LocalLandQueries

namespace Mochi.Foot.LocalQueryResolve
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

@[noinline] def resolve (cache : KeyCache) (N : Rd) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB)
    (S : RdMachine.SnapF) (D : StoreRd) : Plan :=
  let req := ReqB.agent (.resolve ids ws it rd json) inp
  let fallback := Thunk.mk fun _ => LocalRefreshResolveStream.inner cache prov rows now req S
  match rows with
  | none => fallback.get
  | some rs =>
    if prov && cachedGate cache N then
      match RefreshRd.early N (.resolve ids ws it rd json) inp.base.toList with
      | some _ => fallback.get
      | none =>
        match LocalResolveFlat.acts cache N rs {PreviewRd.replyInput inp with now} inp.files ids ws it rd json with
        | none => fallback.get
        | some (a,co) =>
          let p := actionsPlan a
          let admitted := match co with
            | none => admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
            | some o => TreeQueryAdmission.prepared D N
                (WriteTreeMemo.reader (PreviewRd.result N o) o.id) o
                (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
          if admitted then p else LocalLand.inner none cache prov rows now req S
    else fallback.get

theorem resolve_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId D.reads)
    (B : TreePastSafe.KeyBound index st.nextId) (cache : KeyCache)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB)
    (S : RdMachine.SnapF) (hS : S.rd = .ok D) :
    resolve cache (reader (TreePastSafe.retain index) D.reads) prov rows now ids ws it rd json inp S D =
      LocalRefreshResolveStream.inner cache prov rows now (.agent (.resolve ids ws it rd json) inp) S := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  have hearly : RefreshRd.early (reader g D.reads) (.resolve ids ws it rd json) inp.base.toList =
      RefreshRd.early D.reads (.resolve ids ws it rd json) inp.base.toList := rfl
  have hg : cachedGate cache (reader g D.reads) = cachedGate cache D.reads := rfl
  dsimp only [g] at hearly hg
  unfold resolve
  cases rows with
  | none => rfl
  | some rs =>
    dsimp only
    simp only [LocalResolveFlat.acts_eq I hD.reads (TreePastSafe.retain index) V]
    simp only [hg,hearly]
    split
    · cases he : RefreshRd.early D.reads (.resolve ids ws it rd json) inp.base.toList with
      | some a => simp only [he,Thunk.get]
      | none =>
        try simp only [he]
        have hm := TreeQueryResolve.acts_map hl I hD.reads index H B cache rs
          {PreviewRd.replyInput inp with now} inp.files ids ws it rd json
        cases ha : TreeQueryResolve.acts cache (reader (TreePastSafe.retain index) D.reads) rs
            {PreviewRd.replyInput inp with now} inp.files ids ws it rd json with
        | none => rfl
        | some x =>
          rcases x with ⟨a,co⟩
          rw [ha] at hm
          simp only [Option.map_some] at hm
          have hp : LocalResolveKeys.plan cache prov (some rs) now D.reads
              (.agent (.resolve ids ws it rd json) inp) ⟨S.bytes,S.l,.ok default⟩ = actionsPlan a := by
            simp only [LocalResolveKeys.plan,he,RefreshByteViews.rrPlan,
              LocalResolveKeys.rrActions,LocalResolveKeys.tryResolve,← hm]
            simp_all only [ite_true]
            rw [← hm]
          have hold : LocalRefreshResolveStream.inner cache prov (some rs) now
              (.agent (.resolve ids ws it rd json) inp) S =
              (if admitRd D (TreeGate.checkedReqB (.agent (.resolve ids ws it rd json) inp))
                (RepairGate.baseReqB (.agent (.resolve ids ws it rd json) inp)) (actionsPlan a) then actionsPlan a
                else LocalLand.inner none cache prov (some rs) now (.agent (.resolve ids ws it rd json) inp) S) := by
            simp only [LocalRefreshResolveStream.inner,hS,LocalRefreshResolveStream.attempt,
              refreshReadStore_eq I hD inp,hp]
          rw [hold]
          cases co with
          | none => rfl
          | some o =>
            dsimp only
            obtain ⟨hf,u,hu,hA⟩ := TreeQueryResolve.acts_candidate hl I hD.reads g V cache rs
              {PreviewRd.replyInput inp with now} inp.files ids ws it rd json ha
            have fixed := TreePastSafe.fresh_fixed (R := D.reads) B hf
            have Vp : Valid g (PreviewRd.result D.reads o) := TreePastSafe.valid (TreePastSafe.after_safe H o
              (TreePastSafe.fresh_safe (R := D.reads) B hf) _ _)
            dsimp only [g] at V Vp fixed
            simp only [WriteTreeMemo.reader_eq,
              TreeReadMap.result (TreePastSafe.retain index) (TreePastSafe.retain_id index) D.reads o fixed,
              TreeQueryAdmission.prepared_eq hl I hD (TreePastSafe.retain index) V o hu hA Vp]
    · rfl

def inner (P : LocalLandQueries.Prepared) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.resolve ids ws it rd j) inp => resolve P.keys P.queries prov rows now ids ws it rd j inp S P.source
  | _ => LocalRefreshResolveStream.inner P.keys prov rows now req S

@[noinline] def plan (P : LocalLandQueries.Prepared) (objects : Thunk ByteArray)
    (lb : ByteArray) (prov : Bool) (now : Nat) (req : ReqB) : Plan :=
  let S := LocalLandQueries.snapshot P objects lb
  let rows := TreeQueryCold.cold P.keys P.source.reads
  ResolveSidesRd.addB req S.rd
    (ResolveSeen.reads req S.rd (ResolveAtomic.guardB req (inner P prov rows now req S)))

theorem plan_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) (prov : Bool)
    (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList,lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    plan (LocalLandQueries.prepare D tm) objects lb prov now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  let P := LocalLandQueries.prepare D tm
  let S := LocalLandQueries.snapshot P objects lb
  let T := loadedSnap objects lb
  let rows := TreeQueryCold.cold P.keys P.source.reads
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
  have hrel : RdMachine.RelF2 S T := by
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · change StoreReadsFor (.ok P.source) (FState.loadB objects.get lb)
      rw [hl]
      exact hs
    · intro s he
      rw [loadedSnap_bytes]
      change (loadedSnap objects lb).st = .ok s at he
      rw [loadedSnap,hl] at he
      cases he
      exact hl
  have hcache : ∀ E, S.rd = .ok E → P.keys.Valid E.reads := by
    intro E he
    cases he
    exact hc
  have ht : ∀ s, T.st = .ok s → TabIFor s none := fun s _ => tabIFor_none s
  have hi : inner P prov rows now req S =
      LocalRefreshResolveStream.inner P.keys prov rows now req S := by
    unfold inner
    dsimp only [P]
    rw [LocalLandQueries.queries_eq hl I hD hT]
    cases req with
    | other r => rfl
    | agent cmd inp =>
      cases cmd <;> try rfl
      case resolve ids ws it rd j => exact resolve_eq hl I hs _ H B P.keys prov rows now ids ws it rd j inp S rfl
  change ResolveSidesRd.addB req S.rd (ResolveSeen.reads req S.rd (ResolveAtomic.guardB req _)) = _
  rw [hi,LocalRefreshResolveStream.inner_eq P.keys prov rows now req S T hrel (invSnap_loadedSnap hl I) hcache]
  change LocalLand.plan none P.keys prov rows now req S = _
  rw [LocalLand.plan_eq none P.keys prov rows now req S T hrel (invSnap_loadedSnap hl I) hcache ht]
  have loaded : clientPlanTab none prov rows now req S = loadedPlan prov rows now req T st := by
    have hrd : S.rd = .ok P.source := rfl
    unfold clientPlanTab loadedPlan
    rw [hrd,addB_reads_eq hs I,ResolveSeen.reads_eq_loaded hs,
      RdMachine.planTableLandKeysU_sound none ⟨{}⟩ prov rows now req S T hrel (invSnap_loadedSnap hl I)
        (fun E _ => emptyKeyCache_valid E.reads) ht]
  have hrows : ∀ rs, rows = some rs → TabOK st rs := by
    intro rs he
    exact LocalRefreshResolve.coldRows_sound hl I hs.reads P.keys hc rs
      ((TreeQueryCold.cold_eq I hs.reads P.keys hc).symm.trans he)
  rw [loaded,clientPlanTab_eq hl I hD none (tabIFor_none st)]
  exact LocalRefreshResolve.loadedPlan_policy_eq hF hR hl prov rows hp hrows now req hn

theorem withFlagReads_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) (inp : Input) :
    withFlagReadsRd (LocalLandQueries.prepare D tm).queries inp = ACmd.withFlagReads st inp := by
  have hd : (LocalLand.fusedData D tm).store = clientStoreTexts D tm := by
    rw [LocalLand.fusedData_eq]
    exact LocalLand.compactStore_eq hl I hD hT
  have hr : (LocalLand.fusedData D tm).store.reads.Agrees st := by
    rw [hd]
    exact (clientStoreTexts_agrees hl I hD hT).reads
  let g := TreePastSafe.retain (TreePastIndex.index (LocalLand.fusedData D tm).store.reads)
  have V : Valid g (LocalLandQueries.prepare D tm).source.reads :=
    TreePastSafe.valid (TreeQueryReader.known_safe I hr)
  rw [LocalLandQueries.queries_eq hl I hD hT,
    TreeQueryResolve.withFlagReads g (LocalLandQueries.prepare D tm).source.reads V inp]
  exact withFlagReadsRd_eq (LocalLandQueries.source_agrees hl I hD hT).reads inp

#print axioms resolve_eq
#print axioms plan_eq
end Mochi.Foot.LocalQueryResolve
