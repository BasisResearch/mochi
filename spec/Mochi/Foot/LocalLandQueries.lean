import Mochi.Foot.TreeQueryLand
import Mochi.Shell.TreeQueryFlat

/-! The cold local client's directory-query reader. The exact source and the
compact observations are separate fields; no shortened tree is passed off as
an Rd.Agrees source. P7 can share this preparation for refresh and resolve. -/
namespace Mochi.Foot.LocalLandQueries
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

structure Prepared where
  source : StoreRd
  keys : KeyCache
  queries : Rd

@[noinline] def prepare (D : RdTables) (tm : Option Mmap) : Prepared :=
  let data := LocalLand.fusedData D tm
  ⟨{data.store with reads := TreeQueryReader.known data.store.reads},data.keys,
    TreeQueryReader.reader data.keys data.store.reads⟩

def snapshot (P : Prepared) (objects : Thunk ByteArray) (lb : ByteArray) : RdMachine.SnapF :=
  ⟨objects,.empty,lb,.ok P.source⟩

@[noinline] def plan (P : Prepared) (tab : Option TabI) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (objects : Thunk ByteArray) (lb : ByteArray) : Plan :=
  TreeQueryLand.plan tab P.keys P.queries prov rows now req (snapshot P objects lb)

theorem source_agrees {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) :
    (prepare D tm).source.Agrees st := by
  have hd : (LocalLand.fusedData D tm).store = clientStoreTexts D tm := by
    rw [LocalLand.fusedData_eq]
    exact LocalLand.compactStore_eq hl I hD hT
  have ha := clientStoreTexts_agrees hl I hD hT
  refine ⟨?_,?_⟩
  · exact TreeQueryReader.known_agrees (by simpa only [prepare,hd] using ha.reads)
  · simpa only [prepare,hd] using ha.objects

theorem queries_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) :
    (prepare D tm).queries =
      TreeReadMap.reader (TreePastSafe.retain (TreePastIndex.index (LocalLand.fusedData D tm).store.reads))
        (prepare D tm).source.reads := by
  have hd : (LocalLand.fusedData D tm).store = clientStoreTexts D tm := by
    rw [LocalLand.fusedData_eq]
    exact LocalLand.compactStore_eq hl I hD hT
  have hr : (LocalLand.fusedData D tm).store.reads.Agrees st := by
    rw [hd]
    exact (clientStoreTexts_agrees hl I hD hT).reads
  exact TreeQueryReader.reader_eq _ hl I hr (LocalLand.fused_keys_valid D tm)

theorem plan_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (tab : Option TabI) (ht : TabIFor st tab) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    plan (prepare D tm) tab prov rows now req objects lb =
      clientPlanTab tab prov rows now req (clientSnap D objects lb) := by
  let P := prepare D tm
  let S := snapshot P objects lb
  let T := loadedSnap objects lb
  have hs : P.source.Agrees st := source_agrees hl I hD hT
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
  have htab : ∀ s, T.st = .ok s → TabIFor s tab := by
    intro s he
    change (loadedSnap objects lb).st = .ok s at he
    rw [loadedSnap,hl] at he
    cases he
    exact ht
  unfold plan
  rw [queries_eq hl I hD hT,
    TreeQueryLand.plan_eq hl I hs _ H B tab ht P.keys hc prov rows now req S rfl,
    LocalLand.plan_eq tab P.keys prov rows now req S T hrel (invSnap_loadedSnap hl I) hcache htab]
  rw [clientPlanTab_eq hl I hD tab ht]
  unfold clientPlanTab loadedPlan
  rw [show S.rd = .ok P.source from rfl,addB_reads_eq hs I,ResolveSeen.reads_eq_loaded hs,
    RdMachine.planTableLandKeysU_sound tab ⟨{}⟩ prov rows now req S T hrel
      (invSnap_loadedSnap hl I) (fun E _ => emptyKeyCache_valid E.reads) htab]

#print axioms source_agrees
#print axioms queries_eq
#print axioms plan_eq
end Mochi.Foot.LocalLandQueries
