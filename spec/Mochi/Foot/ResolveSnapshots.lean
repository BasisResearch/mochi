import Mochi.Foot.UntouchedKeys
import Mochi.Foot.FramedSnapshots
import Mochi.Foot.ResolveAdmit

/-! Resolve, like a side landing, needs historical per-key snapshots. Reuse the
existing compact key reader instead of decoding whole changes for every file. -/
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- Share the base/head values and preserve unchanged historical keys through
the same request-local reader already used by refresh. -/
@[noinline] def resolveReadStore (cache : KeyCache) (inp : InputB) (D : StoreRd) : StoreRd :=
  refreshReadStore {D with reads := framedSnapshotReader cache (memoHeads D.reads)} inp

theorem resolveReadStore_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hd : D.Agrees st)
    (cache : KeyCache) (hc : cache.Valid D.reads) (inp : InputB) :
    resolveReadStore cache inp D = D := by
  unfold resolveReadStore
  rw [memoHeads_eq, framedSnapshotReader_eq hl I hd.reads cache hc]
  exact refreshReadStore_eq I hd inp

theorem resolveReaderSnapshot_eq (cache : KeyCache) (inp : InputB) (S : SnapF) (T : SnapT)
    (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    ({S with rd := S.rd.map (resolveReadStore cache inp)} : SnapF) = S := by
  obtain ⟨ho,hot,hlog,hreads,hload⟩ := h
  cases hr : S.rd with
  | error e => simp only [hr,Except.map]; cases S; simp_all
  | ok D =>
    cases hs : T.st with
    | error e => rw [hr,hs] at hreads; exact hreads.elim
    | ok st =>
      rw [hr,hs] at hreads
      simp only [hr,Except.map,resolveReadStore_eq (hload st hs) (I st hs) hreads cache (hc D hr)]
      cases S
      simp_all

@[noinline] def planResolveSnapshots (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd, req with
  | .ok D, .agent (.resolve ..) inp =>
    let p := planRRFCached cache replyF prov rows now (resolveReadStore cache inp D).reads req
      ⟨S.bytes,S.l,.ok default⟩
    if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
    else planResolveIndexed tab cache prov rows now req S
  | _, _ => planResolveIndexed tab cache prov rows now req S

/-- Reuse P3's read-side admission and its unchanged guarded fallback, with
the selected-item implementation and shared historical reader. -/
theorem planResolveSnapshots_admitted_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planResolveSnapshots tab cache prov rows now req S =
      planResolveAdmitted tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planResolveSnapshots,planResolveAdmitted,hr]
  | ok D =>
    cases req with
    | other r => simp only [planResolveSnapshots,planResolveAdmitted,hr]
    | agent cmd inp =>
      cases cmd <;> try simp only [planResolveSnapshots,planResolveAdmitted,hr]
      case resolve ids ws it rd j =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          simp only [planResolveSnapshots,planResolveAdmitted,hr,
            resolveReadStore_eq (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr),
            resolveSnapshot_eq (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr),
            ResolveItems.planRRQuick_eq]

theorem planResolveSnapshots_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planResolveSnapshots tab cache prov rows now req S =
      planTableLandKeysU tab cache prov rows now req S := by
  rw [planResolveSnapshots_admitted_eq tab cache prov rows now req S T h I hc,
    planResolveAdmitted_eq tab cache prov rows now req S T h I,
    planResolveIndexed_eq tab cache prov rows now req S T h I hc ht]

theorem planResolveSnapshots_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planResolveSnapshots tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [planResolveSnapshots_eq tab cache prov rows now req S T h I hc ht]
  exact planTableLandKeysU_sound tab cache prov rows now req S T h I hc ht

end Mochi.Remote.RdMachine
