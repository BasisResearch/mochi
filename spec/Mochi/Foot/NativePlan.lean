import Mochi.Foot.IndexedPlan
import Mochi.Foot.LandNative
import Mochi.Foot.ReadAdmission

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planNative (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && readGate D.reads then
      match NativeLand.tryLand D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else planIndexed prov rows now req S
      | none => planIndexed prov rows now req S
    else planIndexed prov rows now req S
  | _,_ => planIndexed prov rows now req S

theorem planNative_sound (prov rows now req S T) (h : RelF2 S T) (I : InvSnap T) :
    planNative prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  unfold planNative
  cases hr : S.rd with
  | error e => exact planIndexed_sound prov rows now req S T h I
  | ok D =>
    cases req with
    | other r => exact planIndexed_sound prov rows now _ S T h I
    | agent cmd inp =>
      cases cmd <;> try exact planIndexed_sound prov rows now _ S T h I
      rename_i ws ag it rd j
      dsimp only
      split
      · next hg =>
        cases ha : NativeLand.tryLand D.reads now ws ag it rd j inp with
        | none => simp only [ha]; exact planIndexed_sound prov rows now _ S T h I
        | some acts =>
          simp only [ha]
          split
          · next hadmit =>
            obtain ⟨ho,hot,hlog,hreads,hload⟩ := h
            cases hs : T.st with
            | error e => rw [hr,hs] at hreads; exact hreads.elim
            | ok st =>
              rw [hr,hs] at hreads
              have hb : S.bytes = T.bytes := by simp only [SnapF.bytes,SnapT.bytes,ho,hot]
              have hp := NativeLand.tryLand_sound (hload st hs) (I st hs) hreads.reads
                prov rows now ws ag it rd j inp acts hg ha
              have hp' : mkOfGT prov rows none none now (.agent (.land ws ag it rd j) inp) T = actionsPlan acts := by
                rw [mkOfGT_eq]
                change daemonPlan prov rows now _ ⟨T.bytes,T.l,T.st⟩ = _
                rw [hs]
                exact hp
              rw [hp']
              change actionsPlan acts = RepairGate.guard _ _ T.st (actionsPlan acts)
              rw [hs,admitRd_sound (hload st hs) (I st hs) hreads _ _ _ hadmit]
          · exact planIndexed_sound prov rows now _ S T h I
      · exact planIndexed_sound prov rows now _ S T h I

def opsNative (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : FOps :=
  {opsIndexed prov rows objects log D with plan := planNative prov rows}

theorem opsNative_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st) (hD : D.Agrees st) :
    FOk2 (opsNative prov rows objects log D)
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  have H := opsIndexed_sound prov rows hl hD
  exact ⟨H.boot,H.after,planNative_sound prov rows⟩

theorem opsNativePrepared_sound (prov rows) {D : Disk.RdTables} {textIndex : Option Disk.Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    FOk2 (opsNative prov rows objects log (preparedCompact D textIndex))
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  rw [preparedCompact_eq hl I hD]
  apply opsNative_sound prov rows hl
  rw [preparedStoreText_eq,preparedStoreCached_eq]
  exact preparedStore_agrees hl I hD hT

#print axioms planNative_sound
#print axioms opsNative_sound
#print axioms opsNativePrepared_sound
end Mochi.Remote.RdMachine
