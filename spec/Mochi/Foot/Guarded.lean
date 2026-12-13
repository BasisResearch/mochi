import Mochi.Foot.Mapped
import Mochi.Remote.TreeGate

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot

/-- An error read bundle preserves the error. A successful bundle validates
against the actual pinned bytes, only inside the lazy admission continuation. -/
def guardState (S : SnapF) : Except String FState :=
  match S.rd with
  | .error e => .error e
  | .ok _ => FState.loadB S.bytes S.l

theorem guardState_eq (S : SnapF) (T : SnapT) (h : RelF2 S T) :
    guardState S = T.st := by
  have hR := h.2.2.2.1
  unfold StoreReadsFor at hR
  cases hr : S.rd with
  | error e =>
    cases ht : T.st with
    | ok st => rw [hr, ht] at hR; exact hR.elim
    | error e' =>
      rw [hr, ht] at hR
      simpa only [guardState, hr, ht] using congrArg Except.error hR
  | ok D =>
    cases ht : T.st with
    | error e => rw [hr, ht] at hR; exact hR.elim
    | ok st =>
      have hl := h.2.2.2.2 st ht
      have hb : S.bytes = T.bytes := by simp only [SnapF.bytes, SnapT.bytes, h.1, h.2.1]
      simp only [guardState, hr, hb, h.2.2.1, hl, ht]

def planGuarded (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  TreeGate.guardLazy (TreeGate.checkedReqB req) (Thunk.mk fun _ => guardState S)
    (planKey prov rows now req S)

theorem planGuarded_sound (prov rows now req S T) (h : RelF2 S T) (I : InvSnap T) :
    planGuarded prov rows now req S =
      TreeGate.guardB req T (mkOfGT prov rows none none now req T) := by
  unfold planGuarded
  rw [TreeGate.guardLazy_eq, planKey_sound prov rows now req S T h I]
  change TreeGate.guard (TreeGate.checkedReqB req) (guardState S) _ = _
  rw [guardState_eq S T h]
  rfl

def opsGuarded (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : FOps :=
  { opsKey prov rows objects log D with plan := planGuarded prov rows }

theorem opsGuarded_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) :
    FOk2 (opsGuarded prov rows objects log D)
      (fun now req T => TreeGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  exact ⟨StoreRd.bootPinned_sound hl hD,
    fun R st ob lb b hl I hR => StoreRd.after_sound hl I hR b.objs b.recs,
    planGuarded_sound prov rows⟩

theorem opsPreparedGuarded_sound (prov rows) {D : Disk.RdTables} {textIndex : Option Disk.Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    FOk2 (opsGuarded prov rows objects log (preparedStore D textIndex))
      (fun now req T => TreeGate.guardB req T (mkOfGT prov rows none none now req T)) :=
  opsGuarded_sound prov rows hl (preparedStore_agrees hl I hD hT)

#print axioms guardState_eq
#print axioms planGuarded_sound
#print axioms opsGuarded_sound
#print axioms opsPreparedGuarded_sound
end Mochi.Remote.RdMachine
