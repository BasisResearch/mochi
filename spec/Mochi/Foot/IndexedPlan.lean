import Mochi.Foot.CompactDisk
import Mochi.Foot.KeyPrefix
import Mochi.Foot.SharedLand
import Mochi.Foot.WsDirect
import Mochi.Foot.ReplayObjects

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot

/-- Use the shared, content-indexed reader for requests requiring loaded state.
Each object is validated once and land records share ancestor snapshots. -/
def guardStateHash (S : SnapF) : Except String FState :=
  match S.rd with
  | .error e => .error e
  | .ok _ => (ReplayObjects.prepare S.bytes).load S.l

theorem guardStateHash_eq (S : SnapF) : guardStateHash S = guardStateLinear S := by
  cases hr : S.rd <;> simp only [guardStateHash,guardStateLinear,hr,ReplayObjects.prepare_eq,
    LoadedReplay.load_eq,FState.loadLinear_eq]

/-- Reuse the loaded daemon's thunked byte planner without forcing the store
into list bytes. The existing PlanT theorem identifies its complete result. -/
def compatibilityPlanThunk (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) (state : Except String FState) : Plan :=
  mkOfGT prov rows none none now req ⟨S.o,S.ot,S.l,state⟩

theorem compatibilityPlanThunk_eq (prov rows now req S state) :
    compatibilityPlanThunk prov rows now req S state =
      daemonPlan prov rows now req ⟨S.bytes,S.l,state⟩ := by
  rw [compatibilityPlanThunk,mkOfGT_eq]
  rfl

@[noinline] def planHashLand (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  if isLand req then
    let state := guardStateHash S
    let p := compatibilityPlanThunk prov rows now req S state
    RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req)
      (Thunk.pure state) p
  else planSharedLand prov rows now req S

theorem planHashLand_eq (prov rows now req S) :
    planHashLand prov rows now req S = planSharedLand prov rows now req S := by
  unfold planHashLand
  split
  · next h => simp only [planSharedLand,h,ite_true,guardStateHash_eq,compatibilityPlanThunk_eq]
  · rfl

/-- The shared op index removes the need to rebuild a key's op table. Keep
status's byte-store argument lazy, just as the existing specialized router does. -/
def planUncached (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.status ws j) inp => actionsPlan (statusB D.reads j ws inp)
  | _,_ => planRdLazy prov rows now req S

theorem planUncached_eq (prov rows now req S) :
    planUncached prov rows now req S = planRdLazy prov rows now req S := by
  cases hr : S.rd with
  | error e => simp only [planUncached,hr]
  | ok D =>
    cases req with
    | other r => simp only [planUncached,hr]
    | agent cmd inp =>
      cases cmd <;> simp only [planUncached,hr] <;>
        simp only [planRdLazy,hr] <;> rfl

/-- Every read uses the indexed lookup. Writes retain repair admission and the
single bounded compatibility state until the native land part is available. -/
def planIndexed (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  if isLand req then planHashLand prov rows now req S else
    RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req)
      (Thunk.mk fun _ => guardStateHash S) (planUncached prov rows now req S)

theorem planIndexed_sound (prov rows now req S T) (h : RelF2 S T) (I : InvSnap T) :
    planIndexed prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  unfold planIndexed
  split
  · rw [planHashLand_eq,planSharedLand_eq]
    exact planRepaired_sound prov rows now req S T h I
  · rw [RepairGate.guardLazy_eq,planUncached_eq,← planRd_eq_lazy,
      planRd_sound prov rows now req S T h I]
    change RepairGate.guard _ _ (guardStateHash S) _ = _
    rw [guardStateHash_eq,guardStateLinear_eq,guardState_eq S T h]
    rfl

theorem planIndexed_eq (prov rows now req S T) (h : RelF2 S T) (I : InvSnap T) :
    planIndexed prov rows now req S = planSharedLand prov rows now req S := by
  rw [planIndexed_sound prov rows now req S T h I,planSharedLand_eq,
    planRepaired_sound prov rows now req S T h I]

/-- Extend the reader directly. The old per-key preparation is redundant
with an indexed op reader; StoreRd.after_sound is the original extension contract. -/
def opsIndexed (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : FOps :=
  {opsSharedLand prov rows objects log D with
    after := fun R b => R.after b.objs b.recs
    plan := planIndexed prov rows}

theorem opsIndexed_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) :
    FOk2 (opsIndexed prov rows objects log D)
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  exact ⟨StoreRd.bootPinned_sound hl hD,
    fun R st ob lb b hl I hR => StoreRd.after_sound hl I hR b.objs b.recs,
    planIndexed_sound prov rows⟩

theorem opsIndexedPrepared_sound (prov rows) {D : Disk.RdTables} {textIndex : Option Disk.Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    FOk2 (opsIndexed prov rows objects log (preparedCompact D textIndex))
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  rw [preparedCompact_eq hl I hD]
  apply opsIndexed_sound prov rows hl
  rw [preparedStoreText_eq,preparedStoreCached_eq]
  exact preparedStore_agrees hl I hD hT

theorem preparedCompact_keys_valid (D : Disk.RdTables) (textIndex) :
    (preparedCompactData D textIndex).keys.Valid (preparedCompact D textIndex).reads := by
  rw [preparedCompact_keys]
  exact makeKeys_valid _ _ _ (preparedCompact_obj D textIndex)

#print axioms opsIndexedPrepared_sound
#print axioms preparedCompact_keys_valid
#print axioms guardStateHash_eq
#print axioms compatibilityPlanThunk_eq
#print axioms planHashLand_eq
#print axioms planUncached_eq
#print axioms planIndexed_sound
#print axioms planIndexed_eq
#print axioms opsIndexed_sound
end Mochi.Remote.RdMachine
