import Mochi.Remote.ReplanDelta
import Mochi.Remote.TreeGuardMemo

/-! The original exact document memo plus exact directory-graph validation.
Both contracts are state-independent; every new batch is still replayed and
checked against the current state. No stale allocated batch is accepted. -/
namespace Mochi.Remote.ReplanCache
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure Memo where
  align : ReplanAlign.Memo
  trees : TreeGuardMemo.Memo

def empty : Memo := ⟨[], []⟩
def Sound (m : Memo) : Prop := ReplanAlign.Sound m.align ∧ TreeGuardMemo.Sound m.trees

theorem empty_sound : Sound empty := ⟨ReplanAlign.empty_sound, TreeGuardMemo.empty_sound⟩

def guarded (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × Memo :=
  let res := ReplanDelta.mk m.align prov rows kept tab now req S
  let chk := TreeGuardMemo.guard m.trees (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st res.1
  (chk.1, ⟨res.2, chk.2⟩)

theorem guarded_eq {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    (guarded m prov rows kept tab now req S).1 =
      RepairGate.guardB req S (mkOfResolveCT prov rows kept tab now req S) := by
  simp only [guarded, TreeGuardMemo.guard_eq h.2, ReplanDelta.mk_eq h.1, RepairGate.guardB]

theorem guarded_sound {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Sound (guarded m prov rows kept tab now req S).2 :=
  ⟨ReplanDelta.mk_sound h.1 prov rows kept tab now req S,
   TreeGuardMemo.guard_sound h.2 _ _ _ _⟩

theorem after_landings_eq {m : Memo} (h : Sound m) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) (req : ReqB) (S : SnapT) (committed : List Plan) :
    (guarded m prov rows kept tab now req (committed.foldl SnapT.after S)).1 =
      RepairGate.guardB req (committed.foldl SnapT.after S)
        (mkOfResolveCT prov rows kept tab now req (committed.foldl SnapT.after S)) :=
  guarded_eq h prov rows kept tab now req _

theorem wait_eq {m : Memo} (h : Sound m) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) (req : ReqB) {S : SnapT} {s : DStateT}
    (hs : planSnapT s = some S) :
    waitStep (dNextT (fun _ _ _ => (guarded m prov rows kept tab now req S).1) s) (now, req) =
      waitStep (dNextT (fun n r snap => RepairGate.guardB r snap
        (mkOfResolveCT prov rows kept tab n r snap)) s) (now, req) := by
  rw [guarded_eq h]
  exact waitStep_const (mk := fun n r snap => RepairGate.guardB r snap
    (mkOfResolveCT prov rows kept tab n r snap)) hs now req

/-- At most six input references; discard equal repeats using the same proved equality check. -/
def unique (xs : List (Array Tree.Op)) : List (Array Tree.Op) :=
  xs.foldl (fun acc a => if acc.any (fun b => TreeGuardMemo.same a b) then acc else acc ++ [a]) []

/-- Keep input references in the parent. Never serialize their operation pasts. -/
def context (m : Memo) (req : ReqB) (S : SnapT) : List (Array Tree.Op) :=
  unique (match S.st with
  | .error _ => m.trees.map (·.ops)
  | .ok st =>
    ((RepairGate.baseReqB req).bind (TreeGuardMemo.baseArray st)).toList ++
      [TreeGuardMemo.treeArray st] ++ m.trees.map (·.ops))

abbrev Packet := Plan × ReplanAlign.Memo × List (Option Bool)
def packetCodec : Codec Packet :=
  Codec.prod Mochi.Remote.C.plan (Codec.prod ReplanAlign.memoCodec (Codec.list (Codec.option Codec.bool)))

def restored (ctx : List (Array Tree.Op)) (m : Memo) : Memo :=
  ⟨m.align, (TreeGuardMemo.restore ctx (TreeGuardMemo.answers m.trees ctx)).take 4⟩

def encode (ctx : List (Array Tree.Op)) (v : Plan × Memo) : Bytes :=
  packetCodec.enc (v.1, v.2.align, TreeGuardMemo.answers v.2.trees ctx)

def decode (ctx : List (Array Tree.Op)) (bytes : Bytes) : Option (Plan × Memo) :=
  (packetCodec.decode bytes).map fun (p, align, answers) =>
    (p, ⟨align, (TreeGuardMemo.restore ctx answers).take 4⟩)

/-- Dropping unavailable cache keys changes no answer. The restored memo remains
sound for every later state, and the complete Plan survives the transport. -/
theorem packet_roundtrip (ctx : List (Array Tree.Op)) (p : Plan) (m : Memo) :
    decode ctx (encode ctx (p, m)) = some (p, restored ctx m) := by
  simp only [decode, encode, Codec.decode_encode, Option.map_some, restored]

theorem restored_sound {m : Memo} (h : Sound m) (ctx : List (Array Tree.Op)) : Sound (restored ctx m) :=
  ⟨h.1, TreeGuardMemo.take_sound (TreeGuardMemo.restore_answers_sound h.2 ctx) 4⟩

#print axioms guarded_eq
#print axioms guarded_sound
#print axioms after_landings_eq
#print axioms wait_eq
#print axioms packet_roundtrip
#print axioms restored_sound
end Mochi.Remote.ReplanCache
