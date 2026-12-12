import Mochi.Foot.Iface

namespace Mochi.Foot.ReplyObstruction

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def hidden (b : ByteArray) : FState :=
  { (default : FState) with objs := ⟨[([], b)]⟩ }

theorem hidden_inv (b : ByteArray) : (hidden b).Inv := by
  exact { FState.inv_empty with }

theorem hasObj_eq (a b : ByteArray) (h : Cli.Hash) :
    ((hidden a).objs.objs.lookup h).isSome = ((hidden b).objs.objs.lookup h).isSome := by
  simp only [hidden, List.lookup]
  split <;> rfl

theorem hidden_agrees (a b : ByteArray) : (Rd.ofState (hidden a)).Agrees (hidden b) where
  main := rfl
  storeOrder := rfl
  nextId := rfl
  nextChange := rfl
  headIs := rfl
  log := rfl
  obj _ := rfl
  hasObj h := hasObj_eq a b h
  writers _ := rfl
  head _ := rfl
  snap _ _ _ := rfl
  op _ := rfl
  anc _ := rfl
  text _ := rfl

theorem hidden_foot (a b : ByteArray) (N : Need) : FootOK (hidden a) (hidden b) N where
  main := rfl
  mainSet _ := rfl
  storeOrder := rfl
  nextId := rfl
  nextChange := rfl
  headIs := rfl
  log := rfl
  objs h := hasObj_eq a b h
  changes _ _ := rfl
  treeOps _ _ := rfl
  treeIds _ _ := rfl
  lineOps _ _ := rfl
  changesSub _ _ h := h
  snaps _ _ _ _ := rfl
  head _ _ := rfl
  env := {
    ops := fun _ _ => rfl
    ids := fun i o _ h => by
      change ((∅ : Std.HashMap Nat COp))[i]? = some o at h
      simp at h
    hb := fun _ _ _ _ _ _ _ _ => rfl }
  anc _ _ := rfl
  texts _ _ _ _ _ _ := rfl
  textsSub _ _ h := h

def probe : FState → List (Change R) → Change R → Report →
    List Action × List (String × Forge.Json.J) × Nat :=
  fun st _ _ _ => ([], [], 10 + ((st.objs.objs.head?.map (·.2.size)).getD 0))

def change : Change R := ⟨1, [], [], [], ⟨"", ""⟩⟩
def report : Report := ⟨[.clean], [], []⟩

theorem reply0_last : (landReplyOfO {} false "" "" 1 probe [] false
    (.ok (hidden ByteArray.empty, change, report))).getLast? = some (.exit 10) := by rfl

theorem reply1_last : (landReplyOfO {} false "" "" 1 probe [] false
    (.ok (hidden ([1] : List UInt8).toByteArray, change, report))).getLast? = some (.exit 11) := by rfl

/-- No planner can satisfy the current interface: the same reads and footprint
allow two invariant states whose permitted callback returns different exits. -/
theorem replySound_impossible (needR : Rd → ChangeId → Need)
    (replyF : Rd → Input → Bool → String → String → ChangeId →
      (FState → List (Change R) → Change R → Report →
        List Action × List (String × Forge.Json.J) × Nat) →
      List (List String × String) → Bool →
      Except String (FState × Change R × Report) → List Action) :
    ¬ ReplySound needR replyF := by
  intro H
  let a := ByteArray.empty
  let b := ([1] : List UInt8).toByteArray
  let R2 := Rd.ofState (hidden a)
  have h0 := H R2 (hidden a) (hidden a) {} false "" "" 1 probe [] false change report
    (hidden_inv a) (hidden_agrees a a) (hidden_foot a a _)
    (fun _ _ _ _ => rfl)
  have h1 := H R2 (hidden b) (hidden a) {} false "" "" 1 probe [] false change report
    (hidden_inv b) (hidden_agrees a b) (hidden_foot a b _)
    (fun _ _ _ _ => rfl)
  have bad := congrArg List.getLast? (h0.symm.trans h1)
  have bad' : some (Action.exit 10) = some (Action.exit 11) :=
    (reply0_last.symm.trans bad).trans reply1_last
  cases bad'

#print axioms replySound_impossible

theorem hidden_foot2 (a b : ByteArray) (N : Need) : FootOK2 (hidden a) (hidden b) N where
  toFootOK := hidden_foot a b N
  ancC _ _ := rfl

/-- The ancestor correction in version 2 does not constrain the callback. -/
theorem replySound2_impossible (needR : Rd → ChangeId → Need)
    (replyF : Rd → Input → Bool → String → String → ChangeId →
      (FState → List (Change R) → Change R → Report →
        List Action × List (String × Forge.Json.J) × Nat) →
      List (List String × String) → Bool →
      Except String (FState × Change R × Report) → List Action) :
    ¬ ReplySound2 needR replyF := by
  intro H
  let a := ByteArray.empty
  let b := ([1] : List UInt8).toByteArray
  let R2 := Rd.ofState (hidden a)
  have h0 := H R2 (hidden a) (hidden a) {} false "" "" 1 probe [] false change report
    (hidden_inv a) (hidden_agrees a a) (hidden_foot2 a a _)
    (fun _ _ _ _ => rfl)
  have h1 := H R2 (hidden b) (hidden a) {} false "" "" 1 probe [] false change report
    (hidden_inv b) (hidden_agrees a b) (hidden_foot2 a b _)
    (fun _ _ _ _ => rfl)
  have bad := congrArg List.getLast? (h0.symm.trans h1)
  have bad' : some (Action.exit 10) = some (Action.exit 11) :=
    (reply0_last.symm.trans bad).trans reply1_last
  cases bad'

#print axioms replySound2_impossible

end Mochi.Foot.ReplyObstruction
