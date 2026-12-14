import Mochi.Foot.ForgeRead
import Mochi.Foot.SearchRead

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planReadsMapped (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.other (.search args) =>
    match SearchRead.acts (memoHeads D.reads) args with
    | some a => ⟨none,[],.acts a⟩
    | none => planForgeMapped prov rows now req S
  | _,_ => planForgeMapped prov rows now req S

theorem planReadsMapped_eq (prov rows now req S T) (h : RelF2 S T) (I : InvSnap T) :
    planReadsMapped prov rows now req S = planKey prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planReadsMapped,hr,planForgeMapped_eq prov rows now _ S T h I]
  | ok D =>
    cases req with
    | agent cmd inp => simp only [planReadsMapped,hr,planForgeMapped_eq prov rows now _ S T h I]
    | other r =>
      cases r <;> try simp only [planReadsMapped,hr,planForgeMapped_eq prov rows now _ S T h I]
      case search args =>
        cases ha : SearchRead.acts (memoHeads D.reads) args with
        | none => rfl
        | some a =>
          have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            rw [memoHeads_eq] at ha
            have he := SearchRead.acts_eq hd.reads (I st hs) args a ha
            rw [planKey_sound prov rows now _ S T h I]
            cases rows <;>
              simp only [mkOfGT,planOnXKPT,planOnBRRT,planOnBHT,ReqB.toReq,hs,he]

def planReadsCached (tab : Option TabI) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.other (.forge q) =>
    if ForgeRead.handled q then
      ⟨none,[],.acts (ForgeRead.actsCached tab (memoHeads D.reads) q)⟩
    else planReadsMapped prov rows now req S
  | _,_ => planReadsMapped prov rows now req S

theorem planReadsCached_eq (tab prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (H : ∀ st, T.st = .ok st → TabIFor st tab) :
    planReadsCached tab prov rows now req S = planKey prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planReadsCached,hr,planReadsMapped_eq prov rows now _ S T h I]
  | ok D =>
    cases req with
    | agent cmd inp => simp only [planReadsCached,hr,planReadsMapped_eq prov rows now _ S T h I]
    | other r =>
      cases r <;> try (simp only [planReadsCached,hr,planReadsMapped_eq prov rows now _ S T h I]; done)
      case forge q =>
        simp only [planReadsCached,hr]
        split
        · have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            rw [planKey_sound prov rows now _ S T h I]
            simp only [memoHeads_eq,ForgeRead.actsCached_eq hd.reads (I st hs) tab (H st hs),
              ForgeRead.acts_eq hd.reads]
            cases rows <;> simp only [mkOfGT,planOnXKPT,planOnBRRT,planOnBHT,ReqB.toReq,forgeOn,hs]
        · exact planReadsMapped_eq prov rows now _ S T h I

end Mochi.Remote.RdMachine
