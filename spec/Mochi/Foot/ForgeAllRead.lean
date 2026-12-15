import Mochi.Foot.ReadPlan
import Mochi.Hot.LiveConflicts

/-! Complete the forge API dispatch with the existing reader implementations.
Raw views need no change store. Conflicts use P7's live-inode enumerator. -/
namespace Mochi.Foot.ForgeAllRead
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
  Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire

def answerFrom (R : Rd) (doc : Nat → Option Lines.Doc) : Query → Answer
  | .raw p => Api.answer {ReplyRd.src R [] with doc} (.raw p)
  | .raws => Api.answer {ReplyRd.src R [] with doc} .raws
  | .conflicts =>
    let src := {ForgeRead.source R with doc}
    .conflicts ((LiveConflicts.conflicts src).map fun f => (f,pathOf src f))
  | q => ForgeRead.answerFrom R doc q

theorem answerFrom_eq (R : Rd) (doc : Nat → Option Lines.Doc) (q : Query) :
    answerFrom R doc q = ForgeRead.answerFrom R doc q := by
  cases q <;> try rfl
  case conflicts =>
    simp only [answerFrom,ForgeRead.answerFrom,ForgeRead.answer,Fast.usesIx,
      Bool.false_eq_true,ite_false,Api.answer,LiveConflicts.conflicts_eq]

def actsCached (tab : Option TabI) (R : Rd) (q : Query) : List Action :=
  [say (encode (answerFrom R (HeadDocs.doc tab R) q) ++ "\n")]

theorem actsCached_eq (tab : Option TabI) (R : Rd) (q : Query) :
    actsCached tab R q = ForgeRead.actsCached tab R q := by
  simp only [actsCached,answerFrom_eq,ForgeRead.actsCached]

end Mochi.Foot.ForgeAllRead

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planReadsAllCached (tab : Option TabI) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.other (.forge q) =>
    ⟨none,[],.acts (ForgeAllRead.actsCached tab (memoHeads D.reads) q)⟩
  | _,_ => planReadsCached tab prov rows now req S

theorem planReadsAllCached_eq (tab prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (H : ∀ st, T.st = .ok st → TabIFor st tab) :
    planReadsAllCached tab prov rows now req S = planKey prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planReadsAllCached,hr,planReadsCached_eq tab prov rows now _ S T h I H]
  | ok D =>
    cases req with
    | agent cmd inp => simp only [planReadsAllCached,hr,planReadsCached_eq tab prov rows now _ S T h I H]
    | other r =>
      cases r <;> try (simp only [planReadsAllCached,hr,planReadsCached_eq tab prov rows now _ S T h I H]; done)
      case forge q =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          rw [planKey_sound prov rows now _ S T h I]
          simp only [planReadsAllCached,hr,memoHeads_eq,ForgeAllRead.actsCached_eq,
            ForgeRead.actsCached_eq hd.reads (I st hs) tab (H st hs),ForgeRead.acts_eq hd.reads]
          cases rows <;> simp only [mkOfGT,planOnXKPT,planOnBRRT,planOnBHT,ReqB.toReq,forgeOn,hs]

end Mochi.Remote.RdMachine
