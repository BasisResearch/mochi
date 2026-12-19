import Mochi.Foot.ConflictsRead
import Mochi.Forge.Fast
import Mochi.Foot.RowsRead
import Mochi.Foot.DocMemo
import Mochi.Foot.OwnerLinear
import Mochi.Foot.HeadDocs

namespace Mochi.Foot.ForgeRead
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire

def source (R : Rd) : Repo.Src := ReplyRd.src R (ReplyRd.store R)

theorem source_eq {R : Rd} {st : FState} (h : R.Agrees st) : source R = Thin.srcOfT st := by
  rw [source,ReplyRd.store_eq h,ReplyRd.src_eq h]
  rfl

def conflictsOutFast (src : Repo.Src) : List (Nat × Option (List String)) :=
  (ConflictsRd.conflictsFrom src (Repo.files src)).map fun f => (f,pathOf src f)

theorem conflictsOutFast_eq (src : Repo.Src) : conflictsOutFast src = conflictsOut src := by
  simp only [conflictsOutFast,conflictsOut,ConflictsRd.conflictsFrom_eq]

def answerIndexed (src : Repo.Src) (ix : Fast.OwnerIx) : Query → Answer
  | .bundle => .bundle (Repo.changes src) (filesOut src) (conflictsOutFast src)
      (Fast.blamesIx src ix) (dirsOutF src)
  | q => Fast.answerIx src ix q

theorem answerIndexed_eq (src : Repo.Src) (ix : Fast.OwnerIx) (q : Query) :
    answerIndexed src ix q = Fast.answerIx src ix q := by
  cases q <;> try rfl
  simp only [answerIndexed,Fast.answerIx,conflictsOutFast_eq,← dirsOut_eq_dirsOutF]

def answer (src : Repo.Src) (q : Query) : Answer :=
  if Fast.usesIx q then answerIndexed src (OwnerLinear.build src) q else Api.answer src q

theorem answer_eq (src : Repo.Src) (q : Query) : answer src q = Api.answer src q := by
  simp only [answer,answerIndexed_eq,OwnerLinear.answerIx_eq,ite_self]

def findObject (get : Nat → Option CObj) (i : Nat) : List Nat → Option CObj
  | [] => none
  | x::xs => match get x with
    | none => findObject get i xs
    | some o => if o.id == i then some o else findObject get i xs

theorem findObject_eq (get i xs) : findObject get i xs = (xs.filterMap get).find? (·.id == i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : get x with
    | none => simpa [findObject,hg] using ih
    | some o => cases hi : o.id == i <;> simp [findObject,hg,hi,ih]

def change (R : Rd) (i : Nat) : Answer :=
  match (findObject R.obj i R.storeOrder.toList).map Thin.expandT with
  | none => .change i none []
  | some c =>
    let src := ReplyRd.src R []
    let fl : Mochi.Remote.Flat.Flat := ⟨0,0,Repo.files src,{},[]⟩
    .change i (some (Repo.ChangeInfo.of R.main.toList c))
      ((Mochi.Remote.Flat.editsOfFl fl c).map (fun e => withOps src c (editOut src e)))

theorem change_eq (R : Rd) (i : Nat) : change R i = Api.answer (source R) (.change i) := by
  have hf : (ReplyRd.store R).find? (·.id == i) =
      (findObject R.obj i R.storeOrder.toList).map Thin.expandT := by
    have hs : ReplyRd.store R = (CliReadRd.objects R).map Thin.expandT := by
      simp only [ReplyRd.store,CliReadRd.objects,List.map_filterMap]
    rw [hs,Mochi.Remote.Flat.find?_map_expandT,findObject_eq]
    rfl
  simp only [change,Api.answer,Views.changeAt,source,ReplyRd.src,hf]
  cases ho : findObject R.obj i R.storeOrder.toList with
  | none => rfl
  | some o =>
    simp only [Option.map_some,editsOut,Views.editsOf,Mochi.Remote.Flat.editsOfFl]
    rfl

def answerFrom (R : Rd) (doc : Nat → Option Lines.Doc) : Query → Answer
  | .changes => .changes (RowsRead.rows R)
  | .files => answer {ReplyRd.src R [] with doc} .files
  | .tree p => answer {ReplyRd.src R [] with doc} (.tree p)
  | .history p => .history p (Mochi.Remote.Rix.historyIx (RowsRead.index R) (Views.pathParts p))
  | .histories => .histories (Mochi.Remote.Flat.historiesIx (RowsRead.index R))
  | .change i => change R i
  | .bundle =>
    let src := DocMemo.source {source R with doc}
    .bundle (RowsRead.rowsSource src) (filesOut src) (conflictsOutFast src)
      (Fast.blamesIx src (OwnerLinear.build src)) (dirsOutF src)
  | q => answer {source R with doc} q

def answerFor (R : Rd) (q : Query) : Answer := answerFrom R (ReplyRd.src R []).doc q

theorem answerFrom_eq (R : Rd) (doc : Nat → Option Lines.Doc)
    (h : doc = (ReplyRd.src R []).doc) (q : Query) : answerFrom R doc q = answerFor R q := by
  rw [h]
  rfl

theorem answerFor_eq (R : Rd) (q : Query) : answerFor R q = answer (source R) q := by
  cases q <;> try rfl
  case changes => exact congrArg Answer.changes (RowsRead.rows_eq R)
  case change i => exact change_eq R i
  case history p =>
    change Answer.history p (Mochi.Remote.Rix.historyIx (RowsRead.index R) _) =
      Answer.history p (Views.history (source R) _)
    rw [RowsRead.index_eq,RowsRead.historyFor_eq]
    rfl
  case histories =>
    change Answer.histories (Mochi.Remote.Flat.historiesIx (RowsRead.index R)) =
      Answer.histories (Views.histories (source R))
    rw [RowsRead.index_eq,RowsRead.historiesFor_eq]
    rfl
  case bundle =>
    simp only [answerFor,answerFrom,answer,Fast.usesIx,ite_true,answerIndexed,DocMemo.source_eq]
    rw [RowsRead.rowsSource_eq]
    rfl

def acts (R : Rd) (q : Query) : List Action := [say (encode (answerFor R q) ++ "\n")]

theorem acts_eq {R : Rd} {st : FState} (h : R.Agrees st) (q : Query) :
    acts R q = BlameF.serveB q st := by
  rw [BlameF.serveB_eq,Fast.serveSt_eq]
  simp only [acts,answerFor_eq,answer_eq,source_eq h,Thin.answer_srcOfT]

def actsCached (tab : Option TabI) (R : Rd) (q : Query) : List Action :=
  [say (encode (answerFrom R (HeadDocs.doc tab R) q) ++ "\n")]

theorem actsCached_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (tab : Option TabI) (H : TabIFor st tab) (q : Query) : actsCached tab R q = acts R q := by
  simp only [actsCached,HeadDocs.docs_eq hR I tab H,answerFrom_eq R _ rfl,acts]

def handled : Query → Bool
  | .raw _ | .raws | .conflicts => false
  | _ => true

end Mochi.Foot.ForgeRead

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planForgeMapped (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.other (.forge q) =>
    if ForgeRead.handled q then ⟨none,[],.acts (ForgeRead.acts (memoHeads D.reads) q)⟩
    else planKey prov rows now req S
  | _,_ => planKey prov rows now req S

theorem planForgeMapped_eq (prov rows now req S T) (h : RelF2 S T) (I : InvSnap T) :
    planForgeMapped prov rows now req S = planKey prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planForgeMapped,hr]
  | ok D =>
    cases req with
    | agent cmd inp => simp only [planForgeMapped,hr]
    | other r =>
      cases r <;> try simp only [planForgeMapped,hr]
      case forge q =>
        split
        · have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            rw [planKey_sound prov rows now _ S T h I]
            simp only [memoHeads_eq,ForgeRead.acts_eq hd.reads]
            cases rows <;> simp only [mkOfGT,planOnXKPT,planOnBRRT,planOnBHT,ReqB.toReq,forgeOn,hs]
        · rfl

end Mochi.Remote.RdMachine
