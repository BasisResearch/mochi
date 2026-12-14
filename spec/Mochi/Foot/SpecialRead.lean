import Mochi.Foot.ForgeRead
import Mochi.Foot.CheckpointRead
import Mochi.Foot.FileAtRead
import Mochi.Remote.HistoriesP

namespace Mochi.Foot.SpecialRead
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Forge Mochi.Forge.Wire

def historyIndex (src : Repo.Src) : Rix.Rix :=
  ⟨0,0,Repo.changes src,(Repo.files src).getD [],.empty⟩

theorem histories_eq (src : Repo.Src) :
    Flat.historiesPIx (historyIndex src) src.tree = Views.historiesP src := by
  unfold Flat.historiesPIx Views.historiesP Views.allPaths Views.historyP historyIndex
  simp only [Flat.historyPK_eq,Views.filesEverM_eq]

def histories (R : Rd) : ByteArray :=
  responseB 200 "application/json"
    (encode (.histories (Flat.historiesPIx (RowsRead.index R) (CheckpointRead.source R).tree)) ++ "\n").toUTF8

theorem histories_reply_eq {R : Rd} {st : FState} (h : R.Agrees st) :
    histories R = HistoriesPR.reply (.ok st) (Rix.Rix.of st) := by
  rw [histories,RowsRead.index_eq]
  change responseB 200 "application/json"
    (encode (.histories (Flat.historiesPIx (historyIndex (ForgeRead.source R)) (ForgeRead.source R).tree)) ++ "\n").toUTF8 = _
  simp only [histories_eq,ForgeRead.source_eq h,HistoriesPR.reply,
    HistoriesPR.text_eq st _ rfl]

def canonical (h : Http.Head) (st : FState) : ByteArray :=
  if HeadCk.isCkStream h then HeadCk.ckStreamReplyB ⟨[],[],.ok st⟩ (Flat.Flat.of st)
  else if HistoriesPR.isGet h then HistoriesPR.reply (.ok st) (Rix.Rix.of st)
  else match FileAtR.parse h with
    | some (cid,f,fr,to) => FileAtR.reply (.ok st) (Flat.BixG.of st) cid f fr to
    | none => HeadCk.ckReplyB ⟨[],[],.ok st⟩ (Flat.Flat.of st)

def reply (h : Http.Head) (R : Rd) : ByteArray :=
  if HeadCk.isCkStream h then CheckpointRead.replyStream R
  else if HistoriesPR.isGet h then histories R
  else match FileAtR.parse h with
    | some (cid,f,fr,to) => FileAtRead.reply R cid f fr to
    | none => CheckpointRead.reply R

theorem reply_eq {R : Rd} {st : FState} (hR : R.Agrees st) (h : Http.Head) :
    reply h R = canonical h st := by
  simp only [reply,canonical,CheckpointRead.replyStream_eq hR,histories_reply_eq hR,
    CheckpointRead.reply_eq hR,FileAtRead.reply_eq hR]

end Mochi.Foot.SpecialRead
