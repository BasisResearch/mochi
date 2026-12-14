import Mochi.Foot.KeyRead
import Mochi.Remote.FileAtR

namespace Mochi.Foot.FileAtRead
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge Mochi.Forge.Json

theorem writerOps (S : List (Change R)) (P : Change R → Bool) (p : Path) :
    (((S.filter fun c => decide (p ∈ c.writes)).filter P).flatMap fun c => lopsAt c p) =
      ((S.filter P).flatMap fun c => lopsAt c p) := by
  have hf : (S.filter fun c => decide (p ∈ c.writes)).filter P =
      (S.filter P).filter fun c => decide (p ∈ c.writes) := by
    simp only [List.filter_filter,Bool.and_comm]
  rw [hf]
  exact Site.opsOfL_writes p (S.filter P)

def placed (R : Rd) (o : CObj) (f : Nat) : Option (List (Nat × Bool)) :=
  let es := ReplyRd.edges R
  let P := Site.memQ es o.id (pastF (adjOf es) (es.length + 1) o.id)
  LinesS.placeRun (((ReplyRd.writerChanges R (fileKey f)).filter fun c => c.id == o.id || P c.id).flatMap
    fun c => lopsAt c (fileKey f)) []

theorem placed_eq {R : Rd} {st : FState} (h : R.Agrees st) (o : CObj) (f : Nat) :
    placed R o f = Site.placedAt (Thin.storeOfT st) (Thin.expandT o) f := by
  simp only [placed,Site.memQ_eq,ReplyRd.writerChanges_eq h,ReplyRd.edges_eq,ReplyRd.store_eq h,writerOps,
    Site.placedAt]
  rfl

def answer (R : Rd) (cid : ChangeId) (f : Nat) (a b : Option Nat) : Option J := do
  let o ← R.obj cid
  let ls ← placed R o f
  let xs := ls.filterMap fun (x,live) => if live then some x else none
  pure (.obj [("change",.num cid),("inode",.num f),("total",.num xs.length),("from",.num (a.getD 0)),
    ("lines",.arr ((Site.slice xs a b).map fun x => .obj [("id",.num x),
      ("text",.str (Api.lineText (fun y => (R.text y).map (·.toList)) x))]))])

theorem answer_eq {R : Rd} {st : FState} (h : R.Agrees st) (cid f a b) :
    answer R cid f a b = Site.fileAtJ st cid f a b := by
  simp only [answer,Site.fileAtJ,h.obj,placed_eq h,h.text,Site.lineTextOf,Site.fileAt]
  cases st.changes[cid]? with
  | none => rfl
  | some o =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases Site.placedAt (Thin.storeOfT st) (Thin.expandT o) f <;> rfl

def reply (R : Rd) (cid f : Nat) (a b : Option Nat) : ByteArray :=
  match answer R cid f a b with
  | some j => responseB 200 "application/json" (Site.lineSF j).toUTF8
  | none => responseB 404 "text/plain; charset=utf-8" "no such change, or its snapshot of the file does not place\n".toUTF8

theorem reply_eq {R : Rd} {st : FState} (h : R.Agrees st) (cid f a b) :
    reply R cid f a b = FileAtR.reply (.ok st) (Flat.BixG.of st) cid f a b := by
  rw [FileAtR.reply_ok st _ rfl]
  simp only [reply,answer_eq h,Site.lineSF_eq]
  rfl

end Mochi.Foot.FileAtRead
