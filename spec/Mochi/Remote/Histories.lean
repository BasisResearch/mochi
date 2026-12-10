import Mochi.Remote.SearchG

/-!
# Every path's history from the read index (C27-R)

`histories` filtered every change row once per path (Cove: refused at 30 s). `keyRows rows` lists,
per file key, the landed rows writing it, in one pass (`keyRows_get`); a path with one file under
it reads its history there (`historyK_eq`), a directory filters the rows as `Rix.historyIx` does.
`historiesIx_eq`: it is `Views.histories`; `readHs_eq`: the reply is `renderB` of `planOn`'s.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

/-- The landed rows under each key they write, in row order. -/
def keyRows (rows : List Repo.ChangeInfo) : Std.HashMap Path (List Repo.ChangeInfo) :=
  rows.foldr (fun c m => if c.landed then c.writes.eraseDups.foldl (insWG c) m else m) {}

theorem keyRows_get (k : Path) : ∀ rows : List Repo.ChangeInfo,
    (keyRows rows).getD k [] = rows.filter fun c => c.landed && c.writes.any fun w => w == k
  | [] => by simp [keyRows]
  | c :: rows => by
    unfold keyRows
    rw [List.foldr_cons]
    have ih := keyRows_get k rows
    unfold keyRows at ih
    rw [List.filter_cons]
    by_cases hl : c.landed = true
    · rw [if_pos hl, insWG_keys, ih]
      have hiff : (k ∈ c.writes) ↔ ((c.writes.any fun w => w == k) = true) := by
        simp only [List.any_eq_true, beq_iff_eq, exists_eq_right]
      by_cases hk : (c.writes.any fun w => w == k) = true
      · simp [hiff.2 hk, hk, hl]
      · have hn : k ∉ c.writes := fun h => hk (hiff.1 h)
        simp [hn, hk, hl]
    · simp only [Bool.not_eq_true] at hl
      simp [hl, ih]

/-- A path's history: one lookup when one file is under it. -/
def historyK (ix : Rix) (H : Std.HashMap Path (List Repo.ChangeInfo)) (p : List String) : List Repo.ChangeInfo :=
  match (Views.filesUnder ix.live p).map fun x => fileKey x.1 with
  | [k] => H.getD k []
  | _ => historyIx ix p

theorem historyK_eq (ix : Rix) (p : List String) : historyK ix (keyRows ix.rows) p = historyIx ix p := by
  unfold historyK
  split
  · rename_i k hks
    rw [keyRows_get]
    unfold historyIx
    simp only [hks]
    apply List.filter_congr
    intro c _
    congr 1
    apply congrArg
    funext w
    rw [Std.HashSet.contains_ofList]
    simp only [List.contains, List.elem]
    cases w == k <;> rfl
  · rfl

def historiesIx (ix : Rix) : List (List String × List ChangeId) :=
  let H := keyRows ix.rows
  (Views.dirPaths ix.live ++ ix.live.map (·.2)).map fun p => (p, (historyK ix H p).map (·.id))

theorem historiesIx_eq (st : FState) : historiesIx (Rix.of st) = Views.histories (Thin.srcOfT st) := by
  unfold historiesIx Views.histories Views.allPaths
  simp only [historyK_eq, historyIx_eq, historyF_eq]
  rfl

def usesHs : Req → Bool
  | .forge .histories => true
  | _ => false

def readHs (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (ix : Rix) : ByteArray :=
  match req, S.st with
  | .forge .histories, .ok _ => sayB rt (encode (.histories (historiesIx ix)) ++ "\n").toUTF8
  | _, _ => renderB rt (planOn now req S).reply

/-- **`readHs` is the reply `planOn` gives, rendered by `renderB`.** -/
theorem readHs_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (ix : Rix)
    (h : ∀ st, S.st = .ok st → ix = Rix.of st) :
    readHs now rt req S ix = renderB rt (planOn now req S).reply := by
  unfold readHs
  split
  · rename_i st hst
    rw [h st hst, sayB_eq, historiesIx_eq,
      show Answer.histories (Views.histories (Thin.srcOfT st)) = answer (Src.ofF st) .histories from
        Thin.answer_srcOfT st .histories]
    simp only [planOn, forgeOn, hst, serveB, serveR, storeFree, Bool.false_eq_true, ite_false,
      Fast.serveSt_eq, say]
  · rfl

end Mochi.Remote.Flat
