import Mochi.Forge.Follow
import Mochi.Remote.Histories
import Mochi.Forge.Fast

/-!
# Every path's full history from the read index (C16-R-follow)

`Views.historiesP` follows a path across delete and re-create (and renames): the files ever given a
path under it. From the daemon's index: the ever-files from one pass over the tree ops
(`filesEverM_eq`), the file keys under each path prefix from one pass over those (`prefKeys_mem`),
a path whose keys are one key read from `keyRows` (as `historyK`), the rest filtering the rows.
`historiesPIx_eq`: it is `Views.historiesP`.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

/-- Every prefix of `q`, `[]` and `q` included. -/
def prefixesAll (q : List String) : List (List String) := (List.range (q.length + 1)).map q.take

theorem mem_prefixesAll (p q : List String) : p ∈ prefixesAll q ↔ p.isPrefixOf q = true := by
  unfold prefixesAll
  rw [List.mem_map, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [List.length_take, Nat.min_eq_left (by omega)]
  · intro h
    refine ⟨p.length, List.mem_range.2 ?_, h.symm⟩
    have := congrArg List.length h
    rw [List.length_take] at this
    omega

/-- Under each path prefix, the keys of the files ever given a path there. -/
def prefKeys (E : List (Nat × List String)) : Std.HashMap (List String) (List Path) :=
  E.foldr (fun x m => (prefixesAll x.2).eraseDups.foldl (insWG (fileKey x.1)) m) {}

theorem prefKeys_get (p : List String) : ∀ E : List (Nat × List String),
    (prefKeys E).getD p [] = (E.filter fun x => p.isPrefixOf x.2).map fun x => fileKey x.1
  | [] => by simp [prefKeys]
  | x :: E => by
    have ih := prefKeys_get p E
    unfold prefKeys at ih ⊢
    rw [List.foldr_cons, insWG_keys, ih, List.filter_cons]
    by_cases h : p.isPrefixOf x.2 = true
    · have hm : p ∈ prefixesAll x.2 := (mem_prefixesAll p x.2).2 h
      simp [hm, h]
    · have hm : p ∉ prefixesAll x.2 := fun hm => h ((mem_prefixesAll p x.2).1 hm)
      simp [hm, h]

/-- A path's full history from the rows, the keys under it and the rows per key. -/
def historyPK (rows : List Repo.ChangeInfo) (H : Std.HashMap Path (List Repo.ChangeInfo))
    (K : Std.HashMap (List String) (List Path)) (p : List String) : List Repo.ChangeInfo :=
  let ks := K.getD p []
  match ks.eraseDups with
  | [k] => H.getD k []
  | _ => let S := Std.HashSet.ofList ks
    rows.filter fun c => c.landed && c.writes.any fun w => S.contains w

theorem eraseDups_single {α : Type} [BEq α] [LawfulBEq α] {l : List α} {k : α} (h : l.eraseDups = [k]) (w : α) :
    w ∈ l ↔ w = k := by
  rw [← List.mem_eraseDups, h]; simp

theorem historyPK_eq (rows : List Repo.ChangeInfo) (E : List (Nat × List String)) (p : List String) :
    historyPK rows (keyRows rows) (prefKeys E) p =
      rows.filter fun c => c.landed && c.writes.any fun w =>
        ((Views.filesUnder E p).map fun x => fileKey x.1).contains w := by
  unfold historyPK
  have hk : (prefKeys E).getD p [] = (Views.filesUnder E p).map fun x => fileKey x.1 := by
    rw [prefKeys_get]; rfl
  dsimp only
  rw [hk]
  split
  · rename_i k hks
    rw [keyRows_get]
    apply List.filter_congr
    intro c _
    congr 1
    apply congrArg
    funext w
    have := eraseDups_single hks w
    rw [Bool.eq_iff_iff, beq_iff_eq, List.contains_iff_mem, this]
  · apply List.filter_congr
    intro c _
    congr 1
    apply congrArg
    funext w
    rw [Std.HashSet.contains_ofList]

/-- Every live path's full history, from the index and the head's tree ops. -/
def historiesPIx (ix : Rix) (ops : List Tree.Op) : List (List String × List ChangeId) :=
  let H := keyRows ix.rows
  let K := prefKeys (Views.filesEverM ops)
  (Views.dirPaths ix.live ++ ix.live.map (·.2)).map fun p => (p, (historyPK ix.rows H K p).map (·.id))

theorem historiesPIx_eq (st : FState) :
    historiesPIx (Rix.of st) (st.head.get treePath).treeOps.toList = Views.historiesP (Thin.srcOfT st) := by
  unfold historiesPIx Views.historiesP Views.allPaths Views.historyP
  simp only [historyPK_eq, Views.filesEverM_eq]
  have hr : (Rix.of st).rows = Repo.changes (Thin.srcOfT st) := changesF_eq st
  have hl : (Rix.of st).live = (Repo.files (Thin.srcOfT st)).getD [] := rfl
  rw [hr, hl]
  rfl

end Mochi.Remote.Flat

namespace Mochi.Remote.HistoriesPR

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix Mochi.Remote.Flat
open Mochi.Forge Mochi.Forge.Wire

/-- `GET /api/forge/histories-path`: every live path's full history (`Views.historiesP`), in the
shape of `histories`'s answer. -/
def isGet (h : Http.Head) : Bool :=
  h.method == "GET" && splitPath ((h.target.splitOn "?").headD "") == ["api", "forge", "histories-path"]

/-- The answer's text, as `mochi forge histories-path` prints it. -/
def text (ix : Rix) (st : FState) : String :=
  encode (.histories (historiesPIx ix (st.head.get treePath).treeOps.toList)) ++ "\n"

/-- **The answer is `historiesP`'s** (with the daemon's index the snapshot's). -/
theorem text_eq (st : FState) (ix : Rix) (h : ix = Rix.of st) :
    text ix st = encode (.histories (Views.historiesP (Thin.srcOfT st))) ++ "\n" := by
  subst h; unfold text; rw [historiesPIx_eq]

def reply (st : Except String FState) (ix : Rix) : ByteArray :=
  match st with
  | .error _ => responseB 503 "text/plain; charset=utf-8" "the store is not loaded\n".toUTF8
  | .ok st => responseB 200 "application/json" (text ix st).toUTF8

/-- `mochi forge histories-path`: the answer through the checkpoint path, as `serveC`. -/
def serveText (ck log : Bytes) (objs : Option Bytes) : Option String × List CAct :=
  match Mochi.Impl.Fast.loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (text (Rix.of st) st), [])

#guard isGet ⟨"GET", "/api/forge/histories-path", 0, false, none⟩
#guard isGet ⟨"GET", "/api/forge/histories-path?x=1", 0, false, none⟩
#guard !isGet ⟨"GET", "/api/forge/histories", 0, false, none⟩
#guard !isGet ⟨"POST", "/api/forge/histories-path", 0, false, none⟩

end Mochi.Remote.HistoriesPR
