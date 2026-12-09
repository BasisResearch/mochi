import Mochi.Remote.Bix
import Mochi.Remote.HeadCkW
import Mochi.Impl.ByteArr

/-!
# Search from the flattened lines and the writers index (C27-R)

`answer` of `search n` built the whole thin store's owner index (every line every landed change
inserted, in every file) on each request, and re-flattened every live file (Cove: 8.5 s). `searchFl`
reads each live file's lines from `Flat`, and only for a file with a matching line builds that key's
owners from its landed writers (`ownerAt`, `Bix`). Matching is core's `String.contains`
(`occursF_eq`, from `String.contains_string_eq_internal`), not two character lists a line. `searchFl_eq`: it is `answer`'s search;
`readSr_eq`: the reply is `renderB` of `planOn`'s.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

/-- `Views.occurs`, by core's string search instead of the two strings' character lists. -/
def occursF (n s : String) : Bool := s.contains n

theorem occursF_eq (n s : String) : occursF n s = Views.occurs n s := by
  unfold occursF Views.occurs; exact String.contains_string_eq_internal

/-- `Views.lineText` of the store's text, decoded from the stored bytes without a list of them. -/
def lineTextF (st : FState) (x : Nat) : String :=
  match st.texts[x]? with
  | none => ""
  | some b => match String.fromUTF8? b with
    | some s => s
    | none => String.ofList (b.toList.map fun u => Char.ofNat u.toNat)

theorem lineTextF_eq (st : FState) (x : Nat) : lineTextF st x = Views.lineText (srcH st).text x := by
  unfold lineTextF Views.lineText srcH
  show _ = (match st.texts[x]?.map (fun (b : ByteArray) => b.toList) with
    | none => ""
    | some b => match String.fromUTF8? b.toByteArray with
      | some s => s
      | none => String.ofList (b.map fun (u : UInt8) => Char.ofNat u.toNat))
  cases st.texts[x]? with
  | none => rfl
  | some b => simp only [Option.map_some, BA.toByteArray_toList]

/-- The hits in one live file. -/
def fileHitsFl (st : FState) (fl : Flat) (bx : Bix) (n : String) (x : Nat × List String) : List Views.Hit :=
  match fl.docs.getD x.1 none with
  | none => []
  | some d =>
    let ms := d.filter fun l => occursF n (lineTextF st l)
    if ms.isEmpty then [] else
    let O := ownerAt (landedWritersB bx (fileKey x.1)) (fileKey x.1)
    ms.filterMap fun l => O[l]?.map fun c => ⟨x.1, x.2, l, c.id⟩

def searchFl (st : FState) (fl : Flat) (bx : Bix) (n : String) : Answer :=
  .search n ((fl.fs.getD []).filter fun x => occursF n (Cli.pathStr x.2))
    (((fl.fs.getD []).flatMap (fileHitsFl st fl bx n)).map (hitOut (srcH st)))

theorem filterMap_ite {α β : Type} (p : α → Bool) (f : α → Option β) : ∀ l : List α,
    l.filterMap (fun a => if p a then f a else none) = (l.filter p).filterMap f
  | [] => rfl
  | a :: l => by
    by_cases h : p a = true
    · simp only [List.filterMap_cons, h, ite_true, List.filter_cons]
      rw [filterMap_ite p f l]
    · simp only [List.filterMap_cons, h, Bool.false_eq_true, ite_false, List.filter_cons]
      exact filterMap_ite p f l

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ (l : List α) (_ : ∀ x ∈ l, f x = g x),
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_congr' l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem fileHitsFl_eq (st : FState) (n : String) {fs : List (Tree.Inode × List String)}
    (hfs : Repo.files (srcH st) = some fs) {x : Nat × List String} (hx : x ∈ fs) :
    fileHitsFl st (Flat.of st) (Bix.of st) n x =
      Views.fileHits (Thin.srcOfT st) (Repo.owner (Thin.srcOfT st)) n x := by
  have hf : x.1 ∈ fs.map (·.1) := List.mem_map.2 ⟨x, hx, rfl⟩
  unfold fileHitsFl Views.fileHits
  rw [docs_live st hfs hf]
  simp only [occursF_eq, lineTextF_eq]
  show _ = (match (srcH st).doc x.1 with
    | none => []
    | some d => d.filterMap fun l => if Views.occurs n (Views.lineText (srcH st).text l) then
        (Repo.owner (Thin.srcOfT st) (fileKey x.1) l).map fun (c : Change R) => (⟨x.1, x.2, l, c.id⟩ : Views.Hit)
      else none)
  cases (srcH st).doc x.1 with
  | none => rfl
  | some d =>
    simp only
    rw [filterMap_ite]
    split
    · rename_i he
      rw [List.isEmpty_iff.1 he]; rfl
    · apply filterMap_congr' _
      intro l _
      rw [ownerAt_eq, landedWritersB_eq, owner_writers]

theorem searchFl_eq (st : FState) (n : String) :
    searchFl st (Flat.of st) (Bix.of st) n = answer (Thin.srcOfT st) (.search n) := by
  rw [answer_search]
  unfold searchFl Views.searchPaths Views.searchLines
  simp only [occursF_eq]
  rw [fs_of, files_srcOfT]
  cases hfs : Repo.files (srcH st) with
  | none => rfl
  | some fs =>
    simp only [Option.getD_some]
    congr 2
    exact HeadCk.flatMap_congr' _ (fun x hx => fileHitsFl_eq st n hfs hx)

def usesSr : Req → Bool
  | .forge (.search _) => true
  | _ => false

def readSr (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bx : Bix) : ByteArray :=
  match req, S.st with
  | .forge (.search n), .ok st => sayB rt (encode (searchFl st fl bx n) ++ "\n").toUTF8
  | _, _ => readBl now rt req S fl bx

/-- **`readSr` is the reply `planOn` gives, rendered by `renderB`.** -/
theorem readSr_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bx : Bix)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) (hb : ∀ st, S.st = .ok st → bx = Bix.of st) :
    readSr now rt req S fl bx = renderB rt (planOn now req S).reply := by
  unfold readSr
  split
  · rename_i n st hst
    rw [h st hst, hb st hst, sayB_eq, searchFl_eq]
    simp only [planOn, forgeOn, hst, serveB, serveR, storeFree, Bool.false_eq_true, ite_false,
      Fast.serveSt_eq, ← Thin.answer_srcOfT, say]
  · exact readBl_eq now rt _ S fl bx h hb

end Mochi.Remote.Flat
