import Mochi.Foot.KeyRead

namespace Mochi.Foot.SearchRead
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote

def lookupFiles (path : List String) (lines : Nat → Option (List (Nat × Bytes))) :
    List (Nat × List String) → Option Search.File
  | [] => none
  | (f,p)::xs =>
    if p == path then
      match lines f with
      | some ls => some (p,ls)
      | none => lookupFiles path lines xs
    else lookupFiles path lines xs

theorem lookupFiles_eq (path lines xs) :
    lookupFiles path lines xs =
      (xs.filterMap fun (f,p) => (lines f).map (p,·)).find? (·.1 == path) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f,p⟩ := x
    cases hl : lines f <;> cases hp : p == path <;>
      simp [lookupFiles,List.find?,hl,hp,ih]

def lookup (v : ReadView) (path : List String) : Option Search.File :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => none
  | some t => lookupFiles path v.lines (liveFiles v.tree t)

theorem lookup_eq (v path) : lookup v path = (readSearchFiles v).find? (·.1 == path) := by
  unfold lookup readSearchFiles
  cases TreeK.flatten ⟨v.tree⟩ <;> simp [lookupFiles_eq]

@[noinline] def blameLines (ix : Search.ProvIx) (ls : List (Nat × Bytes)) : List Action :=
  ls.map fun (x,t) =>
    .out ((s!"{x}  {Search.showWho (ix.who x)} | ").toUTF8.toList ++ t ++ [10])

theorem blameLines_eq (cs : List Search.ChangeRec) (ls : List (Nat × Bytes)) :
    blameLines (Search.ProvIx.build cs) ls = ls.map (fun (x,t) =>
      .out ((s!"{x}  {Search.showWho ((Search.ProvIx.build cs).who x)} | ").toUTF8.toList ++ t ++ [10])) := rfl

def blameResult (cs : List Search.ChangeRec) (f : Option Search.File) (p : String) : List Action :=
  match f with
  | none => [.err s!"no clean file {p} at the head\n"]
  | some (_,ls) => blameLines (Search.ProvIx.build cs) ls

theorem blameResult_eq (src : Search.Source) (st : FState) (p : String) :
    blameResult src.changes (src.files.find? (·.1 == p.splitOn "/")) p =
      Search.answer (Search.Index.build src) st (.blame p) := by
  simp only [Search.answer,Search.Index.blame,Search.Index.build]
  cases h : src.files.find? (·.1 == p.splitOn "/") <;>
    simp [blameResult,blameLines,h,List.map_map,Search.Index.who]

def blame (R : Rd) (p : String) : List Action :=
  blameResult (R.storeOrder.toList.filterMap fun i => (R.obj i).map Search.ChangeRec.ofCObj)
    (lookup (readHead R) (p.splitOn "/")) p

theorem blame_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (p : String) :
    blame R p = Search.answer (Search.Index.build (Search.fastSource st st.headView)) st (.blame p) := by
  rw [blame,lookup_eq]
  change blameResult (readSearch R).changes ((readSearch R).files.find? _) p = _
  rw [blameResult_eq,readSearch_eq hR I]

def acts (R : Rd) (args : List String) : Option (List Action) :=
  match Search.parseQuery args with
  | none => some [.err Search.searchUsage]
  | some (.blame p) => some (blame R p)
  | _ => none

theorem acts_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (args a)
    (ha : acts R args = some a) : a = searchOn args ⟨[],[],.ok st⟩ := by
  unfold acts at ha
  cases hq : Search.parseQuery args with
  | none => simpa [hq,searchOn] using ha.symm
  | some q =>
    cases q <;> simp only [hq] at ha
    all_goals try contradiction
    case blame p =>
      cases ha
      simp only [searchOn,hq,blame_eq hR I]

end Mochi.Foot.SearchRead
