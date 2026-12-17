import Mochi.Foot.LocalRefreshPair
import Mochi.Foot.SelectedColdRows
namespace Mochi.Foot.LocalResolveProjection
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

def project (ids : List String) (rows : List (ChangeId × List Flag)) : List (ChangeId × List Flag) :=
  rows.filter fun x => ids.contains s!"L{x.1}"

theorem changes_eq (ids : List String) (S : List (Change R)) (rows : List (ChangeId × List Flag)) :
    LocalResolveSparse.changes ids S (project ids rows) = LocalResolveSparse.changes ids S rows := by
  unfold LocalResolveSparse.changes project
  rw [LocalResolveSparse.filterMap_guard]
  congr 1
  funext x
  obtain ⟨i,fs⟩ := x
  cases h : ids.contains s!"L{i}" <;> simp only [h,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]

theorem prepare_eq (ids : List String) (S : List (Change R)) (rows : List (ChangeId × List Flag)) :
    LocalResolveSparse.prepare ids S (project ids rows) = LocalResolveSparse.prepare ids S rows := by
  simp only [LocalResolveSparse.prepare,changes_eq]

theorem items_eq (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) :
    LocalResolveSparse.items ids R (project ids rows) = LocalResolveSparse.items ids R rows := by
  unfold LocalResolveSparse.items
  simp only [prepare_eq]
  unfold project
  simp only [List.filter_filter,Bool.and_self]

theorem project_append (ids : List String) (rows more : List (ChangeId × List Flag)) :
    project ids (project ids rows ++ more) = project ids (rows ++ more) := by
  simp only [project,List.filter_append,List.filter_filter,Bool.and_self]

theorem extra_append (R rows more now ws ids c r) :
    LocalResolveSparse.extra R (project ids rows ++ more) now ws ids c r =
      LocalResolveSparse.extra R (rows ++ more) now ws ids c r := by
  unfold LocalResolveSparse.extra
  rw [←items_eq ids R (project ids rows ++ more),project_append,items_eq]

theorem callback_eq (R rows inp files json ws ids gr fc un mg) :
    LocalResolveSparse.callback R (project ids rows) inp files json ws ids gr fc un mg =
      LocalResolveSparse.callback R rows inp files json ws ids gr fc un mg := by
  unfold LocalResolveSparse.callback
  funext A c r
  have he : LocalResolveSparse.extra A (project ids rows ++ rowOf R.nextChange r.flags) inp.now ws ids =
      LocalResolveSparse.extra A (rows ++ rowOf R.nextChange r.flags) inp.now ws ids := by
    funext c' r'
    exact extra_append A rows (rowOf R.nextChange r.flags) inp.now ws ids c' r'
  rw [he]

theorem actsWith_eq (getTab cache N rows inp files ids ws it rd json) :
    LocalResolveFlat.actsWith getTab cache N (project ids rows) inp files ids ws it rd json =
      LocalResolveFlat.actsWith getTab cache N rows inp files ids ws it rd json := by
  unfold LocalResolveFlat.actsWith
  simp only [items_eq,callback_eq]

theorem acts_eq (cache N rows inp files ids ws it rd json) :
    LocalResolveFlat.acts cache N (project ids rows) inp files ids ws it rd json =
      LocalResolveFlat.acts cache N rows inp files ids ws it rd json := by
  unfold LocalResolveFlat.acts
  exact actsWith_eq _ _ _ _ _ _ _ _ _ _ _

#print axioms items_eq
#print axioms callback_eq
#print axioms acts_eq
end Mochi.Foot.LocalResolveProjection
