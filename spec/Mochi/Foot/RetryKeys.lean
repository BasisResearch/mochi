import Mochi.Foot.KeyPrefix
import Mochi.Foot.RetryRead
import Mochi.Foot.PreviewRead

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem KeyCache.read_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) :
    readKeysCache R.obj cache = fun i => (R.obj i).map changeKeys := by
  funext i
  unfold readKeysCache
  cases hc : cache.entries[i]? with
  | none => rfl
  | some m =>
    obtain ⟨o,ho,hm⟩ := h i m hc
    simp only [ho,Option.map_some,hm,Option.or_self]

def KeyCache.add (cache : KeyCache) (o : CObj) : KeyCache :=
  ⟨cache.entries.insert o.id (changeKeys o)⟩

theorem KeyCache.add_result_valid (cache : KeyCache) (R : Rd) (h : cache.Valid R) (o : CObj) :
    (cache.add o).Valid (PreviewRd.result R o) := by
  intro c m hc
  simp only [KeyCache.add,Std.HashMap.getElem?_insert] at hc
  split at hc
  · next he =>
    have he' : o.id = c := by simpa using he
    cases hc
    refine ⟨o,?_,rfl⟩
    simp only [PreviewRd.result,LandState.afterLand,LandState.objAfter,he',beq_self_eq_true,ite_true]
  · next he =>
    obtain ⟨a,ha,hm⟩ := h c m hc
    refine ⟨a,?_,hm⟩
    simp only [PreviewRd.result,LandState.afterLand,LandState.objAfter]
    have he' : (o.id == c) = false := by simpa using he
    simp only [he',Bool.false_eq_true,ite_false]
    exact ha

namespace RetryRd
def goKeys (get : Nat → Option ChangeKeys) (R : Rd) (ag it : String) (b : Base) (W : WorkspaceB) :
    List ChangeId → Option (Option ChangeId)
  | [] => some none
  | i::ids =>
    match get i with
    | none => goKeys get R ag it b W ids
    | some m =>
      if m.info.agent == ag && m.info.intent == it && m.deps == baseDeps b then
        match viewFilesRd R (R.snap i) with
        | none => goKeys get R ag it b W ids
        | some F =>
          if eqWB F W then some (some i)
          else if p4ShapeB F W then none
          else goKeys get R ag it b W ids
      else goKeys get R ag it b W ids

theorem goKeys_eq (R ag it b W ids) :
    goKeys (fun i => (R.obj i).map changeKeys) R ag it b W ids = go R ag it b W ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [goKeys,go]
    cases ho : R.obj i <;> simp only [Option.map_none,Option.map_some,ih,changeKeys,candidate] <;> rfl

def findKeys (cache : KeyCache) (R : Rd) (ag it : String) (b : Base) (files : WorkspaceB) :
    Option (Option ChangeId) :=
  goKeys (readKeysCache R.obj cache) R ag it b (mkWorkspaceB files) R.main.toList

theorem findKeys_eq (cache R) (h : cache.Valid R) (ag it b files) :
    findKeys cache R ag it b files = find R ag it b files := by
  rw [findKeys,KeyCache.read_eq cache R h,goKeys_eq]
  rfl
end RetryRd
#print axioms RetryRd.findKeys_eq
end Mochi.Foot
