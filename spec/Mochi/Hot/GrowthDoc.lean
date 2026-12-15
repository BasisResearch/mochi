import Mochi.Hot.BootFlatGrowth

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast

theorem headCleanGrowth_bool (st : FState) (memo : FlatGrowth) (hm : memo.OK st.env) (p : Path) :
    (headCleanGrowth st memo p).1 = headClean st p := by
  calc
    _ = (headCleanRanks st memo.base p).1 := congrArg Prod.fst (headCleanGrowth_eq st memo hm.caches p)
    _ = (headCleanClasses st memo.base.classes p).1 := congrArg Prod.fst
      (headCleanRanks_eq st memo.base hm.base.caches p)
    _ = (headCleanOrders st memo.base.classes.orders p).1 := congrArg Prod.fst
      (headCleanClasses_eq st memo.base.classes hm.base.classes.graphs p)
    _ = _ := headCleanOrders_eq st memo.base.classes.orders hm.base.classes.orders p

def growthDocIds (st : FState) (memo : FlatGrowth) (p : Path) : Option (List Nat) :=
  (memo.base.ranks[p]?).bind fun r => r.ord.map fun ord =>
    ((FL.liveOf (st.head.get p).asLines ord).map Prod.fst).toList

theorem flatten_ids_of_order {E : Env} {s : FL} {ord : Array Nat}
    (hflat : (FL.flatten E s).isSome = true) (ho : FL.order E s = some ord) :
    FL.flatten E s = some ((FL.liveOf s ord).map Prod.fst).toList := by
  unfold FL.flatten at hflat ⊢
  simp only [ho] at hflat ⊢
  split
  · simp_all
  · split
    · rfl
    · simp_all

theorem growth_rank_saved (E : Env) (s : FL) (order : Option FL.OrdMemo)
    (graph : Option FL.GraphMemo) (ranks : Option FL.RankMemo) (chains : Option FL.GrowthMemo)
    (ht : (FL.cleanCachedGrowth E s order graph ranks chains).1.1.1 = true) :
    (FL.cleanCachedGrowth E s order graph ranks chains).1.2 =
      some (FL.rankRead (FL.ordCached E s.opsRev order).1 s ranks) := by
  unfold FL.cleanCachedGrowth at ht ⊢
  cases hg : FL.graphCached E s graph with
  | none =>
    simp only [hg] at ht ⊢
    split at ht
    · cases ht
    · next hd => simp only [if_neg hd]
  | some g =>
    simp only [hg] at ht ⊢
    split at ht
    · cases ht
    · next hd => simp only [if_neg hd]

theorem headCleanGrowth_rank_current (st : FState) (memo : FlatGrowth)
    (hm : memo.OK st.env) (k : String) (ks : List String)
    (ht : (headCleanGrowth st memo (k::ks)).1 = true) :
    ∃ r, (headCleanGrowth st memo (k::ks)).2.base.ranks[k::ks]? = some r ∧
      r.ord = FL.order st.env (st.head.get (k::ks)).asLines := by
  let s := (st.head.get (k::ks)).asLines
  let ord := FL.ordCached st.env s.opsRev memo.base.classes.orders.lines[k::ks]?
  let rank := FL.rankRead ord.1 s memo.base.ranks[k::ks]?
  have hclean : (FL.cleanCachedGrowth st.env s memo.base.classes.orders.lines[k::ks]?
      memo.base.classes.graphs[k::ks]? memo.base.ranks[k::ks]? memo.growth[k::ks]?).1.1.1 = true := ht
  have saved := growth_rank_saved st.env s _ _ _ _ hclean
  refine ⟨rank,?_,?_⟩
  · change (match (FL.cleanCachedGrowth st.env s memo.base.classes.orders.lines[k::ks]?
        memo.base.classes.graphs[k::ks]? memo.base.ranks[k::ks]? memo.growth[k::ks]?).1.2 with
      | none => memo.base.ranks
      | some r => memo.base.ranks.insert (k::ks) r)[k::ks]? = some rank
    rw [saved]
    simp only [Std.HashMap.getElem?_insert,beq_self_eq_true,ite_true]
    rfl
  · have he := FL.rankRead_eq ord.1 s memo.base.ranks[k::ks]? (rankMaps_lookup_ok hm.base.ranks _)
    exact he.1.trans (FL.orderFromState_eq st.env s _ (FlatOrders.lookup_ok hm.base.classes.orders _))

theorem growthDocIds_current (st : FState) (memo : FlatGrowth) (hm : memo.OK st.env)
    (k : String) (ks : List String) (ht : (headCleanGrowth st memo (k::ks)).1 = true) :
    growthDocIds st (headCleanGrowth st memo (k::ks)).2 (k::ks) =
      FL.flatten st.env (st.head.get (k::ks)).asLines := by
  obtain ⟨r,hr,hord⟩ := headCleanGrowth_rank_current st memo hm k ks ht
  have hflat : (FL.flatten st.env (st.head.get (k::ks)).asLines).isSome = true := by
    have he := headCleanGrowth_bool st memo hm (k::ks)
    rw [ht] at he
    exact he.symm
  unfold growthDocIds
  rw [hr]
  change r.ord.map _ = _
  rw [hord]
  cases ho : FL.order st.env (st.head.get (k::ks)).asLines with
  | none =>
    unfold FL.flatten at hflat
    rw [ho] at hflat
    split at hflat <;> cases hflat
  | some ord =>
    exact (flatten_ids_of_order hflat ho).symm


#print axioms growthDocIds_current
end Mochi.Impl.Agent
