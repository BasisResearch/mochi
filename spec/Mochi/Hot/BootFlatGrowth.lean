import Mochi.Hot.BootFlatChains
import Mochi.Impl.Fast.LinesChainGrowth

/-! Carry a positive chain certificate through checked dead-edge growth.
A hit reads the appended delta rather than the historical live ranks.
Projection retains the complete previous rank/class/order state. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

def GrowthMapsOK (growth : Std.HashMap Path FL.GrowthMemo) : Prop :=
  ∀ (p : Path) (m : FL.GrowthMemo), growth[p]? = some m → m.OK

theorem growthMaps_empty_ok : GrowthMapsOK {} := by
  intro p m h; simp at h

theorem growthMaps_lookup_ok {growth : Std.HashMap Path FL.GrowthMemo}
    (h : GrowthMapsOK growth) (p : Path) : FL.GrowthMemoOK growth[p]? := fun m hm => h p m hm

theorem growthMaps_insert_ok {growth : Std.HashMap Path FL.GrowthMemo}
    (h : GrowthMapsOK growth) (p : Path) (m : FL.GrowthMemo) (hm : m.OK) :
    GrowthMapsOK (growth.insert p m) := by
  intro q n hn
  simp only [Std.HashMap.getElem?_insert] at hn
  split at hn
  · cases hn; exact hm
  · exact h q n hn

structure FlatGrowth where
  base : FlatRanks := {}
  growth : Std.HashMap Path FL.GrowthMemo := {}

def FlatGrowth.CachesOK (m : FlatGrowth) : Prop := m.base.CachesOK ∧ GrowthMapsOK m.growth

structure FlatGrowth.OK (E : Env) (m : FlatGrowth) : Prop where
  base : m.base.OK E
  growth : GrowthMapsOK m.growth

theorem FlatGrowth.OK.caches {E : Env} {m : FlatGrowth} (h : m.OK E) : m.CachesOK :=
  ⟨h.base.caches,h.growth⟩

def headCleanGrowth (st : FState) (memo : FlatGrowth) : Path → Bool × FlatGrowth
  | [] =>
    let base0 := memo.base
    let growth0 := memo.growth
    let result := headCleanRanks st base0 []
    (result.1,⟨result.2,growth0⟩)
  | p@(_::_) =>
    let base0 := memo.base
    let growth0 := memo.growth
    let classes0 := base0.classes
    let ranks0 := base0.ranks
    let result := FL.cleanCachedGrowth st.env (st.head.get p).asLines
      classes0.orders.lines[p]? classes0.graphs[p]? ranks0[p]? growth0[p]?
    let base := finishClasses classes0 p result.1.1
    let ranks := match result.1.2 with | none => ranks0 | some m => ranks0.insert p m
    let growth := match result.2 with | none => growth0 | some m => growth0.insert p m
    (base.1,⟨⟨base.2,ranks⟩,growth⟩)

theorem headCleanGrowth_eq (st : FState) (memo : FlatGrowth) (h : memo.CachesOK) (p : Path) :
    ((headCleanGrowth st memo p).1,(headCleanGrowth st memo p).2.base) =
      headCleanRanks st memo.base p := by
  cases p with
  | nil => rfl
  | cons k ks =>
    have he := FL.cleanCachedGrowth_eq st.env (st.head.get (k::ks)).asLines
      memo.base.classes.orders.lines[k::ks]? memo.base.classes.graphs[k::ks]?
      (classGraphs_lookup_ok h.1.1 _) memo.base.ranks[k::ks]? memo.growth[k::ks]?
      (growthMaps_lookup_ok h.2 _)
    simp only [headCleanGrowth,headCleanRanks,he]
    rfl

theorem headCleanGrowth_growth (st : FState) (memo : FlatGrowth) (h : memo.CachesOK)
    (p : Path) : GrowthMapsOK (headCleanGrowth st memo p).2.growth := by
  cases p with
  | nil => exact h.2
  | cons k ks =>
    have good := FL.cleanCachedGrowth_ok st.env (st.head.get (k::ks)).asLines
      memo.base.classes.orders.lines[k::ks]? memo.base.classes.graphs[k::ks]?
      (classGraphs_lookup_ok h.1.1 _) memo.base.ranks[k::ks]? memo.growth[k::ks]?
      (growthMaps_lookup_ok h.2 _)
    simp only [headCleanGrowth]
    cases hx : (FL.cleanCachedGrowth st.env (st.head.get (k::ks)).asLines
      memo.base.classes.orders.lines[k::ks]? memo.base.classes.graphs[k::ks]?
      memo.base.ranks[k::ks]? memo.growth[k::ks]?).2 with
    | none => exact h.2
    | some m => exact growthMaps_insert_ok h.2 _ m (good m hx)

theorem headCleanGrowth_caches (st : FState) (memo : FlatGrowth) (h : memo.CachesOK)
    (p : Path) : (headCleanGrowth st memo p).2.CachesOK := by
  refine ⟨?_,headCleanGrowth_growth st memo h p⟩
  have he := congrArg Prod.snd (headCleanGrowth_eq st memo h p)
  dsimp only at he
  rw [he]
  exact headCleanRanks_caches st memo.base h.1 p

theorem headCleanGrowth_ok (st : FState) (memo : FlatGrowth) (h : memo.OK st.env)
    (p : Path) : (headCleanGrowth st memo p).2.OK st.env := by
  refine ⟨?_,headCleanGrowth_growth st memo h.caches p⟩
  have he := congrArg Prod.snd (headCleanGrowth_eq st memo h.caches p)
  dsimp only at he
  rw [he]
  exact headCleanRanks_ok st memo.base h.base p

def badKeysGrowth (st : FState) : List Path → FlatGrowth → List Path × FlatGrowth
  | [], memo => ([], memo)
  | p :: ps, memo =>
    let first := headCleanGrowth st memo p
    let rest := badKeysGrowth st ps first.2
    (if first.1 then rest.1 else p :: rest.1, rest.2)

theorem badKeysGrowth_caches (st : FState) : ∀ ps memo, memo.CachesOK →
    (badKeysGrowth st ps memo).2.CachesOK := by
  intro ps
  induction ps with
  | nil => intro memo h; exact h
  | cons p ps ih =>
    intro memo h
    exact ih _ (headCleanGrowth_caches st memo h p)

theorem badKeysGrowth_eq (st : FState) : ∀ ps memo, memo.CachesOK →
    ((badKeysGrowth st ps memo).1, (badKeysGrowth st ps memo).2.base) =
      badKeysRanks st ps memo.base := by
  intro ps
  induction ps with
  | nil => intro memo _; rfl
  | cons p ps ih =>
    intro memo h
    have he := headCleanGrowth_eq st memo h p
    have hb : (headCleanGrowth st memo p).1 =
        (headCleanRanks st memo.base p).1 := congrArg Prod.fst he
    have ho : (headCleanGrowth st memo p).2.base =
        (headCleanRanks st memo.base p).2 := congrArg Prod.snd he
    have hr := ih _ (headCleanGrowth_caches st memo h p)
    rw [ho] at hr
    simp only [badKeysGrowth, badKeysRanks, ← hb]
    exact congrArg (fun r : List Path × FlatRanks =>
      (if (headCleanGrowth st memo p).1 then r.1 else p :: r.1, r.2)) hr

def lastRowGrowth (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatGrowth) : List Flag × FlatGrowth :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      let bad := badKeysGrowth st (keys t) memo
      (flagList (!(if anc then staleHTA st X t else staleHT st X t).isEmpty)
        (!bad.1.isEmpty), bad.2)
    | none => (stepFlags (storeOf st) (mainOf st) k, memo)
  | none => (stepFlags (storeOf st) (mainOf st) k, memo)

theorem lastRowGrowth_eq (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatGrowth) (h : memo.CachesOK) :
    ((lastRowGrowth anc st X k memo).1, (lastRowGrowth anc st X k memo).2.base) =
      lastRowRanks anc st X k memo.base := by
  cases hc : st.main[k]? with
  | none => simp only [lastRowGrowth, lastRowRanks, hc]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simp only [lastRowGrowth, lastRowRanks, hc, ho]
    | some o =>
      simp only [lastRowGrowth, lastRowRanks, hc, ho]
      have he := badKeysGrowth_eq st (keys (Forge.Thin.expandT o)) memo h
      exact congrArg (fun r : List Path × FlatRanks =>
        (flagList (!(if anc then staleHTA st X (Forge.Thin.expandT o)
          else staleHT st X (Forge.Thin.expandT o)).isEmpty) (!r.1.isEmpty), r.2)) he

theorem lastRowGrowth_caches (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatGrowth) (h : memo.CachesOK) :
    (lastRowGrowth anc st X k memo).2.CachesOK := by
  cases hc : st.main[k]? with
  | none => simpa only [lastRowGrowth, hc] using h
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simpa only [lastRowGrowth, hc, ho] using h
    | some o =>
      simpa only [lastRowGrowth, hc, ho] using
        badKeysGrowth_caches st (keys (Forge.Thin.expandT o)) memo h


#print axioms badKeysGrowth_eq
#print axioms lastRowGrowth_eq
#print axioms headCleanGrowth_eq
#print axioms headCleanGrowth_caches
#print axioms headCleanGrowth_ok
end Mochi.Impl.Agent

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

def bootGrowthStep (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatGrowth) (r : Record Cli.Hash) :
    Except String (Boot × FlatGrowth) := do
  let st0 := p.1
  let acc0 := p.2.1
  let rows0 := p.2.2
  let base0 := memo.base
  let growth0 := memo.growth
  let graphs0 := base0.classes.graphs
  let ranks0 := base0.ranks
  let (st, saved) ← bootOrderState cache st0 hs base0.classes.orders r
  let next : FlatGrowth := ⟨⟨⟨saved,graphs0⟩,ranks0⟩,growth0⟩
  match r with
  | .submit _ => pure ((st,acc0,rows0),next)
  | .land cid =>
    let acc := acc0.catchUp st
    let result := lastRowGrowth anc st acc.L (st.main.size-1) next
    pure ((st,acc,rows0 ++ (rowOf cid result.1).toArray),result.2)

theorem bootGrowthStep_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatGrowth) (h : memo.CachesOK) (r : Record Cli.Hash) :
    (bootGrowthStep anc cache p hs memo r).map (fun q => (q.1,q.2.base)) =
      bootRanksStep anc cache p hs memo.base r := by
  simp only [bootGrowthStep,bootRanksStep]
  cases hn : bootOrderState cache p.1 hs memo.base.classes.orders r with
  | error e => rfl
  | ok result =>
    obtain ⟨st,saved⟩ := result
    cases r with
    | submit hash => rfl
    | land cid =>
      simp only [Except.map,bind,Except.bind,pure,Except.pure]
      have he := lastRowGrowth_eq anc st (p.2.1.catchUp st).L (st.main.size-1)
        (⟨⟨⟨saved,memo.base.classes.graphs⟩,memo.base.ranks⟩,memo.growth⟩ : FlatGrowth) h
      exact congrArg (fun r : List Flag × FlatRanks =>
        (Except.ok ((st,p.2.1.catchUp st,p.2.2 ++ (rowOf cid r.1).toArray),r.2) :
          Except String (Boot × FlatRanks))) he

theorem bootGrowthStep_caches (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatGrowth) (hm : memo.CachesOK) (r : Record Cli.Hash)
    {q : Boot} {out : FlatGrowth} (h : bootGrowthStep anc cache p hs memo r = .ok (q,out)) :
    out.CachesOK := by
  unfold bootGrowthStep at h
  cases hn : bootOrderState cache p.1 hs memo.base.classes.orders r with
  | error e => simp [hn,bind,Except.bind] at h
  | ok result =>
    obtain ⟨st,saved⟩ := result
    cases r with
    | submit hash =>
      simp only [hn,bind,Except.bind,pure,Except.pure] at h
      cases h
      exact hm
    | land cid =>
      have good := lastRowGrowth_caches anc st (p.2.1.catchUp st).L (st.main.size-1)
        (⟨⟨⟨saved,memo.base.classes.graphs⟩,memo.base.ranks⟩,memo.growth⟩ : FlatGrowth) hm
      simp only [hn,bind,Except.bind,pure,Except.pure] at h
      cases h
      exact good

theorem bootGrowthStep_snapsHave (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    {p : Boot} (hs : p.1.SnapsHave) (memo : FlatGrowth) (hm : memo.CachesOK) (r : Record Cli.Hash)
    {q : Boot} {out : FlatGrowth} (h : bootGrowthStep anc cache p hs memo r = .ok (q,out)) :
    q.1.SnapsHave := by
  have he := bootGrowthStep_eq anc cache p hs memo hm r
  rw [h] at he
  simp only [Except.map] at he
  exact bootRanksStep_snapsHave anc cache (p := p) hs memo.base hm.1 r he.symm

theorem bootGrowthStep_ok (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatGrowth) (hm : memo.OK p.1.env) (r : Record Cli.Hash)
    {q : Boot} {out : FlatGrowth} (h : bootGrowthStep anc cache p hs memo r = .ok (q,out)) :
    out.OK q.1.env := by
  refine ⟨?_,(bootGrowthStep_caches anc cache p hs memo hm.caches r h).2⟩
  have he := bootGrowthStep_eq anc cache p hs memo hm.caches r
  rw [h] at he
  simp only [Except.map] at he
  exact bootRanksStep_ok anc cache p hs memo.base hm.base r he.symm

def bootGrowthGo (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave →
      (memo : FlatGrowth) → memo.OK p.1.env →
        List (Record Cli.Hash) → Except String Boot
  | [], p, _, _, _, rev => .ok (bootLog p rev.reverse)
  | r :: rs, p, hs, memo, hm, rev =>
    match h : bootGrowthStep anc cache (bootLog p []) hs memo r with
    | .error e => .error e
    | .ok (q, out) => bootGrowthGo anc cache rs q
        (bootGrowthStep_snapsHave anc cache (p := bootLog p []) hs memo hm.caches r h)
        out (bootGrowthStep_ok anc cache (bootLog p []) hs memo hm r h) (r :: rev)

theorem bootGrowthGo_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatGrowth) (hm : memo.OK p.1.env) (rev : List (Record Cli.Hash)) :
    bootGrowthGo anc cache rs p hs memo hm rev =
      bootRanksGo anc cache rs p hs memo.base hm.base rev := by
  induction rs generalizing p memo rev with
  | nil => rfl
  | cons r rs ih =>
    have he := bootGrowthStep_eq anc cache (bootLog p []) hs memo hm.caches r
    simp only [bootGrowthGo, bootRanksGo]
    split
    · next e hn =>
      rw [hn] at he
      simp only [Except.map] at he
      split
      · next err hb => rw [hb] at he; cases he; rfl
      · next q saved hb => rw [hb] at he; cases he
    · next q out hn =>
      rw [hn] at he
      simp only [Except.map] at he
      split
      · next err hb => rw [hb] at he; cases he
      · next old saved hb =>
        rw [hb] at he
        cases he
        exact ih q _ out _ (r :: rev)

def bootGrowthLinear (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) : Except String Boot :=
  bootGrowthGo anc cache rs p hs ⟨⟨⟨memo, {}⟩, {}⟩, {}⟩
    ⟨⟨⟨hm, classGraphs_empty_ok⟩, rankMaps_empty_ok⟩, growthMaps_empty_ok⟩ p.1.log.reverse

theorem bootGrowthLinear_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) :
    bootGrowthLinear anc cache rs p hs memo hm = bootRanksLinear anc cache rs p hs memo hm := by
  rw [bootGrowthLinear, bootGrowthGo_eq]
  rfl

def loadRowsGrowthB (anc : Bool) (ob lb : ByteArray) :
    Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, endPos) := readFramesB ob 0
  unless endPos == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootGrowthLinear anc (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os)
    {} (FlatOrders.empty_ok _)
  pure (st, rows.toList)

theorem loadRowsGrowthB_eq (anc : Bool) (ob lb : ByteArray) :
    loadRowsGrowthB anc ob lb = loadRowsRanksB anc ob lb := by
  simp only [loadRowsGrowthB, loadRowsRanksB, bootGrowthLinear_eq]
  rfl

def loadRowsGrowthSharedB := loadRowsGrowthB false
def loadRowsGrowthAncB := loadRowsGrowthB true

@[csimp] theorem loadRowsChainsSharedB_eq_growth :
    @loadRowsChainsSharedB = @loadRowsGrowthSharedB := by
  funext ob lb
  exact (loadRowsChainsB_eq false ob lb).trans (loadRowsGrowthB_eq false ob lb).symm

@[csimp] theorem loadRowsChainsAncB_eq_growth :
    @loadRowsChainsAncB = @loadRowsGrowthAncB := by
  funext ob lb
  exact (loadRowsChainsB_eq true ob lb).trans (loadRowsGrowthB_eq true ob lb).symm


#print axioms bootGrowthGo_eq
#print axioms bootGrowthLinear_eq
#print axioms loadRowsGrowthB_eq
#print axioms bootGrowthStep_eq
#print axioms bootGrowthStep_ok
#print axioms loadRowsChainsSharedB_eq_growth
#print axioms loadRowsChainsAncB_eq_growth

theorem loadRowsGrowthB_shared_eq (ob lb : ByteArray) :
    loadRowsGrowthB false ob lb = loadRowsSharedB ob lb :=
  (loadRowsGrowthB_eq false ob lb).trans ((loadRowsRanksB_eq false ob lb).trans
    ((loadRowsClassesB_eq false ob lb).trans (loadRowsOrdersB_shared_eq ob lb)))

theorem loadRowsGrowthB_anc_eq (ob lb : ByteArray) :
    loadRowsGrowthB true ob lb = loadRowsAncB ob lb :=
  (loadRowsGrowthB_eq true ob lb).trans ((loadRowsRanksB_eq true ob lb).trans
    ((loadRowsClassesB_eq true ob lb).trans (loadRowsOrdersB_anc_eq ob lb)))

/-! Bind the actual daemon entry points directly. A chain of substitutions
does not ensure that a caller compiled in an earlier module reaches its
last member. These equations preserve the original entry points on all bytes.
-/
@[csimp] theorem loadRowsSharedB_eq_growth_direct :
    @loadRowsSharedB = @loadRowsGrowthSharedB := by
  funext ob lb
  exact (loadRowsGrowthB_shared_eq ob lb).symm

@[csimp] theorem loadRowsTreeB_eq_growth_direct :
    @loadRowsTreeB = @loadRowsGrowthSharedB := by
  funext ob lb
  exact (loadRowsTreeB_eq ob lb).trans (loadRowsGrowthB_shared_eq ob lb).symm

@[csimp] theorem loadRowsAncB_eq_growth_direct :
    @loadRowsAncB = @loadRowsGrowthAncB := by
  funext ob lb
  exact (loadRowsGrowthB_anc_eq ob lb).symm

#print axioms loadRowsGrowthB_shared_eq
#print axioms loadRowsGrowthB_anc_eq
#print axioms loadRowsSharedB_eq_growth_direct
#print axioms loadRowsTreeB_eq_growth_direct
#print axioms loadRowsAncB_eq_growth_direct
end Mochi.Impl.Agent
