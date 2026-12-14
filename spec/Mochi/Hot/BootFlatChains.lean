import Mochi.Hot.BootFlatRanks
import Mochi.Impl.Fast.LinesChainCache

/-! Carry the internally checked positive chain certificate through flags
replay. Projection retains the complete previous rank/class/order state. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

def ChainMapsOK (chains : Std.HashMap Path FL.ChainMemo) : Prop :=
  ∀ (p : Path) (m : FL.ChainMemo), chains[p]? = some m → m.OK

theorem chainMaps_empty_ok : ChainMapsOK {} := by
  intro p m h; simp at h

theorem chainMaps_lookup_ok {chains : Std.HashMap Path FL.ChainMemo}
    (h : ChainMapsOK chains) (p : Path) : FL.ChainMemoOK chains[p]? := fun m hm => h p m hm

theorem chainMaps_insert_ok {chains : Std.HashMap Path FL.ChainMemo}
    (h : ChainMapsOK chains) (p : Path) (m : FL.ChainMemo) (hm : m.OK) :
    ChainMapsOK (chains.insert p m) := by
  intro q n hn
  simp only [Std.HashMap.getElem?_insert] at hn
  split at hn
  · cases hn; exact hm
  · exact h q n hn

structure FlatChains where
  base : FlatRanks := {}
  chains : Std.HashMap Path FL.ChainMemo := {}

def FlatChains.CachesOK (m : FlatChains) : Prop := m.base.CachesOK ∧ ChainMapsOK m.chains

structure FlatChains.OK (E : Env) (m : FlatChains) : Prop where
  base : m.base.OK E
  chains : ChainMapsOK m.chains

theorem FlatChains.OK.caches {E : Env} {m : FlatChains} (h : m.OK E) : m.CachesOK :=
  ⟨h.base.caches,h.chains⟩

def headCleanChains (st : FState) (memo : FlatChains) : Path → Bool × FlatChains
  | [] =>
    let base0 := memo.base
    let chains0 := memo.chains
    let result := headCleanRanks st base0 []
    (result.1,⟨result.2,chains0⟩)
  | p@(_::_) =>
    let base0 := memo.base
    let chains0 := memo.chains
    let classes0 := base0.classes
    let ranks0 := base0.ranks
    let result := FL.cleanCachedChains st.env (st.head.get p).asLines
      classes0.orders.lines[p]? classes0.graphs[p]? ranks0[p]? chains0[p]?
    let base := finishClasses classes0 p result.1.1
    let ranks := match result.1.2 with | none => ranks0 | some m => ranks0.insert p m
    let chains := match result.2 with | none => chains0 | some m => chains0.insert p m
    (base.1,⟨⟨base.2,ranks⟩,chains⟩)

theorem headCleanChains_eq (st : FState) (memo : FlatChains) (h : memo.CachesOK) (p : Path) :
    ((headCleanChains st memo p).1,(headCleanChains st memo p).2.base) =
      headCleanRanks st memo.base p := by
  cases p with
  | nil => rfl
  | cons k ks =>
    have he := FL.cleanCachedChains_eq st.env (st.head.get (k::ks)).asLines
      memo.base.classes.orders.lines[k::ks]? memo.base.classes.graphs[k::ks]?
      (classGraphs_lookup_ok h.1.1 _) memo.base.ranks[k::ks]? memo.chains[k::ks]?
      (chainMaps_lookup_ok h.2 _)
    simp only [headCleanChains,headCleanRanks,he]
    rfl

theorem headCleanChains_chains (st : FState) (memo : FlatChains) (h : memo.CachesOK)
    (p : Path) : ChainMapsOK (headCleanChains st memo p).2.chains := by
  cases p with
  | nil => exact h.2
  | cons k ks =>
    have good := FL.cleanCachedChains_ok st.env (st.head.get (k::ks)).asLines
      memo.base.classes.orders.lines[k::ks]? memo.base.classes.graphs[k::ks]?
      (classGraphs_lookup_ok h.1.1 _) memo.base.ranks[k::ks]? memo.chains[k::ks]?
      (chainMaps_lookup_ok h.2 _)
    simp only [headCleanChains]
    cases hx : (FL.cleanCachedChains st.env (st.head.get (k::ks)).asLines
      memo.base.classes.orders.lines[k::ks]? memo.base.classes.graphs[k::ks]?
      memo.base.ranks[k::ks]? memo.chains[k::ks]?).2 with
    | none => exact h.2
    | some m => exact chainMaps_insert_ok h.2 _ m (good m hx)

theorem headCleanChains_caches (st : FState) (memo : FlatChains) (h : memo.CachesOK)
    (p : Path) : (headCleanChains st memo p).2.CachesOK := by
  refine ⟨?_,headCleanChains_chains st memo h p⟩
  have he := congrArg Prod.snd (headCleanChains_eq st memo h p)
  dsimp only at he
  rw [he]
  exact headCleanRanks_caches st memo.base h.1 p

theorem headCleanChains_ok (st : FState) (memo : FlatChains) (h : memo.OK st.env)
    (p : Path) : (headCleanChains st memo p).2.OK st.env := by
  refine ⟨?_,headCleanChains_chains st memo h.caches p⟩
  have he := congrArg Prod.snd (headCleanChains_eq st memo h.caches p)
  dsimp only at he
  rw [he]
  exact headCleanRanks_ok st memo.base h.base p

def badKeysChains (st : FState) : List Path → FlatChains → List Path × FlatChains
  | [], memo => ([], memo)
  | p :: ps, memo =>
    let first := headCleanChains st memo p
    let rest := badKeysChains st ps first.2
    (if first.1 then rest.1 else p :: rest.1, rest.2)

theorem badKeysChains_caches (st : FState) : ∀ ps memo, memo.CachesOK →
    (badKeysChains st ps memo).2.CachesOK := by
  intro ps
  induction ps with
  | nil => intro memo h; exact h
  | cons p ps ih =>
    intro memo h
    exact ih _ (headCleanChains_caches st memo h p)

theorem badKeysChains_eq (st : FState) : ∀ ps memo, memo.CachesOK →
    ((badKeysChains st ps memo).1, (badKeysChains st ps memo).2.base) =
      badKeysRanks st ps memo.base := by
  intro ps
  induction ps with
  | nil => intro memo _; rfl
  | cons p ps ih =>
    intro memo h
    have he := headCleanChains_eq st memo h p
    have hb : (headCleanChains st memo p).1 =
        (headCleanRanks st memo.base p).1 := congrArg Prod.fst he
    have ho : (headCleanChains st memo p).2.base =
        (headCleanRanks st memo.base p).2 := congrArg Prod.snd he
    have hr := ih _ (headCleanChains_caches st memo h p)
    rw [ho] at hr
    simp only [badKeysChains, badKeysRanks, ← hb]
    exact congrArg (fun r : List Path × FlatRanks =>
      (if (headCleanChains st memo p).1 then r.1 else p :: r.1, r.2)) hr

def lastRowChains (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatChains) : List Flag × FlatChains :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      let bad := badKeysChains st (keys t) memo
      (flagList (!(if anc then staleHTA st X t else staleHT st X t).isEmpty)
        (!bad.1.isEmpty), bad.2)
    | none => (stepFlags (storeOf st) (mainOf st) k, memo)
  | none => (stepFlags (storeOf st) (mainOf st) k, memo)

theorem lastRowChains_eq (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatChains) (h : memo.CachesOK) :
    ((lastRowChains anc st X k memo).1, (lastRowChains anc st X k memo).2.base) =
      lastRowRanks anc st X k memo.base := by
  cases hc : st.main[k]? with
  | none => simp only [lastRowChains, lastRowRanks, hc]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simp only [lastRowChains, lastRowRanks, hc, ho]
    | some o =>
      simp only [lastRowChains, lastRowRanks, hc, ho]
      have he := badKeysChains_eq st (keys (Forge.Thin.expandT o)) memo h
      exact congrArg (fun r : List Path × FlatRanks =>
        (flagList (!(if anc then staleHTA st X (Forge.Thin.expandT o)
          else staleHT st X (Forge.Thin.expandT o)).isEmpty) (!r.1.isEmpty), r.2)) he

theorem lastRowChains_caches (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatChains) (h : memo.CachesOK) :
    (lastRowChains anc st X k memo).2.CachesOK := by
  cases hc : st.main[k]? with
  | none => simpa only [lastRowChains, hc] using h
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simpa only [lastRowChains, hc, ho] using h
    | some o =>
      simpa only [lastRowChains, hc, ho] using
        badKeysChains_caches st (keys (Forge.Thin.expandT o)) memo h


#print axioms badKeysChains_eq
#print axioms lastRowChains_eq
#print axioms headCleanChains_eq
#print axioms headCleanChains_caches
#print axioms headCleanChains_ok
end Mochi.Impl.Agent

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

def bootChainsStep (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatChains) (r : Record Cli.Hash) :
    Except String (Boot × FlatChains) := do
  let st0 := p.1
  let acc0 := p.2.1
  let rows0 := p.2.2
  let base0 := memo.base
  let chains0 := memo.chains
  let graphs0 := base0.classes.graphs
  let ranks0 := base0.ranks
  let (st, saved) ← bootOrderState cache st0 hs base0.classes.orders r
  let next : FlatChains := ⟨⟨⟨saved,graphs0⟩,ranks0⟩,chains0⟩
  match r with
  | .submit _ => pure ((st,acc0,rows0),next)
  | .land cid =>
    let acc := acc0.catchUp st
    let result := lastRowChains anc st acc.L (st.main.size-1) next
    pure ((st,acc,rows0 ++ (rowOf cid result.1).toArray),result.2)

theorem bootChainsStep_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatChains) (h : memo.CachesOK) (r : Record Cli.Hash) :
    (bootChainsStep anc cache p hs memo r).map (fun q => (q.1,q.2.base)) =
      bootRanksStep anc cache p hs memo.base r := by
  simp only [bootChainsStep,bootRanksStep]
  cases hn : bootOrderState cache p.1 hs memo.base.classes.orders r with
  | error e => rfl
  | ok result =>
    obtain ⟨st,saved⟩ := result
    cases r with
    | submit hash => rfl
    | land cid =>
      simp only [Except.map,bind,Except.bind,pure,Except.pure]
      have he := lastRowChains_eq anc st (p.2.1.catchUp st).L (st.main.size-1)
        (⟨⟨⟨saved,memo.base.classes.graphs⟩,memo.base.ranks⟩,memo.chains⟩ : FlatChains) h
      exact congrArg (fun r : List Flag × FlatRanks =>
        (Except.ok ((st,p.2.1.catchUp st,p.2.2 ++ (rowOf cid r.1).toArray),r.2) :
          Except String (Boot × FlatRanks))) he

theorem bootChainsStep_caches (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatChains) (hm : memo.CachesOK) (r : Record Cli.Hash)
    {q : Boot} {out : FlatChains} (h : bootChainsStep anc cache p hs memo r = .ok (q,out)) :
    out.CachesOK := by
  unfold bootChainsStep at h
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
      have good := lastRowChains_caches anc st (p.2.1.catchUp st).L (st.main.size-1)
        (⟨⟨⟨saved,memo.base.classes.graphs⟩,memo.base.ranks⟩,memo.chains⟩ : FlatChains) hm
      simp only [hn,bind,Except.bind,pure,Except.pure] at h
      cases h
      exact good

theorem bootChainsStep_snapsHave (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    {p : Boot} (hs : p.1.SnapsHave) (memo : FlatChains) (hm : memo.CachesOK) (r : Record Cli.Hash)
    {q : Boot} {out : FlatChains} (h : bootChainsStep anc cache p hs memo r = .ok (q,out)) :
    q.1.SnapsHave := by
  have he := bootChainsStep_eq anc cache p hs memo hm r
  rw [h] at he
  simp only [Except.map] at he
  exact bootRanksStep_snapsHave anc cache (p := p) hs memo.base hm.1 r he.symm

theorem bootChainsStep_ok (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatChains) (hm : memo.OK p.1.env) (r : Record Cli.Hash)
    {q : Boot} {out : FlatChains} (h : bootChainsStep anc cache p hs memo r = .ok (q,out)) :
    out.OK q.1.env := by
  refine ⟨?_,(bootChainsStep_caches anc cache p hs memo hm.caches r h).2⟩
  have he := bootChainsStep_eq anc cache p hs memo hm.caches r
  rw [h] at he
  simp only [Except.map] at he
  exact bootRanksStep_ok anc cache p hs memo.base hm.base r he.symm

def bootChainsGo (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave →
      (memo : FlatChains) → memo.OK p.1.env →
        List (Record Cli.Hash) → Except String Boot
  | [], p, _, _, _, rev => .ok (bootLog p rev.reverse)
  | r :: rs, p, hs, memo, hm, rev =>
    match h : bootChainsStep anc cache (bootLog p []) hs memo r with
    | .error e => .error e
    | .ok (q, out) => bootChainsGo anc cache rs q
        (bootChainsStep_snapsHave anc cache (p := bootLog p []) hs memo hm.caches r h)
        out (bootChainsStep_ok anc cache (bootLog p []) hs memo hm r h) (r :: rev)

theorem bootChainsGo_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatChains) (hm : memo.OK p.1.env) (rev : List (Record Cli.Hash)) :
    bootChainsGo anc cache rs p hs memo hm rev =
      bootRanksGo anc cache rs p hs memo.base hm.base rev := by
  induction rs generalizing p memo rev with
  | nil => rfl
  | cons r rs ih =>
    have he := bootChainsStep_eq anc cache (bootLog p []) hs memo hm.caches r
    simp only [bootChainsGo, bootRanksGo]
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

def bootChainsLinear (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) : Except String Boot :=
  bootChainsGo anc cache rs p hs ⟨⟨⟨memo, {}⟩, {}⟩, {}⟩
    ⟨⟨⟨hm, classGraphs_empty_ok⟩, rankMaps_empty_ok⟩, chainMaps_empty_ok⟩ p.1.log.reverse

theorem bootChainsLinear_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) :
    bootChainsLinear anc cache rs p hs memo hm = bootRanksLinear anc cache rs p hs memo hm := by
  rw [bootChainsLinear, bootChainsGo_eq]
  rfl

def loadRowsChainsB (anc : Bool) (ob lb : ByteArray) :
    Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, endPos) := readFramesB ob 0
  unless endPos == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootChainsLinear anc (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os)
    {} (FlatOrders.empty_ok _)
  pure (st, rows.toList)

theorem loadRowsChainsB_eq (anc : Bool) (ob lb : ByteArray) :
    loadRowsChainsB anc ob lb = loadRowsRanksB anc ob lb := by
  simp only [loadRowsChainsB, loadRowsRanksB, bootChainsLinear_eq]
  rfl

def loadRowsChainsSharedB := loadRowsChainsB false
def loadRowsChainsAncB := loadRowsChainsB true

@[csimp] theorem loadRowsRanksSharedB_eq_chains :
    @loadRowsRanksSharedB = @loadRowsChainsSharedB := by
  funext ob lb
  exact (loadRowsChainsB_eq false ob lb).symm

@[csimp] theorem loadRowsRanksAncB_eq_chains :
    @loadRowsRanksAncB = @loadRowsChainsAncB := by
  funext ob lb
  exact (loadRowsChainsB_eq true ob lb).symm

#print axioms bootChainsGo_eq
#print axioms bootChainsLinear_eq
#print axioms loadRowsChainsB_eq
#print axioms bootChainsStep_eq
#print axioms bootChainsStep_ok
#print axioms loadRowsRanksSharedB_eq_chains
#print axioms loadRowsRanksAncB_eq_chains
end Mochi.Impl.Agent
