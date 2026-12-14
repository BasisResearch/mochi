import Mochi.Hot.BootFlatClasses
import Mochi.Impl.Fast.LinesRankCache

/-! Carry checked rank memos through the historical flags replay. Projecting
away the new memos returns the entire prior classifier replay, on all bytes
and error paths. The existing serial and classifier invariants are retained. -/

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

def RankMapsOK (ranks : Std.HashMap Path FL.RankMemo) : Prop :=
  ∀ (p : Path) (m : FL.RankMemo), ranks[p]? = some m → m.OK

theorem rankMaps_empty_ok : RankMapsOK {} := by
  intro p m h; simp at h

theorem rankMaps_lookup_ok {ranks : Std.HashMap Path FL.RankMemo}
    (h : RankMapsOK ranks) (p : Path) : FL.RankMemoOK ranks[p]? := fun m hm => h p m hm

theorem rankMaps_insert_ok {ranks : Std.HashMap Path FL.RankMemo}
    (h : RankMapsOK ranks) (p : Path) (m : FL.RankMemo) (hm : m.OK) :
    RankMapsOK (ranks.insert p m) := by
  intro q n hn
  simp only [Std.HashMap.getElem?_insert] at hn
  split at hn
  · cases hn; exact hm
  · exact h q n hn

structure FlatRanks where
  classes : FlatClasses := {}
  ranks : Std.HashMap Path FL.RankMemo := {}

def FlatRanks.CachesOK (m : FlatRanks) : Prop :=
  ClassGraphsOK m.classes.graphs ∧ RankMapsOK m.ranks

structure FlatRanks.OK (E : Env) (m : FlatRanks) : Prop where
  classes : m.classes.OK E
  ranks : RankMapsOK m.ranks

theorem FlatRanks.OK.caches {E : Env} {m : FlatRanks} (h : m.OK E) : m.CachesOK :=
  ⟨h.classes.graphs,h.ranks⟩

def finishClasses (memo : FlatClasses) (p : Path)
    (result : Bool × Option FL.OrdMemo × Option FL.GraphMemo) : Bool × FlatClasses :=
  let orders0 := memo.orders
  let graphs0 := memo.graphs
  let orders := match result.2.1 with
    | none => orders0
    | some m => {orders0 with lines := orders0.lines.insert p m}
  let graphs := match result.2.2 with
    | none => graphs0
    | some g => graphs0.insert p g
  (result.1,⟨orders,graphs⟩)

theorem finishClasses_head (st : FState) (memo : FlatClasses) (k : String) (ks : Path) :
    finishClasses memo (k::ks) (FL.cleanCached2 st.env (st.head.get (k::ks)).asLines
      memo.orders.lines[k::ks]? memo.graphs[k::ks]?) = headCleanClasses st memo (k::ks) := rfl

def headCleanRanks (st : FState) (memo : FlatRanks) : Path → Bool × FlatRanks
  | [] =>
    let classes0 := memo.classes
    let ranks0 := memo.ranks
    let result := headCleanClasses st classes0 []
    (result.1,⟨result.2,ranks0⟩)
  | p@(_::_) =>
    let classes0 := memo.classes
    let ranks0 := memo.ranks
    let result := FL.cleanCachedRanks st.env (st.head.get p).asLines
      classes0.orders.lines[p]? classes0.graphs[p]? ranks0[p]?
    let base := finishClasses classes0 p result.1
    let ranks := match result.2 with
      | none => ranks0
      | some m => ranks0.insert p m
    (base.1,⟨base.2,ranks⟩)

theorem headCleanRanks_eq (st : FState) (memo : FlatRanks) (h : memo.CachesOK) (p : Path) :
    ((headCleanRanks st memo p).1,(headCleanRanks st memo p).2.classes) =
      headCleanClasses st memo.classes p := by
  cases p with
  | nil => rfl
  | cons k ks =>
    have he := FL.cleanCachedRanks_eq st.env (st.head.get (k::ks)).asLines
      memo.classes.orders.lines[k::ks]? memo.classes.graphs[k::ks]?
      (classGraphs_lookup_ok h.1 _) memo.ranks[k::ks]? (rankMaps_lookup_ok h.2 _)
    change finishClasses memo.classes (k::ks)
      (FL.cleanCachedRanks st.env (st.head.get (k::ks)).asLines
        memo.classes.orders.lines[k::ks]? memo.classes.graphs[k::ks]? memo.ranks[k::ks]?).1 = _
    rw [he]
    rfl

theorem headCleanRanks_ranks (st : FState) (memo : FlatRanks) (h : RankMapsOK memo.ranks)
    (p : Path) : RankMapsOK (headCleanRanks st memo p).2.ranks := by
  cases p with
  | nil => exact h
  | cons k ks =>
    have good := FL.cleanCachedRanks_ok st.env (st.head.get (k::ks)).asLines
      memo.classes.orders.lines[k::ks]? memo.classes.graphs[k::ks]? memo.ranks[k::ks]?
      (rankMaps_lookup_ok h _)
    simp only [headCleanRanks]
    cases hx : (FL.cleanCachedRanks st.env (st.head.get (k::ks)).asLines
      memo.classes.orders.lines[k::ks]? memo.classes.graphs[k::ks]? memo.ranks[k::ks]?).2 with
    | none => exact h
    | some m => exact rankMaps_insert_ok h _ m (good m hx)

theorem headCleanRanks_caches (st : FState) (memo : FlatRanks) (h : memo.CachesOK)
    (p : Path) : (headCleanRanks st memo p).2.CachesOK := by
  refine ⟨?_,headCleanRanks_ranks st memo h.2 p⟩
  have he := congrArg Prod.snd (headCleanRanks_eq st memo h p)
  dsimp only at he
  rw [he]
  exact headCleanClasses_graphs st memo.classes h.1 p

theorem headCleanRanks_ok (st : FState) (memo : FlatRanks) (h : memo.OK st.env)
    (p : Path) : (headCleanRanks st memo p).2.OK st.env := by
  refine ⟨?_,headCleanRanks_ranks st memo h.ranks p⟩
  have he := congrArg Prod.snd (headCleanRanks_eq st memo h.caches p)
  dsimp only at he
  rw [he]
  exact headCleanClasses_ok st memo.classes h.classes p

def badKeysRanks (st : FState) : List Path → FlatRanks → List Path × FlatRanks
  | [], memo => ([], memo)
  | p :: ps, memo =>
    let first := headCleanRanks st memo p
    let rest := badKeysRanks st ps first.2
    (if first.1 then rest.1 else p :: rest.1, rest.2)

theorem badKeysRanks_caches (st : FState) : ∀ ps memo, memo.CachesOK →
    (badKeysRanks st ps memo).2.CachesOK := by
  intro ps
  induction ps with
  | nil => intro memo h; exact h
  | cons p ps ih =>
    intro memo h
    exact ih _ (headCleanRanks_caches st memo h p)

theorem badKeysRanks_eq (st : FState) : ∀ ps memo, memo.CachesOK →
    ((badKeysRanks st ps memo).1, (badKeysRanks st ps memo).2.classes) =
      badKeysClasses st ps memo.classes := by
  intro ps
  induction ps with
  | nil => intro memo _; rfl
  | cons p ps ih =>
    intro memo h
    have he := headCleanRanks_eq st memo h p
    have hb : (headCleanRanks st memo p).1 =
        (headCleanClasses st memo.classes p).1 := congrArg Prod.fst he
    have ho : (headCleanRanks st memo p).2.classes =
        (headCleanClasses st memo.classes p).2 := congrArg Prod.snd he
    have hr := ih _ (headCleanRanks_caches st memo h p)
    rw [ho] at hr
    simp only [badKeysRanks, badKeysClasses, ← hb]
    exact congrArg (fun r : List Path × FlatClasses =>
      (if (headCleanRanks st memo p).1 then r.1 else p :: r.1, r.2)) hr

def lastRowRanks (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatRanks) : List Flag × FlatRanks :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      let bad := badKeysRanks st (keys t) memo
      (flagList (!(if anc then staleHTA st X t else staleHT st X t).isEmpty)
        (!bad.1.isEmpty), bad.2)
    | none => (stepFlags (storeOf st) (mainOf st) k, memo)
  | none => (stepFlags (storeOf st) (mainOf st) k, memo)

theorem lastRowRanks_eq (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatRanks) (h : memo.CachesOK) :
    ((lastRowRanks anc st X k memo).1, (lastRowRanks anc st X k memo).2.classes) =
      lastRowClasses anc st X k memo.classes := by
  cases hc : st.main[k]? with
  | none => simp only [lastRowRanks, lastRowClasses, hc]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simp only [lastRowRanks, lastRowClasses, hc, ho]
    | some o =>
      simp only [lastRowRanks, lastRowClasses, hc, ho]
      have he := badKeysRanks_eq st (keys (Forge.Thin.expandT o)) memo h
      exact congrArg (fun r : List Path × FlatClasses =>
        (flagList (!(if anc then staleHTA st X (Forge.Thin.expandT o)
          else staleHT st X (Forge.Thin.expandT o)).isEmpty) (!r.1.isEmpty), r.2)) he

theorem lastRowRanks_caches (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatRanks) (h : memo.CachesOK) :
    (lastRowRanks anc st X k memo).2.CachesOK := by
  cases hc : st.main[k]? with
  | none => simpa only [lastRowRanks, hc] using h
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simpa only [lastRowRanks, hc, ho] using h
    | some o =>
      simpa only [lastRowRanks, hc, ho] using
        badKeysRanks_caches st (keys (Forge.Thin.expandT o)) memo h


#print axioms badKeysRanks_eq
#print axioms lastRowRanks_eq
#print axioms headCleanRanks_eq
#print axioms headCleanRanks_caches
#print axioms headCleanRanks_ok
end Mochi.Impl.Agent

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK
def bootRanksStep (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatRanks) (r : Record Cli.Hash) :
    Except String (Boot × FlatRanks) := do
  let st0 := p.1
  let acc0 := p.2.1
  let rows0 := p.2.2
  let graphs0 := memo.classes.graphs
  let ranks0 := memo.ranks
  let (st, saved) ← bootOrderState cache st0 hs memo.classes.orders r
  let next : FlatRanks := ⟨⟨saved, graphs0⟩, ranks0⟩
  match r with
  | .submit _ => pure ((st, acc0, rows0), next)
  | .land cid =>
    let acc := acc0.catchUp st
    let result := lastRowRanks anc st acc.L (st.main.size - 1) next
    pure ((st, acc, rows0 ++ (rowOf cid result.1).toArray), result.2)

theorem bootRanksStep_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatRanks)
    (h : memo.CachesOK) (r : Record Cli.Hash) :
    (bootRanksStep anc cache p hs memo r).map (fun q => (q.1, q.2.classes)) =
      bootClassesStep anc cache p hs memo.classes r := by
  simp only [bootRanksStep, bootClassesStep]
  cases hn : bootOrderState cache p.1 hs memo.classes.orders r with
  | error e => rfl
  | ok result =>
    obtain ⟨st, saved⟩ := result
    cases r with
    | submit hash => rfl
    | land cid =>
      simp only [Except.map, bind, Except.bind, pure, Except.pure]
      have he := lastRowRanks_eq anc st (p.2.1.catchUp st).L (st.main.size - 1)
        (⟨⟨saved, memo.classes.graphs⟩,memo.ranks⟩ : FlatRanks) h
      exact congrArg (fun r : List Flag × FlatClasses =>
        (Except.ok ((st, p.2.1.catchUp st, p.2.2 ++ (rowOf cid r.1).toArray), r.2) :
          Except String (Boot × FlatClasses))) he

theorem bootRanksStep_caches (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatRanks)
    (hm : memo.CachesOK) (r : Record Cli.Hash) {q : Boot} {out : FlatRanks}
    (h : bootRanksStep anc cache p hs memo r = .ok (q, out)) :
    out.CachesOK := by
  unfold bootRanksStep at h
  cases hn : bootOrderState cache p.1 hs memo.classes.orders r with
  | error e => simp [hn, bind, Except.bind] at h
  | ok result =>
    obtain ⟨st, saved⟩ := result
    cases r with
    | submit hash =>
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact hm
    | land cid =>
      have good := lastRowRanks_caches anc st (p.2.1.catchUp st).L (st.main.size - 1)
        (⟨⟨saved, memo.classes.graphs⟩,memo.ranks⟩ : FlatRanks) hm
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact good

theorem bootRanksStep_snapsHave (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    {p : Boot} (hs : p.1.SnapsHave) (memo : FlatRanks)
    (hm : memo.CachesOK) (r : Record Cli.Hash) {q : Boot} {out : FlatRanks}
    (h : bootRanksStep anc cache p hs memo r = .ok (q, out)) : q.1.SnapsHave := by
  have he := bootRanksStep_eq anc cache p hs memo hm r
  rw [h] at he
  simp only [Except.map] at he
  exact bootClassesStep_snapsHave anc cache (p := p) hs memo.classes hm.1 r he.symm

theorem bootRanksStep_ok (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatRanks) (hm : memo.OK p.1.env)
    (r : Record Cli.Hash) {q : Boot} {out : FlatRanks}
    (h : bootRanksStep anc cache p hs memo r = .ok (q, out)) : out.OK q.1.env := by
  refine ⟨?_, (bootRanksStep_caches anc cache p hs memo hm.caches r h).2⟩
  have he := bootRanksStep_eq anc cache p hs memo hm.caches r
  rw [h] at he
  simp only [Except.map] at he
  exact bootClassesStep_ok anc cache p hs memo.classes hm.classes r he.symm


def bootRanksGo (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave →
      (memo : FlatRanks) → memo.OK p.1.env →
        List (Record Cli.Hash) → Except String Boot
  | [], p, _, _, _, rev => .ok (bootLog p rev.reverse)
  | r :: rs, p, hs, memo, hm, rev =>
    match h : bootRanksStep anc cache (bootLog p []) hs memo r with
    | .error e => .error e
    | .ok (q, out) => bootRanksGo anc cache rs q
        (bootRanksStep_snapsHave anc cache (p := bootLog p []) hs memo hm.caches r h)
        out (bootRanksStep_ok anc cache (bootLog p []) hs memo hm r h) (r :: rev)

theorem bootRanksGo_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatRanks) (hm : memo.OK p.1.env) (rev : List (Record Cli.Hash)) :
    bootRanksGo anc cache rs p hs memo hm rev =
      bootClassesGo anc cache rs p hs memo.classes hm.classes rev := by
  induction rs generalizing p memo rev with
  | nil => rfl
  | cons r rs ih =>
    have he := bootRanksStep_eq anc cache (bootLog p []) hs memo hm.caches r
    simp only [bootRanksGo, bootClassesGo]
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

def bootRanksLinear (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) : Except String Boot :=
  bootRanksGo anc cache rs p hs ⟨⟨memo, {}⟩, {}⟩ ⟨⟨hm, classGraphs_empty_ok⟩, rankMaps_empty_ok⟩ p.1.log.reverse

theorem bootRanksLinear_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) :
    bootRanksLinear anc cache rs p hs memo hm = bootClassesLinear anc cache rs p hs memo hm := by
  rw [bootRanksLinear, bootRanksGo_eq]
  rfl

def loadRowsRanksB (anc : Bool) (ob lb : ByteArray) :
    Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, endPos) := readFramesB ob 0
  unless endPos == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootRanksLinear anc (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os)
    {} (FlatOrders.empty_ok _)
  pure (st, rows.toList)

theorem loadRowsRanksB_eq (anc : Bool) (ob lb : ByteArray) :
    loadRowsRanksB anc ob lb = loadRowsClassesB anc ob lb := by
  simp only [loadRowsRanksB, loadRowsClassesB, bootRanksLinear_eq]
  rfl

def loadRowsRanksSharedB := loadRowsRanksB false
def loadRowsRanksAncB := loadRowsRanksB true

@[csimp] theorem loadRowsClassesSharedB_eq_ranks :
    @loadRowsClassesSharedB = @loadRowsRanksSharedB := by
  funext ob lb
  exact (loadRowsRanksB_eq false ob lb).symm

@[csimp] theorem loadRowsClassesAncB_eq_ranks :
    @loadRowsClassesAncB = @loadRowsRanksAncB := by
  funext ob lb
  exact (loadRowsRanksB_eq true ob lb).symm


#print axioms bootRanksGo_eq
#print axioms bootRanksLinear_eq
#print axioms loadRowsRanksB_eq
#print axioms bootRanksStep_eq
#print axioms bootRanksStep_ok
end Mochi.Impl.Agent
