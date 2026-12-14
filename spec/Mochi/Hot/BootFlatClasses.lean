import Mochi.Hot.BootFlatLinear
import Mochi.Impl.Fast.LinesGraphCache

/-! The serial-order replay keeps a checked, per-file zombie/live index too.
The existing order cache and the existing boot seed retain their contracts. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

def ClassGraphsOK (graphs : Std.HashMap Path FL.GraphMemo) : Prop :=
  ∀ (p : Path) (m : FL.GraphMemo), graphs[p]? = some m → m.OK

theorem classGraphs_empty_ok : ClassGraphsOK {} := by
  intro p m hm
  simp at hm

theorem classGraphs_lookup_ok {graphs : Std.HashMap Path FL.GraphMemo}
    (h : ClassGraphsOK graphs) (p : Path) : FL.GraphMemoOK graphs[p]? :=
  fun m hm => h p m hm

theorem classGraphs_insert_ok {graphs : Std.HashMap Path FL.GraphMemo}
    (h : ClassGraphsOK graphs) (p : Path) (m : FL.GraphMemo) (hm : m.OK) :
    ClassGraphsOK (graphs.insert p m) := by
  intro q n hn
  simp only [Std.HashMap.getElem?_insert] at hn
  split at hn
  · cases hn; exact hm
  · exact h q n hn

structure FlatClasses where
  orders : FlatOrders := {}
  graphs : Std.HashMap Path FL.GraphMemo := {}

structure FlatClasses.OK (E : Env) (memo : FlatClasses) : Prop where
  orders : memo.orders.OK E
  graphs : ClassGraphsOK memo.graphs

def headCleanClasses (st : FState) (memo : FlatClasses) : Path → Bool × FlatClasses
  | [] =>
    let result := headCleanOrders st memo.orders []
    (result.1, {memo with orders := result.2})
  | p@(_ :: _) =>
    let result := FL.cleanCached2 st.env (st.head.get p).asLines
      memo.orders.lines[p]? memo.graphs[p]?
    let orders := match result.2.1 with
      | none => memo.orders
      | some m => {memo.orders with lines := memo.orders.lines.insert p m}
    let graphs := match result.2.2 with
      | none => memo.graphs
      | some g => memo.graphs.insert p g
    (result.1, ⟨orders, graphs⟩)

theorem headCleanClasses_eq (st : FState) (memo : FlatClasses)
    (h : ClassGraphsOK memo.graphs) (p : Path) :
    ((headCleanClasses st memo p).1, (headCleanClasses st memo p).2.orders) =
      headCleanOrders st memo.orders p := by
  cases p with
  | nil => rfl
  | cons k ks =>
    have he := FL.cleanCached2_eq st.env (st.head.get (k :: ks)).asLines
      memo.orders.lines[k :: ks]? memo.graphs[k :: ks]? (classGraphs_lookup_ok h _)
    exact congrArg (fun r : Bool × Option FL.OrdMemo =>
      (r.1, match r.2 with
        | none => memo.orders
        | some m => {memo.orders with lines := memo.orders.lines.insert (k :: ks) m})) he

theorem headCleanClasses_graphs (st : FState) (memo : FlatClasses)
    (h : ClassGraphsOK memo.graphs) (p : Path) :
    ClassGraphsOK (headCleanClasses st memo p).2.graphs := by
  cases p with
  | nil => exact h
  | cons k ks =>
    have good := FL.cleanCached2_graph_ok st.env (st.head.get (k :: ks)).asLines
      memo.orders.lines[k :: ks]? memo.graphs[k :: ks]? (classGraphs_lookup_ok h _)
    simp only [headCleanClasses]
    cases hg : (FL.cleanCached2 st.env (st.head.get (k :: ks)).asLines
      memo.orders.lines[k :: ks]? memo.graphs[k :: ks]?).2.2 with
    | none => exact h
    | some m => exact classGraphs_insert_ok h _ m (good m hg)

theorem headCleanClasses_ok (st : FState) (memo : FlatClasses)
    (h : memo.OK st.env) (p : Path) : (headCleanClasses st memo p).2.OK st.env := by
  refine ⟨?_, headCleanClasses_graphs st memo h.graphs p⟩
  have he : (headCleanClasses st memo p).2.orders =
      (headCleanOrders st memo.orders p).2 :=
    congrArg Prod.snd (headCleanClasses_eq st memo h.graphs p)
  rw [he]
  exact headCleanOrders_ok st memo.orders h.orders p

def badKeysClasses (st : FState) : List Path → FlatClasses → List Path × FlatClasses
  | [], memo => ([], memo)
  | p :: ps, memo =>
    let first := headCleanClasses st memo p
    let rest := badKeysClasses st ps first.2
    (if first.1 then rest.1 else p :: rest.1, rest.2)

theorem badKeysClasses_graphs (st : FState) : ∀ ps memo, ClassGraphsOK memo.graphs →
    ClassGraphsOK (badKeysClasses st ps memo).2.graphs := by
  intro ps
  induction ps with
  | nil => intro memo h; exact h
  | cons p ps ih =>
    intro memo h
    exact ih _ (headCleanClasses_graphs st memo h p)

theorem badKeysClasses_eq (st : FState) : ∀ ps memo, ClassGraphsOK memo.graphs →
    ((badKeysClasses st ps memo).1, (badKeysClasses st ps memo).2.orders) =
      badKeysOrders st ps memo.orders := by
  intro ps
  induction ps with
  | nil => intro memo _; rfl
  | cons p ps ih =>
    intro memo h
    have he := headCleanClasses_eq st memo h p
    have hb : (headCleanClasses st memo p).1 =
        (headCleanOrders st memo.orders p).1 := congrArg Prod.fst he
    have ho : (headCleanClasses st memo p).2.orders =
        (headCleanOrders st memo.orders p).2 := congrArg Prod.snd he
    have hr := ih _ (headCleanClasses_graphs st memo h p)
    rw [ho] at hr
    simp only [badKeysClasses, badKeysOrders, ← hb]
    exact congrArg (fun r : List Path × FlatOrders =>
      (if (headCleanClasses st memo p).1 then r.1 else p :: r.1, r.2)) hr

def lastRowClasses (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatClasses) : List Flag × FlatClasses :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      let bad := badKeysClasses st (keys t) memo
      (flagList (!(if anc then staleHTA st X t else staleHT st X t).isEmpty)
        (!bad.1.isEmpty), bad.2)
    | none => (stepFlags (storeOf st) (mainOf st) k, memo)
  | none => (stepFlags (storeOf st) (mainOf st) k, memo)

theorem lastRowClasses_eq (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatClasses) (h : ClassGraphsOK memo.graphs) :
    ((lastRowClasses anc st X k memo).1, (lastRowClasses anc st X k memo).2.orders) =
      lastRowOrders anc st X k memo.orders := by
  cases hc : st.main[k]? with
  | none => simp only [lastRowClasses, lastRowOrders, hc]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simp only [lastRowClasses, lastRowOrders, hc, ho]
    | some o =>
      simp only [lastRowClasses, lastRowOrders, hc, ho]
      have he := badKeysClasses_eq st (keys (Forge.Thin.expandT o)) memo h
      exact congrArg (fun r : List Path × FlatOrders =>
        (flagList (!(if anc then staleHTA st X (Forge.Thin.expandT o)
          else staleHT st X (Forge.Thin.expandT o)).isEmpty) (!r.1.isEmpty), r.2)) he

theorem lastRowClasses_graphs (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatClasses) (h : ClassGraphsOK memo.graphs) :
    ClassGraphsOK (lastRowClasses anc st X k memo).2.graphs := by
  cases hc : st.main[k]? with
  | none => simpa only [lastRowClasses, hc] using h
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simpa only [lastRowClasses, hc, ho] using h
    | some o =>
      simpa only [lastRowClasses, hc, ho] using
        badKeysClasses_graphs st (keys (Forge.Thin.expandT o)) memo h

def bootClassesStep (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatClasses) (r : Record Cli.Hash) :
    Except String (Boot × FlatClasses) := do
  let st0 := p.1
  let acc0 := p.2.1
  let rows0 := p.2.2
  let graphs0 := memo.graphs
  let (st, saved) ← bootOrderState cache st0 hs memo.orders r
  let next : FlatClasses := ⟨saved, graphs0⟩
  match r with
  | .submit _ => pure ((st, acc0, rows0), next)
  | .land cid =>
    let acc := acc0.catchUp st
    let result := lastRowClasses anc st acc.L (st.main.size - 1) next
    pure ((st, acc, rows0 ++ (rowOf cid result.1).toArray), result.2)

theorem bootClassesStep_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatClasses)
    (h : ClassGraphsOK memo.graphs) (r : Record Cli.Hash) :
    (bootClassesStep anc cache p hs memo r).map (fun q => (q.1, q.2.orders)) =
      bootOrderStep anc cache p hs memo.orders r := by
  simp only [bootClassesStep, bootOrderStep]
  cases hn : bootOrderState cache p.1 hs memo.orders r with
  | error e => rfl
  | ok result =>
    obtain ⟨st, saved⟩ := result
    cases r with
    | submit hash => rfl
    | land cid =>
      simp only [Except.map, bind, Except.bind, pure, Except.pure]
      have he := lastRowClasses_eq anc st (p.2.1.catchUp st).L (st.main.size - 1)
        (⟨saved, memo.graphs⟩ : FlatClasses) h
      exact congrArg (fun r : List Flag × FlatOrders =>
        (Except.ok ((st, p.2.1.catchUp st, p.2.2 ++ (rowOf cid r.1).toArray), r.2) :
          Except String (Boot × FlatOrders))) he

theorem bootClassesStep_graphs (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatClasses)
    (hm : ClassGraphsOK memo.graphs) (r : Record Cli.Hash) {q : Boot} {out : FlatClasses}
    (h : bootClassesStep anc cache p hs memo r = .ok (q, out)) :
    ClassGraphsOK out.graphs := by
  unfold bootClassesStep at h
  cases hn : bootOrderState cache p.1 hs memo.orders r with
  | error e => simp [hn, bind, Except.bind] at h
  | ok result =>
    obtain ⟨st, saved⟩ := result
    cases r with
    | submit hash =>
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact hm
    | land cid =>
      have good := lastRowClasses_graphs anc st (p.2.1.catchUp st).L (st.main.size - 1)
        (⟨saved, memo.graphs⟩ : FlatClasses) hm
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact good

theorem bootClassesStep_snapsHave (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    {p : Boot} (hs : p.1.SnapsHave) (memo : FlatClasses)
    (hm : ClassGraphsOK memo.graphs) (r : Record Cli.Hash) {q : Boot} {out : FlatClasses}
    (h : bootClassesStep anc cache p hs memo r = .ok (q, out)) : q.1.SnapsHave := by
  have he := bootClassesStep_eq anc cache p hs memo hm r
  rw [h] at he
  simp only [Except.map] at he
  exact bootOrderStep_snapsHave anc cache (p := p) hs memo.orders r he.symm

theorem bootClassesStep_ok (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatClasses) (hm : memo.OK p.1.env)
    (r : Record Cli.Hash) {q : Boot} {out : FlatClasses}
    (h : bootClassesStep anc cache p hs memo r = .ok (q, out)) : out.OK q.1.env := by
  refine ⟨?_, bootClassesStep_graphs anc cache p hs memo hm.graphs r h⟩
  have he := bootClassesStep_eq anc cache p hs memo hm.graphs r
  rw [h] at he
  simp only [Except.map] at he
  exact bootOrderStep_ok anc cache p hs memo.orders hm.orders r he.symm

def bootClassesGo (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave →
      (memo : FlatClasses) → memo.OK p.1.env →
        List (Record Cli.Hash) → Except String Boot
  | [], p, _, _, _, rev => .ok (bootLog p rev.reverse)
  | r :: rs, p, hs, memo, hm, rev =>
    match h : bootClassesStep anc cache (bootLog p []) hs memo r with
    | .error e => .error e
    | .ok (q, out) => bootClassesGo anc cache rs q
        (bootClassesStep_snapsHave anc cache (p := bootLog p []) hs memo hm.graphs r h)
        out (bootClassesStep_ok anc cache (bootLog p []) hs memo hm r h) (r :: rev)

theorem bootClassesGo_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatClasses) (hm : memo.OK p.1.env) (rev : List (Record Cli.Hash)) :
    bootClassesGo anc cache rs p hs memo hm rev =
      bootOrdersLinearGo anc cache rs p hs memo.orders hm.orders rev := by
  induction rs generalizing p memo rev with
  | nil => rfl
  | cons r rs ih =>
    have he := bootClassesStep_eq anc cache (bootLog p []) hs memo hm.graphs r
    simp only [bootClassesGo, bootOrdersLinearGo]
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

def bootClassesLinear (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) : Except String Boot :=
  bootClassesGo anc cache rs p hs ⟨memo, {}⟩ ⟨hm, classGraphs_empty_ok⟩ p.1.log.reverse

theorem bootClassesLinear_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) :
    bootClassesLinear anc cache rs p hs memo hm = bootOrdersFold anc cache rs p hs memo hm := by
  rw [bootClassesLinear, bootClassesGo_eq, bootOrdersFold_eq_linear]
  rfl

def loadRowsClassesB (anc : Bool) (ob lb : ByteArray) :
    Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, endPos) := readFramesB ob 0
  unless endPos == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootClassesLinear anc (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os)
    {} (FlatOrders.empty_ok _)
  pure (st, rows.toList)

theorem loadRowsClassesB_eq (anc : Bool) (ob lb : ByteArray) :
    loadRowsClassesB anc ob lb = loadRowsOrdersB anc ob lb := by
  simp only [loadRowsClassesB, loadRowsOrdersB, bootClassesLinear_eq]
  rfl

def loadRowsClassesSharedB := loadRowsClassesB false
def loadRowsClassesAncB := loadRowsClassesB true

@[csimp] theorem loadRowsOrdersSharedB_eq_classes :
    @loadRowsOrdersSharedB = @loadRowsClassesSharedB := by
  funext ob lb
  exact (loadRowsClassesB_eq false ob lb).symm

@[csimp] theorem loadRowsOrdersAncB_eq_classes :
    @loadRowsOrdersAncB = @loadRowsClassesAncB := by
  funext ob lb
  exact (loadRowsClassesB_eq true ob lb).symm

#print axioms headCleanClasses_eq
#print axioms headCleanClasses_graphs
#print axioms headCleanClasses_ok
#print axioms badKeysClasses_eq
#print axioms badKeysClasses_graphs
#print axioms lastRowClasses_eq
#print axioms lastRowClasses_graphs
#print axioms bootClassesStep_eq
#print axioms bootClassesStep_graphs
#print axioms bootClassesStep_snapsHave
#print axioms bootClassesStep_ok
#print axioms bootClassesGo_eq
#print axioms bootClassesLinear_eq
#print axioms loadRowsClassesB_eq
#print axioms loadRowsOrdersSharedB_eq_classes
#print axioms loadRowsOrdersAncB_eq_classes
end Mochi.Impl.Agent
