import Mochi.Hot.BootAnc
import Mochi.Impl.Fast.LinesOrderCache

/-! Keep serial line orders between the intermediate heads of a flags replay.
Tree placement retains its existing certified cache. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

structure FlatOrders where
  lines : Std.HashMap Path FL.OrdMemo := {}
  tree : PlaceCache := {}

def FlatOrders.OK (E : Env) (memo : FlatOrders) : Prop :=
  ∀ (p : Path) (m : FL.OrdMemo), memo.lines[p]? = some m → m.OK E

theorem FlatOrders.empty_ok (E : Env) : FlatOrders.OK E {} := by
  intro p m hm
  simp at hm

theorem FlatOrders.lookup_ok {E : Env} {memo : FlatOrders} (h : memo.OK E) (p : Path) :
    FL.MemoOK E memo.lines[p]? := fun m hm => h p m hm

theorem FlatOrders.insert_ok {E : Env} {memo : FlatOrders} (h : memo.OK E)
    (p : Path) (m : FL.OrdMemo) (hm : m.OK E) :
    FlatOrders.OK E {memo with lines := memo.lines.insert p m} := by
  intro q n hn
  simp only [Std.HashMap.getElem?_insert] at hn
  split at hn
  · cases hn; exact hm
  · exact h q n hn

def headCleanOrders (st : FState) (memo : FlatOrders) : Path → Bool × FlatOrders
  | [] =>
    let result := flattenCached ⟨(st.head.get treePath).treeOps.toList⟩ memo.tree
    (result.1.isSome, {memo with tree := result.2})
  | p@(_ :: _) =>
    let result := FL.cleanCached st.env (st.head.get p).asLines memo.lines[p]?
    (result.1, match result.2 with
      | none => memo
      | some m => {memo with lines := memo.lines.insert p m})

theorem headCleanOrders_eq (st : FState) (memo : FlatOrders) (h : memo.OK st.env) (p : Path) :
    (headCleanOrders st memo p).1 = headClean st p := by
  cases p with
  | nil =>
    simp only [headCleanOrders, flattenCached_eq]
    rfl
  | cons k ks =>
    exact FL.cleanCached_eq st.env _ _ (FlatOrders.lookup_ok h _)

theorem headCleanOrders_ok (st : FState) (memo : FlatOrders) (h : memo.OK st.env) (p : Path) :
    (headCleanOrders st memo p).2.OK st.env := by
  cases p with
  | nil => exact h
  | cons k ks =>
    have hr := FL.cleanCached_ok st.env (st.head.get (k :: ks)).asLines
      memo.lines[k :: ks]? (FlatOrders.lookup_ok h _)
    simp only [headCleanOrders]
    cases hm : (FL.cleanCached st.env (st.head.get (k :: ks)).asLines memo.lines[k :: ks]?).2 with
    | none => exact h
    | some m => exact FlatOrders.insert_ok h _ m (hr m hm)

def badKeysOrders (st : FState) : List Path → FlatOrders → List Path × FlatOrders
  | [], memo => ([], memo)
  | p :: ps, memo =>
    let first := headCleanOrders st memo p
    let rest := badKeysOrders st ps first.2
    (if first.1 then rest.1 else p :: rest.1, rest.2)

theorem badKeysOrders_eq (st : FState) : ∀ ps memo, memo.OK st.env →
    (badKeysOrders st ps memo).1 = ps.filter (fun p => !headClean st p) := by
  intro ps
  induction ps with
  | nil => intro memo _; rfl
  | cons p ps ih =>
    intro memo hm
    simp only [badKeysOrders, headCleanOrders_eq st memo hm,
      ih _ (headCleanOrders_ok st memo hm p), List.filter_cons]
    cases headClean st p <;> rfl

theorem badKeysOrders_ok (st : FState) : ∀ ps memo, memo.OK st.env →
    (badKeysOrders st ps memo).2.OK st.env := by
  intro ps
  induction ps with
  | nil => intro memo h; exact h
  | cons p ps ih =>
    intro memo h
    exact ih _ (headCleanOrders_ok st memo h p)

theorem lineIdsOf_mem_edits {o : CObj} {i : Nat} (hi : i ∈ lineIdsOf o) :
    i ∈ o.edits.map CEdit.id := by
  obtain ⟨p, _, hm⟩ := List.mem_flatMap.1 hi
  obtain ⟨⟨j, raw⟩, hj, hji⟩ := List.mem_map.1 hm
  dsimp only at hji
  subst i
  unfold lopsOf at hj
  obtain ⟨ed, he, hv⟩ := List.mem_filterMap.1 hj
  cases ed with
  | tree k r => cases hv
  | line k ks id r =>
    dsimp only at hv
    cases hk : (k :: ks == p) with
    | false => simp only [hk, Bool.false_eq_true, ↓reduceIte] at hv; cases hv
    | true =>
      simp only [hk, ↓reduceIte] at hv
      cases hv
      exact List.mem_map.2 ⟨_, he, rfl⟩

/-- Clearing on any repeated edit id is conservative, including malformed
changes that overwrite an already registered line operation. -/
def ordersAfterSubmit (st : FState) (o : CObj) (memo : FlatOrders) : FlatOrders :=
  if o.edits.any (fun ed => st.env.ops.contains ed.id) then
    {memo with lines := {}}
  else memo

theorem ordersAfterSubmit_ok {st next : FState} {o : CObj}
    (hs : st.submit o = some next) (memo : FlatOrders) (hm : memo.OK st.env) :
    (ordersAfterSubmit st o memo).OK next.env := by
  unfold ordersAfterSubmit
  split
  · intro p m h
    simp at h
  · next fresh =>
    intro p m h
    apply FL.OrdMemo.OK.extend (hm p m h)
    intro i co hi
    have hn : i ∉ lineIdsOf o := by
      intro hin
      obtain ⟨ed, hed, hei⟩ := List.mem_map.1 (lineIdsOf_mem_edits hin)
      have hno := List.any_eq_false.1 (Bool.eq_false_iff.2 fresh) ed hed
      have yes : st.env.ops.contains ed.id = true := by
        rw [hei, Std.HashMap.contains_eq_isSome_getElem?, hi]
        rfl
      simp only [yes] at hno
      exact hno True.intro
    rw [(submit_facts hs).opsOld i hn]
    exact hi

def lastRowOrders (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatOrders) : List Flag × FlatOrders :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      let bad := badKeysOrders st (keys t) memo
      (flagList (!(if anc then staleHTA st X t else staleHT st X t).isEmpty)
        (!bad.1.isEmpty), bad.2)
    | none => (stepFlags (storeOf st) (mainOf st) k, memo)
  | none => (stepFlags (storeOf st) (mainOf st) k, memo)

theorem lastRowOrders_eq (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatOrders) (hm : memo.OK st.env) :
    (lastRowOrders anc st X k memo).1 =
      if anc then lastRowXA st X k else lastRowX st X k := by
  cases hc : st.main[k]? with
  | none => cases anc <;> simp only [lastRowOrders, lastRowXA, lastRowX, hc,
      Bool.false_eq_true, ↓reduceIte]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => cases anc <;> simp only [lastRowOrders, lastRowXA, lastRowX, hc, ho,
        Bool.false_eq_true, ↓reduceIte]
    | some o =>
      simp only [lastRowOrders, hc, ho, badKeysOrders_eq st _ memo hm]
      cases anc <;> simp only [lastRowXA, lastRowX, hc, ho, Bool.false_eq_true, ↓reduceIte]

theorem lastRowOrders_ok (anc : Bool) (st : FState) (X : HotL) (k : Nat)
    (memo : FlatOrders) (hm : memo.OK st.env) :
    (lastRowOrders anc st X k memo).2.OK st.env := by
  cases hc : st.main[k]? with
  | none => simpa only [lastRowOrders, hc] using hm
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simpa only [lastRowOrders, hc, ho] using hm
    | some o => simpa only [lastRowOrders, hc, ho] using
        badKeysOrders_ok st (keys (Forge.Thin.expandT o)) memo hm

def bootOrderState (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (memo : FlatOrders) :
    Record Cli.Hash → Except String (FState × FlatOrders)
  | .submit hash => do
    let some o := cache[hash]?.bind cobjB.decode | throw "missing or undecodable object"
    let some next := st.submit o | throw s!"duplicate change {o.id}"
    pure ({next with log := st.log ++ [.submit hash]}, ordersAfterSubmit st o memo)
  | .land cid => do
    let some next := st.landShared cid hs | throw s!"cannot land change {cid}"
    pure ({next with log := st.log ++ [.land cid]}, memo)

/-- Project the old log and finish memo invalidation before consuming the old
state. Keeping `st` alive after submit would copy its shared hash tables. -/
def bootOrderStateOwn (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (memo : FlatOrders) :
    Record Cli.Hash → Except String (FState × FlatOrders)
  | .submit hash => do
    let some o := cache[hash]?.bind cobjB.decode | throw "missing or undecodable object"
    let log := st.log
    let saved := ordersAfterSubmit st o memo
    let some next := st.submit o | throw s!"duplicate change {o.id}"
    pure ({next with log := log ++ [.submit hash]}, saved)
  | .land cid => do
    let log := st.log
    let some next := st.landShared cid hs | throw s!"cannot land change {cid}"
    pure ({next with log := log ++ [.land cid]}, memo)

@[csimp] theorem bootOrderState_eq_own : @bootOrderState = @bootOrderStateOwn := by
  funext cache st hs memo r
  cases r <;> rfl

theorem bootOrderState_eq (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (memo : FlatOrders) (r : Record Cli.Hash) :
    (bootOrderState cache st hs memo r).map Prod.fst = FState.replayHashStep cache st r := by
  cases r with
  | submit hash =>
    simp only [bootOrderState, FState.replayHashStep]
    cases ho : cache[hash]?.bind cobjB.decode with
    | none => rfl
    | some o => cases ht : st.submit o <;> simp only [ht, Except.map] <;> rfl
  | land cid =>
    simp only [bootOrderState, FState.landShared_eq, FState.replayHashStep]
    cases st.land cid <;> rfl

theorem bootOrderState_ok (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (memo : FlatOrders) (hm : memo.OK st.env)
    (r : Record Cli.Hash) {next : FState} {out : FlatOrders}
    (h : bootOrderState cache st hs memo r = .ok (next, out)) : out.OK next.env := by
  cases r with
  | submit hash =>
    simp only [bootOrderState] at h
    cases ho : cache[hash]?.bind cobjB.decode with
    | none => simp [ho] at h
    | some o =>
      simp only [ho] at h
      cases ht : st.submit o with
      | none => simp [ht] at h
      | some s =>
        simp only [ht] at h
        cases h
        exact ordersAfterSubmit_ok ht memo hm
  | land cid =>
    simp only [bootOrderState] at h
    cases ht : st.landShared cid hs with
    | none => simp [ht] at h
    | some s =>
      simp only [ht] at h
      cases h
      have hl : st.land cid = some s := by rw [← FState.landShared_eq cid st hs]; exact ht
      change memo.OK s.env
      rw [KeyEnv.land_env hl]
      exact hm

theorem lastRowCachedA_value (st : FState) (X : HotL) (k : Nat) (old : PlaceCache) :
    (lastRowCachedA st X k old).1 = lastRowXA st X k := by
  unfold lastRowCachedA
  split
  · have tree := congrArg Option.isSome
      (flattenCached_eq (⟨(st.head.get treePath).treeOps.toList⟩ : TSnap) old)
    cases hc : st.main[k]? with
    | none => simp only [lastRowWithTreeA, lastRowXA, hc]
    | some cid =>
      cases ho : st.changes[cid]? with
      | none => simp only [lastRowWithTreeA, lastRowXA, hc, ho]
      | some o =>
        simp only [lastRowWithTreeA, lastRowXA, hc, ho]
        congr 3
        apply List.filter_congr
        intro p _
        cases p with
        | nil => rw [tree]; rfl
        | cons _ _ => rfl
  · rfl

def bootOrderStep (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatOrders) (r : Record Cli.Hash) :
    Except String (Boot × FlatOrders) := do
  let st0 := p.1
  let acc0 := p.2.1
  let rows0 := p.2.2
  let (st, saved) ← bootOrderState cache st0 hs memo r
  match r with
  | .submit _ => pure ((st, acc0, rows0), saved)
  | .land cid =>
    let acc := acc0.catchUp st
    let result := lastRowOrders anc st acc.L (st.main.size - 1) saved
    pure ((st, acc, rows0 ++ (rowOf cid result.1).toArray), result.2)

theorem bootOrderStep_state (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatOrders) (r : Record Cli.Hash) :
    (bootOrderStep anc cache p hs memo r).map (fun x => x.1.1) =
      FState.replayHashStep cache p.1 r := by
  rw [← bootOrderState_eq cache p.1 hs memo r]
  cases r <;> simp only [bootOrderStep] <;>
    cases bootOrderState cache p.1 hs memo _ <;> rfl

theorem bootOrderStep_ok (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatOrders) (hm : memo.OK p.1.env)
    (r : Record Cli.Hash) {q : Boot} {out : FlatOrders}
    (h : bootOrderStep anc cache p hs memo r = .ok (q, out)) : out.OK q.1.env := by
  cases r with
  | submit hash =>
    simp only [bootOrderStep] at h
    cases hn : bootOrderState cache p.1 hs memo (.submit hash) with
    | error e => simp [hn, bind, Except.bind] at h
    | ok result =>
      obtain ⟨st, saved⟩ := result
      have good := bootOrderState_ok cache p.1 hs memo hm (.submit hash) hn
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact good
  | land cid =>
    simp only [bootOrderStep] at h
    cases hn : bootOrderState cache p.1 hs memo (.land cid) with
    | error e => simp [hn, bind, Except.bind] at h
    | ok result =>
      obtain ⟨st, saved⟩ := result
      have good := bootOrderState_ok cache p.1 hs memo hm (.land cid) hn
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact lastRowOrders_ok _ _ _ _ _ good

theorem bootOrderStep_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatOrders) (hm : memo.OK p.1.env)
    (old : PlaceCache) (r : Record Cli.Hash) :
    (bootOrderStep anc cache p hs memo r).map Prod.fst =
      if anc then (bootTreeStepA cache p hs old r).map Prod.fst
      else bootSharedStep cache p hs r := by
  have hv : ∀ st saved, bootOrderState cache p.1 hs memo r = .ok (st, saved) →
      saved.OK st.env := fun st saved h => bootOrderState_ok cache p.1 hs memo hm r h
  cases anc <;> cases r with
  | submit hash =>
    simp only [bootOrderStep, bootOrderState, bootTreeStepA, bootSharedStep,
      FState.replayHashStep, Bool.false_eq_true, ↓reduceIte]
    cases ho : cache[hash]?.bind cobjB.decode with
    | none => rfl
    | some o => cases ht : p.1.submit o <;> simp only [ht, Except.map] <;> rfl
  | land cid =>
    simp only [bootOrderStep, bootOrderState, bootTreeStepA, bootSharedStep,
      Bool.false_eq_true, ↓reduceIte]
    cases ht : p.1.landShared cid hs with
    | none => rfl
    | some st =>
      have good : memo.OK st.env := by
        rw [KeyEnv.land_env (show p.1.land cid = some st by
          rw [← FState.landShared_eq cid p.1 hs]; exact ht)]
        exact hm
      simp only [ht, bind, Except.bind, pure, Except.pure, Except.map,
        lastRowOrders_eq _ {st with log := p.1.log ++ [.land cid]} _ _ memo good,
        lastRowCachedA_value,
        Bool.false_eq_true, ↓reduceIte]

theorem bootOrderStep_snapsHave (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    {p : Boot} (hs : p.1.SnapsHave) (memo : FlatOrders) (r : Record Cli.Hash)
    {q : Boot} {out : FlatOrders}
    (h : bootOrderStep anc cache p hs memo r = .ok (q, out)) : q.1.SnapsHave := by
  apply replayHashStep_snapsHave cache hs r
  have he := bootOrderStep_state anc cache p hs memo r
  rw [h] at he
  exact he.symm

def bootOrdersFold (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave →
      (memo : FlatOrders) → memo.OK p.1.env → Except String Boot
  | [], p, _, _, _ => .ok p
  | r :: rs, p, hs, memo, hm =>
    match h : bootOrderStep anc cache p hs memo r with
    | .error e => .error e
    | .ok (q, out) => bootOrdersFold anc cache rs q
        (bootOrderStep_snapsHave anc cache hs memo r h) out
        (bootOrderStep_ok anc cache p hs memo hm r h)

theorem bootOrdersFold_shared_eq (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) :
    bootOrdersFold false cache rs p hs memo hm = bootSharedFold cache rs p hs := by
  induction rs generalizing p memo with
  | nil => rfl
  | cons r rs ih =>
    simp only [bootOrdersFold, bootSharedFold]
    split
    · next e hn =>
      have he := bootOrderStep_eq false cache p hs memo hm {} r
      rw [hn] at he
      simp only [Except.map, Bool.false_eq_true, ↓reduceIte] at he
      split
      · next err hb => rw [hb] at he; cases he; rfl
      · next q hb => rw [hb] at he; cases he
    · next q out hn =>
      have he := bootOrderStep_eq false cache p hs memo hm {} r
      rw [hn] at he
      simp only [Except.map, Bool.false_eq_true, ↓reduceIte] at he
      split
      · next err hb => rw [hb] at he; cases he
      · next q0 hb =>
        rw [hb] at he
        cases he
        exact ih q _ out _

theorem bootOrdersFold_anc_eq (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) (old : PlaceCache) :
    bootOrdersFold true cache rs p hs memo hm = bootTreeFoldA cache rs p hs old := by
  induction rs generalizing p memo old with
  | nil => rfl
  | cons r rs ih =>
    simp only [bootOrdersFold, bootTreeFoldA]
    split
    · next e hn =>
      have he := bootOrderStep_eq true cache p hs memo hm old r
      rw [hn] at he
      simp only [Except.map, ↓reduceIte] at he
      split
      · next err hb => rw [hb] at he; cases he; rfl
      · next q next hb => rw [hb] at he; cases he
    · next q out hn =>
      have he := bootOrderStep_eq true cache p hs memo hm old r
      rw [hn] at he
      simp only [Except.map, ↓reduceIte] at he
      split
      · next err hb => rw [hb] at he; cases he
      · next q0 saved hb =>
        rw [hb] at he
        simp only [Except.map, Except.ok.injEq] at he
        subst q0
        exact ih q _ out _ saved

end Mochi.Impl.Agent
