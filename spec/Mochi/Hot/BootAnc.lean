import Mochi.Forge.HeadDisk
import Mochi.Hot.StaleG
import Mochi.Disk.Reads
import Mochi.Disk.ChangeIx
import Mochi.Hot.BootTreeCache
import Mochi.Impl.Fast.Proof.StoreSimLand

/-!
# The ordering certificate the boot fold can carry

`staleGen` recomputes `pastOf (depsOf st) st.storeOrder.toList t.id` for every
landing: a list of the whole store order, reversed, with a hash set folded over
all of it. On a 16,894-change store that is about 52 ms a landing and ten
minutes of boot (C27-R-loadedboot-998). The loader has already built the same
information in `st.env.anc`, and `Mochi.Impl.Agent.anc_iff` proves the two
agree — but it asks for `st.Inv`, which `bootTreeFold` does not thread.

Reading that proof and the two it rests on, only four facts are used. This is
them, as a certificate a fold can carry: an `FState.Inv` gives one, and so does
each boot step.
-/

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.TreeK

/-! ## The order check restricts to a prefix -/

/-- `ordGo` only ever reads `deps` at the ids it walks. -/
theorem ordGo_congr {deps deps' : ChangeId → List ChangeId} :
    ∀ (L : List ChangeId) (s : Std.HashSet ChangeId), (∀ i ∈ L, deps i = deps' i) →
      ordGo deps s L = ordGo deps' s L
  | [], _, _ => rfl
  | i :: L, s, h => by
    simp only [ordGo, h i (List.mem_cons_self ..)]
    rw [ordGo_congr L (s.insert i) (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- A topologically checked order stays checked on any prefix: the check walks
left to right and each step only looks behind it. -/
theorem ordGo_prefix {deps : ChangeId → List ChangeId} :
    ∀ (L M : List ChangeId) (s : Std.HashSet ChangeId),
      ordGo deps s (L ++ M) = true → ordGo deps s L = true
  | [], _, _, _ => rfl
  | i :: L, M, s, h => by
    simp only [List.cons_append, ordGo, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ordGo_prefix L M (s.insert i) h.2⟩

/-- Everything `anc_iff` needs: the store order is duplicate-free, agrees with
the change map, lists dependencies before dependents, and `env.anc` is the
dependency closure. -/
structure AncOrd (st : FState) : Prop where
  ordNodup : st.storeOrder.toList.Nodup
  ordMem : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true
  chgId : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → o.id = c
  ancEq : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → ∀ a,
    a ∈ st.env.anc.getD c {} ↔ ∃ d ∈ o.deps, a = d ∨ a ∈ st.env.anc.getD d {}
  ord : ordOK st = true

/-- What the rest of a boot does to a state, as far as the certificate cares:
the order only grows at the end, and what is already there does not move. -/
structure Grown (st fin : FState) : Prop where
  order : ∃ M, fin.storeOrder.toList = st.storeOrder.toList ++ M
  changes : ∀ c ∈ st.storeOrder.toList, fin.changes[c]? = st.changes[c]?
  anc : ∀ c ∈ st.storeOrder.toList, fin.env.anc.getD c {} = st.env.anc.getD c {}

/-- **The certificate restricts backwards.** A state the boot later grew into a
certified one is itself certified, so the fold does not have to preserve the
certificate forwards -- which it could not, since `FState.submit` never checks
that a change's dependencies are present. -/
theorem AncOrd.of_grown {st fin : FState} (G : Grown st fin)
    (hm : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true) (A : AncOrd fin) :
    AncOrd st := by
  obtain ⟨M, hM⟩ := G.order
  have hdeps : ∀ i ∈ st.storeOrder.toList, depsOf fin i = depsOf st i := by
    intro i hi
    simp only [depsOf, G.changes i hi]
  have hord : ordOK st = true := by
    unfold ordOK
    rw [← ordGo_congr st.storeOrder.toList {} hdeps]
    exact ordGo_prefix (deps := depsOf fin) st.storeOrder.toList M {} (by
      have := A.ord
      unfold ordOK at this
      rw [hM] at this
      exact this)
  have hnd : st.storeOrder.toList.Nodup := by
    have := A.ordNodup
    rw [hM] at this
    exact (List.nodup_append.1 this).1
  have hchg : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → o.id = c := by
    intro c o ho
    exact A.chgId c o (by rw [G.changes c ((hm c).2 (by
      simp [Std.HashMap.contains_eq_isSome_getElem?, ho])), ho])
  refine ⟨hnd, hm, hchg, ?_, hord⟩
  intro c o ho a
  have hc : c ∈ st.storeOrder.toList := (hm c).2 (by
    simp [Std.HashMap.contains_eq_isSome_getElem?, ho])
  have hcf : fin.changes[c]? = some o := by rw [G.changes c hc, ho]
  have hdin : ∀ d ∈ o.deps, d ∈ st.storeOrder.toList := by
    intro d hd
    obtain ⟨j, hj, hjc⟩ := List.mem_iff_getElem.1 hc
    have : d ∈ st.storeOrder.toList.take j :=
      ordOK_hord hord j hj d (by rw [hjc]; simp only [depsOf, ho]; exact hd)
    exact List.mem_of_mem_take this
  have hA := A.ancEq c o hcf a
  rw [G.anc c hc] at hA
  rw [hA]
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, by rcases h with rfl | h; · exact .inl rfl
                     · exact .inr (by rwa [G.anc d (hdin d hd)] at h)⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, by rcases h with rfl | h; · exact .inl rfl
                     · exact .inr (by rwa [G.anc d (hdin d hd)])⟩

/-- Growth is reflexive and transitive. -/
theorem Grown.refl (st : FState) : Grown st st := ⟨⟨[], by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Grown.trans {a b c : FState} (G1 : Grown a b) (G2 : Grown b c) : Grown a c := by
  obtain ⟨M1, h1⟩ := G1.order
  obtain ⟨M2, h2⟩ := G2.order
  refine ⟨⟨M1 ++ M2, by rw [h2, h1, List.append_assoc]⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have hb : x ∈ b.storeOrder.toList := by rw [h1]; exact List.mem_append_left _ hx
    rw [G2.changes x hb, G1.changes x hx]
  · have hb : x ∈ b.storeOrder.toList := by rw [h1]; exact List.mem_append_left _ hx
    rw [G2.anc x hb, G1.anc x hx]

/-! ## The four facts a boot keeps by construction -/

/-- `AncOrd` without the order check. NOTE: despite the name, these four are
NOT preservable forwards through a boot step either, and the reason is worth
writing down. `addChange_anc` changes exactly one key, so a submit of a fresh
`o.id` rewrites `anc` at `o.id` alone; but if some change already in the store
listed `o.id` among its dependencies, that change's `ancEq` compares its
ancestors against `anc.getD o.id`, which has just changed, and the iff breaks.
`FState.submit` cannot rule that out -- it only rejects duplicate ids. The
condition that would rule it out is exactly "a change's dependencies are already
present", which is what `ordOK` says and what cannot be carried forwards.

So the certificate reaches a boot state only from the loaded state's invariant,
through `AncBase.of_inv` and `AncOrd.of_grown`. That is a question about where
the invariant enters the boot path, not a missing lemma.-/
structure AncBase (st : FState) : Prop where
  ordNodup : st.storeOrder.toList.Nodup
  ordMem : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true
  chgId : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → o.id = c
  ancEq : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → ∀ a,
    a ∈ st.env.anc.getD c {} ↔ ∃ d ∈ o.deps, a = d ∨ a ∈ st.env.anc.getD d {}

/-- With the order check, the certificate. -/
def AncBase.toAncOrd {st : FState} (B : AncBase st) (hk : ordOK st = true) : AncOrd st :=
  ⟨B.ordNodup, B.ordMem, B.chgId, B.ancEq, hk⟩

theorem AncBase.of_inv {st : FState} (I : st.Inv) : AncBase st :=
  ⟨I.ordNodup, I.ordMem, I.chgId, I.ancEq⟩

/-! ## The boot's two steps grow the state -/

/-- A submit adds its id to the order and to the change map, and leaves every
entry already there alone. -/
theorem grown_submit {st st' : FState} {o : CObj} (h : st.submit o = some st')
    (hm : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true) : Grown st st' := by
  have F := submit_facts h
  have hne : ∀ c ∈ st.storeOrder.toList, ¬ (o.id = c) := by
    intro c hc hceq
    have := (hm c).1 hc
    rw [← hceq] at this
    rw [F.fresh] at this
    exact Bool.noConfusion this
  refine ⟨⟨[o.id], by rw [F.storeOrder, Array.toList_push]⟩, fun c hc => ?_, fun c hc => ?_⟩
  · rw [F.changes, Std.HashMap.getElem?_insert]
    simp only [beq_iff_eq, if_neg (hne c hc)]
  · rw [F.anc, Env.addChange, Std.HashMap.getD_insert]
    simp only [beq_iff_eq, if_neg (hne c hc)]

theorem ordMem_submit {st st' : FState} {o : CObj} (h : st.submit o = some st')
    (hm : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true) :
    ∀ c, c ∈ st'.storeOrder.toList ↔ st'.changes.contains c = true := by
  have F := submit_facts h
  intro c
  rw [F.storeOrder, Array.toList_push, F.changes, List.mem_append, List.mem_singleton,
    Std.HashMap.contains_insert, hm c]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h1 | rfl)
    · exact .inr h1
    · exact .inl rfl
  · rintro (rfl | h1)
    · exact .inr rfl
    · exact .inl h1

/-- A landing moves a change to main and touches neither the order, the change
map nor the environment. -/
theorem grown_land {i : ChangeId} {st st' : FState} (h : st.land i = some st') : Grown st st' :=
  ⟨⟨[], by rw [(Mochi.Disk.land_order h).1]; simp⟩,
   fun _ _ => by rw [(Mochi.Disk.land_changes h).1],
   fun _ _ => by rw [KeyEnv.land_env h]⟩

theorem ordMem_land {i : ChangeId} {st st' : FState} (h : st.land i = some st')
    (hm : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true) :
    ∀ c, c ∈ st'.storeOrder.toList ↔ st'.changes.contains c = true := by
  intro c
  rw [(Mochi.Disk.land_order h).1, (Mochi.Disk.land_changes h).1]
  exact hm c

/-- Recording the step in the log changes none of it. -/
theorem grown_log (st : FState) (L : List (Record Cli.Hash)) : Grown st { st with log := L } :=
  ⟨⟨[], by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The store invariant carries the certificate. -/
theorem AncOrd.of_inv {st : FState} (I : st.Inv) (hk : ordOK st = true) : AncOrd st :=
  ⟨I.ordNodup, I.ordMem, I.chgId, I.ancEq, hk⟩

section
variable {st : FState} (A : AncOrd st)
include A

/-- `anc_of_path1` on the certificate alone. -/
theorem anc_of_path1A {a c : ChangeId}
    (h : Path1 (st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·)) a c) :
    (st.env.anc.getD a {}).contains c = true := by
  have edge : ∀ {a m : ChangeId}, (a, m) ∈ (st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·)) →
      ∃ o, st.changes[a]? = some o ∧ m ∈ o.deps := by
    intro a m he
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 he
    obtain ⟨d, hd, hdm⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at hdm
    obtain ⟨rfl, rfl⟩ := hdm
    have hc := (A.ordMem i).1 hi
    cases h : st.changes[i]? with
    | none => simp [Std.HashMap.contains_eq_isSome_getElem?, h] at hc
    | some o => exact ⟨o, rfl, by rw [depsOf_some h] at hd; exact hd⟩
  induction h with
  | one he =>
    obtain ⟨o, ho, hd⟩ := edge he
    exact Std.TreeSet.mem_iff_contains.1 ((A.ancEq _ o ho _).2 ⟨_, hd, .inl rfl⟩)
  | step he _ ih =>
    obtain ⟨o, ho, hd⟩ := edge he
    exact Std.TreeSet.mem_iff_contains.1 ((A.ancEq _ o ho _).2 ⟨_, hd, .inr (Std.TreeSet.mem_iff_contains.2 ih)⟩)

/-- `path_of_anc` on the certificate alone. -/
theorem path_of_ancA :
    ∀ (j : Nat) (a : ChangeId), st.storeOrder.toList[j]? = some a → ∀ c,
      (st.env.anc.getD a {}).contains c = true →
      Path' (st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·)) a c := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro a ha c hc
    have hj : j < st.storeOrder.toList.length := by
      rcases Nat.lt_or_ge j st.storeOrder.toList.length with h | h
      · exact h
      · simp [List.getElem?_eq_none h] at ha
    have haj : st.storeOrder.toList[j] = a := by
      rw [List.getElem?_eq_getElem hj] at ha; exact Option.some.inj ha
    have haL : a ∈ st.storeOrder.toList := haj ▸ List.getElem_mem hj
    have hcon := (A.ordMem a).1 haL
    obtain ⟨o, ho⟩ : ∃ o, st.changes[a]? = some o := by
      cases h : st.changes[a]? with
      | none => simp [Std.HashMap.contains_eq_isSome_getElem?, h] at hcon
      | some o => exact ⟨o, rfl⟩
    obtain ⟨d, hd, hcd⟩ := (A.ancEq a o ho c).1 (Std.TreeSet.mem_iff_contains.2 hc)
    have hedge : (a, d) ∈ st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·) :=
      List.mem_flatMap.2 ⟨a, haL, List.mem_map.2 ⟨d, by rw [depsOf_some ho]; exact hd, rfl⟩⟩
    rcases hcd with rfl | hcd
    · exact .edge hedge
    · have hdt : d ∈ st.storeOrder.toList.take j :=
        ordOK_hord A.ord j hj d (by rw [haj, depsOf_some ho]; exact hd)
      obtain ⟨j', hj', hdj⟩ := List.mem_iff_getElem.1 hdt
      have hlt : j' < j := by
        have := List.length_take_le j st.storeOrder.toList; omega
      have hdj' : st.storeOrder.toList[j']? = some d := by
        rw [List.getElem_take] at hdj
        rw [List.getElem?_eq_getElem (by omega), hdj]
      exact .trans (.edge hedge) (ih j' hlt d hdj' c (Std.TreeSet.mem_iff_contains.1 hcd))

/-- **The ancestors the loader built are the causal past**, from the
certificate alone — `anc_iff` without `FState.Inv`. -/
theorem ancOrd_past {a : ChangeId} (ha : a ∈ st.storeOrder.toList) (c : ChangeId) :
    (st.env.anc.getD a {}).contains c = (pastOf (depsOf st) st.storeOrder.toList a).contains c := by
  apply Bool.eq_iff_iff.2
  rw [mem_pastOf A.ordNodup (ordOK_hord A.ord) ha]
  constructor
  · intro h
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 ha
    exact path_of_ancA A j a (by rw [List.getElem?_eq_getElem hj, hja]) c h
  · intro h
    exact anc_of_path1A A (path1_of h)

/-- `staleGen` reading the ancestors the loader built instead of folding the
whole store order for every landing. -/
def staleGenA (st : FState) (X : HotL) (t : Change R) : List (ChangeId × List Path) :=
  let past := st.env.anc.getD t.id {}
  staleByG (ixGet st) X.ix
    (fun i => st.mainSet.contains i && i != t.id && !past.contains i) X.spos t

theorem staleGenA_eq {t : Change R} (ht : t.id ∈ st.storeOrder.toList) (X : HotL) :
    staleGenA st X t = staleGen st X t := by
  simp only [staleGenA, staleGen]
  congr 1
  funext i
  rw [ancOrd_past A ht i]

/-- `staleHT` over the cheap general case. -/
def staleHTA (st : FState) (X : HotL) (t : Change R) : List (ChangeId × List Path) :=
  match t.deps with
  | [f] =>
    let k := X.mpos f
    if (k + 1 < st.main.size ∧ st.main[k]? = some f) ∧ X.lin[k]? = some true then
      staleByH (ixGet st) X.ix (fun i => if i = t.id then none else some (X.mpos i))
        X.spos (k + 1) t
    else staleGenA st X t
  | _ => staleGenA st X t

theorem staleHTA_eq {t : Change R} (ht : t.id ∈ st.storeOrder.toList) (X : HotL) :
    staleHTA st X t = staleHT st X t := by
  unfold staleHTA staleHT
  rw [staleGenA_eq A ht X]
  rfl

/-- The id of a change stored under `c` is `c`, so it is in the order. -/
theorem id_mem_order {c : ChangeId} {o : CObj} (ho : st.changes[c]? = some o) :
    (Mochi.Forge.Thin.expandT o).id ∈ st.storeOrder.toList := by
  rw [show (Mochi.Forge.Thin.expandT o).id = o.id from rfl, A.chgId c o ho]
  exact (A.ordMem c).2 (by simp [Std.HashMap.contains_eq_isSome_getElem?, ho])

/-- `lastRowX` over the cheap general case. -/
def lastRowXA (st : FState) (X : HotL) (k : Nat) : List Flag :=
  match st.main[k]? with
  | some cid =>
    match st.changes[cid]? with
    | some o =>
      let t := Mochi.Forge.Thin.expandT o
      flagList (!(staleHTA st X t).isEmpty) (!((keys t).filter fun p => !headClean st p).isEmpty)
    | none => stepFlags (storeOf st) (mainOf st) k
  | none => stepFlags (storeOf st) (mainOf st) k

theorem lastRowXA_eq (X : HotL) (k : Nat) : lastRowXA st X k = lastRowX st X k := by
  unfold lastRowXA lastRowX
  cases hcid : st.main[k]? with
  | none => simp only [hcid]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simp only [hcid, ho]
    | some o => simp only [hcid, ho, staleHTA_eq A (id_mem_order A ho) X]

/-- `lastRowWithTree` over the cheap general case. -/
def lastRowWithTreeA (st : FState) (X : HotL) (k : Nat) (treeClean : Bool) : List Flag :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Mochi.Forge.Thin.expandT o
      flagList (!(staleHTA st X t).isEmpty)
        (!((keys t).filter fun p => !(match p with
          | [] => treeClean
          | _ :: _ => headClean st p)).isEmpty)
    | none => stepFlags (storeOf st) (mainOf st) k
  | none => stepFlags (storeOf st) (mainOf st) k

theorem lastRowWithTreeA_eq (X : HotL) (k : Nat) (b : Bool) :
    lastRowWithTreeA st X k b = lastRowWithTree st X k b := by
  unfold lastRowWithTreeA lastRowWithTree
  cases hcid : st.main[k]? with
  | none => simp only [hcid]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simp only [hcid, ho]
    | some o =>
      simp only [hcid, ho, staleHTA_eq A (id_mem_order A ho) X]
      rfl

/-- `lastRowCached` over the cheap general case. -/
def lastRowCachedA (st : FState) (X : HotL) (k : Nat) (old : PlaceCache) :
    List Flag × PlaceCache :=
  if rowNeedsTree st k then
    let (tree, next) := flattenCached ⟨(st.head.get treePath).treeOps.toList⟩ old
    (lastRowWithTreeA st X k tree.isSome, next)
  else (lastRowXA st X k, old)

theorem lastRowCachedA_eq (X : HotL) (k : Nat) (old : PlaceCache) :
    lastRowCachedA st X k old = lastRowCached st X k old := by
  unfold lastRowCachedA lastRowCached
  split
  · simp only [lastRowWithTreeA_eq A X k]
  · simp only [lastRowXA_eq A X k]

end

/-! ## The boot step and fold over the cheap row -/

/-- `bootTreeStep` with the cheap row. Only the rows can differ: the state and
the index it carries are computed exactly as before. -/
def bootTreeStepA (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hs : p.1.SnapsHave) (old : PlaceCache) (r : Record Cli.Hash) :
    Except String (Boot × PlaceCache) := do
  let st ← match r with
    | .submit _ => FState.replayHashStep cache p.1 r
    | .land i => do
      let some next := p.1.landShared i hs | throw s!"cannot land change {i}"
      pure { next with log := p.1.log ++ [r] }
  match r with
  | .land i =>
    let a := p.2.1.catchUp st
    let (flags, next) := lastRowCachedA st a.L (st.main.size - 1) old
    pure ((st, a, p.2.2 ++ (rowOf i flags).toArray), next)
  | .submit _ => pure ((st, p.2.1, p.2.2), old)

/-- The state a step reaches does not depend on the rows, so it is the old
state unconditionally. This is what carries the fold's `SnapsHave` argument. -/
theorem bootTreeStepA_state (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hs : p.1.SnapsHave) (old : PlaceCache) (r : Record Cli.Hash) :
    (bootTreeStepA cache p hs old r).map (fun x => x.1.1)
      = (bootSharedStep cache p hs r).map Prod.fst := by
  cases r with
  | submit h =>
    simp only [bootTreeStepA, bootSharedStep]
    cases FState.replayHashStep cache p.1 (.submit h) <;> rfl
  | land i =>
    simp only [bootTreeStepA, bootSharedStep]
    cases p.1.landShared i hs <;> simp [Except.map] <;> rfl

theorem bootTreeStepA_snapsHave (cache : Std.HashMap Cli.Hash ByteArray) {p : Boot}
    (hs : p.1.SnapsHave) (r : Record Cli.Hash) (old : PlaceCache) {q : Boot} {next : PlaceCache}
    (h : bootTreeStepA cache p hs old r = .ok (q, next)) : q.1.SnapsHave := by
  have hst := bootTreeStepA_state cache p hs old r
  rw [h] at hst
  cases hb : bootSharedStep cache p hs r with
  | error e => rw [hb] at hst; exact absurd hst (by simp [Except.map])
  | ok q' =>
    rw [hb] at hst
    simp only [Except.map, Except.ok.injEq] at hst
    have : bootHashStep cache p r = .ok q' := (bootSharedStep_eq cache p hs r) ▸ hb
    have hg := bootHashStep_snapsHave cache hs r this
    rw [← hst] at hg
    exact hg

/-- A step grows the state, and keeps the order and the change map in step. -/
theorem bootTreeStepA_grown (cache : Std.HashMap Cli.Hash ByteArray) {p : Boot}
    (hs : p.1.SnapsHave) (r : Record Cli.Hash) (old : PlaceCache) {q : Boot} {nx : PlaceCache}
    (hm : ∀ c, c ∈ p.1.storeOrder.toList ↔ p.1.changes.contains c = true)
    (h : bootTreeStepA cache p hs old r = .ok (q, nx)) :
    Grown p.1 q.1 ∧ (∀ c, c ∈ q.1.storeOrder.toList ↔ q.1.changes.contains c = true) := by
  cases r with
  | submit hh =>
    simp only [bootTreeStepA, FState.replayHashStep] at h
    cases hdec : cache[hh]?.bind cobjB.decode with
    | none => simp [hdec, bind, Except.bind] at h
    | some o =>
      cases hsub : p.1.submit o with
      | none => simp [hdec, hsub, bind, Except.bind] at h
      | some t =>
        simp only [hdec, hsub, bind, Except.bind] at h
        cases h
        exact ⟨(grown_submit (st' := t) hsub hm).trans (grown_log t _),
          fun c => ordMem_submit (st' := t) hsub hm c⟩
  | land i =>
    simp only [bootTreeStepA] at h
    cases hl : p.1.landShared i hs with
    | none => simp [hl, bind, Except.bind] at h
    | some ns =>
      simp only [hl, bind, Except.bind] at h
      cases h
      have hland : p.1.land i = some ns := by
        rw [← FState.landShared_eq i p.1 hs]; exact hl
      exact ⟨(grown_land (st' := ns) hland).trans (grown_log ns _),
        fun c => ordMem_land (st' := ns) hland hm c⟩

/-- `bootTreeFold` over the cheap row. The `SnapsHave` argument comes from
`bootTreeStepA_snapsHave`, which needs nothing about the rows. -/
def bootTreeFoldA (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave → PlaceCache → Except String Boot
  | [], p, _, _ => .ok p
  | r :: rs, p, hs, old =>
    match hq : bootTreeStepA cache p hs old r with
    | .error e => .error e
    | .ok (q, next) => bootTreeFoldA cache rs q (bootTreeStepA_snapsHave cache hs r old hq) next

/-- The whole fold grows the state it started from. -/
theorem bootTreeFoldA_grown (cache : Std.HashMap Cli.Hash ByteArray) :
    ∀ (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave) (old : PlaceCache) (fin : Boot),
      (∀ c, c ∈ p.1.storeOrder.toList ↔ p.1.changes.contains c = true) →
      bootTreeFoldA cache rs p hs old = .ok fin →
      Grown p.1 fin.1 ∧ (∀ c, c ∈ fin.1.storeOrder.toList ↔ fin.1.changes.contains c = true)
  | [], p, hs, old, fin, hm, h => by
    simp only [bootTreeFoldA, Except.ok.injEq] at h
    cases h
    exact ⟨Grown.refl _, hm⟩
  | r :: rs, p, hs, old, fin, hm, h => by
    simp only [bootTreeFoldA] at h
    split at h
    · cases h
    · next q nx hq =>
      obtain ⟨G1, hm1⟩ := bootTreeStepA_grown cache hs r old hm hq
      obtain ⟨G2, hm2⟩ := bootTreeFoldA_grown cache rs q _ nx fin hm1 h
      exact ⟨G1.trans G2, hm2⟩

/-- A step agrees with the old one once the state it reaches is certified.
The certificate is quantified over the landed state, so the proof never has to
see through the dependent match on `landShared`. -/
theorem bootTreeStepA_eq_land (cache : Std.HashMap Cli.Hash ByteArray) {p : Boot}
    (hs : p.1.SnapsHave) (i : ChangeId) (old : PlaceCache)
    (A : ∀ ns, p.1.landShared i hs = some ns →
      AncOrd { ns with log := p.1.log ++ [Record.land i] }) :
    bootTreeStepA cache p hs old (.land i) = bootTreeStep cache p hs old (.land i) := by
  simp only [bootTreeStepA, bootTreeStep]
  cases hl : p.1.landShared i hs with
  | none =>
    simp only [hl]
    rfl
  | some ns =>
    simp only [hl, pure_bind, lastRowCachedA_eq (A ns hl)]

theorem bootTreeStepA_eq_submit (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hs : p.1.SnapsHave) (h : Cli.Hash) (old : PlaceCache) :
    bootTreeStepA cache p hs old (.submit h) = bootTreeStep cache p hs old (.submit h) := by
  simp only [bootTreeStepA, bootTreeStep]

/-- **The fold agrees with the old one** when the state it ends at is
certified, which is exactly what the daemon's hot gate establishes. -/
theorem bootTreeFoldA_eq (cache : Std.HashMap Cli.Hash ByteArray) :
    ∀ (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave) (old : PlaceCache) (fin : Boot),
      (∀ c, c ∈ p.1.storeOrder.toList ↔ p.1.changes.contains c = true) →
      AncOrd fin.1 →
      bootTreeFoldA cache rs p hs old = .ok fin →
      bootTreeFold cache rs p hs old = .ok fin
  | [], p, hs, old, fin, _, _, h => by
    rw [show bootTreeFold cache [] p hs old = .ok p from rfl]
    rw [show bootTreeFoldA cache [] p hs old = .ok p from rfl] at h
    exact h
  | r :: rs, p, hs, old, fin, hm, A, h => by
    simp only [bootTreeFoldA] at h
    split at h
    · cases h
    · next q nx hq =>
      obtain ⟨_, hm1⟩ := bootTreeStepA_grown cache hs r old hm hq
      obtain ⟨G2, _⟩ := bootTreeFoldA_grown cache rs q _ nx fin hm1 h
      have Aq : AncOrd q.1 := AncOrd.of_grown G2 hm1 A
      have hstep : bootTreeStep cache p hs old r = .ok (q, nx) := by
        cases r with
        | submit hh => rw [← bootTreeStepA_eq_submit cache p hs hh old]; exact hq
        | land i =>
          rw [← bootTreeStepA_eq_land cache hs i old ?_]
          · exact hq
          · intro ns hl
            simp only [bootTreeStepA, hl, bind, Except.bind] at hq
            cases hq
            exact Aq
      simp only [bootTreeFold]
      split
      · next e he => rw [hstep] at he; cases he
      · next qp he =>
        rw [hstep] at he
        cases he
        exact bootTreeFoldA_eq cache rs q _ nx fin hm1 A h

/-- The boot loader that certifies the flag rows from the ancestors the replay
has already built, instead of folding the store order once per landing. -/
def loadRowsAncB (ob lb : ByteArray) : Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootTreeFoldA (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os) {}
  pure (st, rows.toList)

/-- The empty state's order and change map agree. -/
theorem ordMem_default (os : FObjs) :
    ∀ c, c ∈ ({ (default : FState) with objs := os } : FState).storeOrder.toList ↔
      ({ (default : FState) with objs := os } : FState).changes.contains c = true := by
  intro c
  exact (Mochi.Impl.Fast.FState.inv_empty).ordMem c

set_option maxHeartbeats 1000000 in
/-- **The cheap loader gives the old loader's rows** whenever the state it
loads is certified. The prefix is generalised first, so the case analysis acts
on plain variables rather than on destructured projections. -/
theorem loadRowsAncB_eq (ob lb : ByteArray) {st : FState} {rows : List (ChangeId × List Flag)}
    (h : loadRowsAncB ob lb = .ok (st, rows)) (A : AncOrd st) :
    loadRowsTreeB ob lb = .ok (st, rows) := by
  unfold loadRowsAncB at h
  unfold loadRowsTreeB
  generalize hfr : readFramesB ob 0 = fr at h ⊢
  generalize hrr : readRecords Codec.bytes lb.toList = rr at h ⊢
  obtain ⟨objs, oend⟩ := fr
  obtain ⟨rs?, okb⟩ := rr
  simp only [bind, Except.bind] at h ⊢
  by_cases hoe : (oend == ob.size) = true
  · simp only [hoe, Bool.true_eq, if_true] at h ⊢
    cases hbo : buildObjectsHash objs with
    | none => simp only [hbo] at h; exact absurd h (by simp)
    | some os =>
      simp only [hbo] at h
      by_cases hok : okb = true
      · simp only [hok] at h ⊢
        cases hrs : rs? with
        | none => simp only [hrs] at h; exact absurd h (by simp)
        | some rs =>
          simp only [hrs] at h ⊢
          cases hfold : bootTreeFoldA (objectHashCache os.objs) rs
              ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os) {} with
          | error e => simp only [hfold] at h; exact absurd h (by simp)
          | ok fin =>
            simp only [hfold] at h
            have hp := Except.ok.inj h
            have hst : fin.1 = st := congrArg Prod.fst hp
            have A' : AncOrd fin.1 := hst ▸ A
            rw [bootTreeFoldA_eq (objectHashCache os.objs) rs
              ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os) {}
              fin (ordMem_default os) A' hfold]
            exact h
      · simp only [Bool.not_eq_true] at hok
        simp only [hok] at h
        exact absurd h (by simp)
  · simp only [Bool.not_eq_true] at hoe
    simp only [hoe] at h
    exact absurd h (by simp)

/-- The same against the loader the daemon uses when it builds the flags table
on first use. The two canonical loaders are already bridged to `loadRows`, so
the certificate carries across. -/
theorem loadRowsAncB_eq_hash (ob lb : ByteArray) {st : FState} {rows : List (ChangeId × List Flag)}
    (h : loadRowsAncB ob lb = .ok (st, rows)) (A : AncOrd st) :
    loadRowsHashB ob lb = .ok (st, rows) := by
  rw [loadRowsHashB_eq_B, loadRowsB_eq, ← loadRowsTreeB_eq_loadRows]
  exact loadRowsAncB_eq ob lb h A

end Mochi.Impl.Agent

#print axioms Mochi.Impl.Agent.loadRowsAncB_eq
#print axioms Mochi.Impl.Agent.loadRowsAncB_eq_hash
#print axioms Mochi.Impl.Agent.ancOrd_past
#print axioms Mochi.Impl.Agent.AncOrd.of_grown
#print axioms Mochi.Impl.Agent.bootTreeStepA_eq_land
#print axioms Mochi.Impl.Agent.bootTreeFoldA_grown
#print axioms Mochi.Impl.Agent.bootTreeFoldA_eq
#print axioms Mochi.Impl.Agent.staleGenA_eq
