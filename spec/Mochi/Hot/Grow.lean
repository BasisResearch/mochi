import Mochi.Impl.Fast.LoadAppend
import Mochi.Impl.Fast.Proof.StoreSimLand
import Mochi.Impl.Agent.Expand

/-!
# C27-P4: what a replay keeps

`Grow s s'`: `s'` extends `s`: store order and `main` only grow at the end,
and every stored change keeps its object, its ancestors, its tree ids and its
line ops. Replaying records grows the state (`grow_replays`), so anything
computed from those of an earlier state's changes is still right later (the
flags table built while loading, `Hot/BootRows.lean`).
-/

namespace Mochi.Impl.Fast

open Mochi Mochi.Impl

structure Grow (s s' : FState) : Prop where
  ord : ∃ T, s'.storeOrder.toList = s.storeOrder.toList ++ T
  main : ∃ X, s'.main.toList = s.main.toList ++ X
  chg : ∀ (c : ChangeId) (o : CObj), s.changes[c]? = some o → s'.changes[c]? = some o
  anc : ∀ c : ChangeId, s.changes.contains c = true → s'.env.anc.getD c {} = s.env.anc.getD c {}
  tids : ∀ c : ChangeId, s.changes.contains c = true → s'.treeIds.getD c [] = s.treeIds.getD c []
  lops : ∀ c : ChangeId, s.changes.contains c = true → s'.lineOps.getD c [] = s.lineOps.getD c []

theorem contains_iff_get {s : FState} {c : ChangeId} :
    s.changes.contains c = true ↔ ∃ o, s.changes[c]? = some o := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]

theorem Grow.contains {s s' : FState} (g : Grow s s') {c : ChangeId} (h : s.changes.contains c = true) :
    s'.changes.contains c = true := by
  obtain ⟨o, ho⟩ := contains_iff_get.1 h
  exact contains_iff_get.2 ⟨o, g.chg c o ho⟩

theorem Grow.refl (s : FState) : Grow s s :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Grow.trans {a b c : FState} (g1 : Grow a b) (g2 : Grow b c) : Grow a c := by
  obtain ⟨T1, h1⟩ := g1.ord; obtain ⟨T2, h2⟩ := g2.ord
  obtain ⟨X1, m1⟩ := g1.main; obtain ⟨X2, m2⟩ := g2.main
  refine ⟨⟨T1 ++ T2, by rw [h2, h1, List.append_assoc]⟩, ⟨X1 ++ X2, by rw [m2, m1, List.append_assoc]⟩,
    fun i o h => g2.chg i o (g1.chg i o h), fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
  · rw [g2.anc i (g1.contains h), g1.anc i h]
  · rw [g2.tids i (g1.contains h), g1.tids i h]
  · rw [g2.lops i (g1.contains h), g1.lops i h]

theorem ne_of_fresh {s : FState} {c d : ChangeId} (hf : s.changes.contains d = false)
    (hc : s.changes.contains c = true) : (d == c) = false := by
  apply beq_false_of_ne
  rintro rfl; rw [hf] at hc; cases hc

theorem grow_submit {s s' : FState} {o : CObj} (h : s.submit o = some s') : Grow s s' := by
  have F := submit_facts h
  refine ⟨⟨[o.id], by rw [F.storeOrder]; simp⟩, ⟨[], by rw [F.main]; simp⟩, fun c o' hc => ?_,
    fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have hc' : s.changes.contains c = true := contains_iff_get.2 ⟨o', hc⟩
    rw [F.changes, Std.HashMap.getElem?_insert, ne_of_fresh F.fresh hc']
    simpa using hc
  · rw [F.anc]
    simp only [Env.addChange, Std.HashMap.getD_insert, ne_of_fresh F.fresh hc, Bool.false_eq_true, ↓reduceIte]
  · rw [F.treeIds, Std.HashMap.getD_insert, ne_of_fresh F.fresh hc]; rfl
  · rw [F.lineOps, Std.HashMap.getD_insert, ne_of_fresh F.fresh hc]; rfl

theorem grow_land {s s' : FState} {i : ChangeId} (h : s.land i = some s') : Grow s s' := by
  obtain ⟨o, -, -, -, rfl⟩ := FState.land_facts h
  exact ⟨⟨[], by simp⟩, ⟨[i], by simp⟩, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem grow_log {s s' : FState} (g : Grow s s') (l : List (Record Cli.Hash)) : Grow s { s' with log := l } :=
  ⟨g.ord, g.main, g.chg, g.anc, g.tids, g.lops⟩

theorem grow_replay {s s' : FState} {r : Record Cli.Hash} (h : FState.replay s r = .ok s') : Grow s s' ∧
    s'.log = s.log ++ [r] := by
  cases r with
  | submit hh =>
    unfold FState.replay at h
    cases hg : FObjs.getObj cobjC s.objs hh with
    | none => simp [hg] at h
    | some o =>
      simp only [hg] at h
      cases hs : FState.submit o s with
      | none => simp [hs] at h
      | some s1 =>
        simp only [hs] at h
        cases h
        exact ⟨grow_log (grow_submit hs) _, rfl⟩
  | land c =>
    simp only [FState.replay] at h
    cases hl : FState.land c s with
    | none => simp [hl] at h
    | some s1 =>
      simp only [hl] at h
      cases h
      exact ⟨grow_log (grow_land hl) _, rfl⟩

theorem grow_replays : ∀ (rs : List (Record Cli.Hash)) {s s' : FState},
    rs.foldlM FState.replay s = .ok s' → Grow s s'
  | [], s, s', h => by cases h; exact Grow.refl s
  | r :: rs, s, s', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s1 h1
      exact (grow_replay h1).1.trans (grow_replays rs h)

theorem replays_log : ∀ (rs : List (Record Cli.Hash)) {s s' : FState},
    rs.foldlM FState.replay s = .ok s' → s'.log = s.log ++ rs
  | [], s, s', h => by cases h; simp
  | r :: rs, s, s', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s1 h1
      rw [replays_log rs h, (grow_replay h1).2]; simp

/-- The part of `FState.Inv` the growth lemmas use; it does not mention the
object store. -/
structure GInv (s : FState) : Prop where
  ordMem : ∀ c, c ∈ s.storeOrder.toList ↔ s.changes.contains c = true
  chgId : ∀ (c : ChangeId) (o : CObj), s.changes[c]? = some o → o.id = c
  ancReg : ∀ (c a : ChangeId), a ∈ s.env.anc.getD c {} → s.changes.contains a = true
  mainReg : ∀ c ∈ s.main.toList, s.changes.contains c = true

theorem FState.Inv.g {s : FState} (I : s.Inv) : GInv s :=
  ⟨I.ordMem, I.chgId, I.ancReg, I.mainReg⟩

theorem GInv.withObjs {s : FState} (I : GInv s) (os : FObjs) : GInv { s with objs := os } :=
  ⟨I.ordMem, I.chgId, I.ancReg, I.mainReg⟩

theorem flatMap_congr_mem {α β} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- A stored change's base keys are kept. -/
theorem Grow.base {s t : FState} (I : GInv s) (g : Grow s t) {c : ChangeId} (hc : s.changes.contains c = true) :
    t.base c = s.base c := by
  funext p
  have hA : ∀ a ∈ (s.env.anc.getD c {}).toList, s.changes.contains a = true :=
    fun a ha => I.ancReg c a (Std.TreeSet.mem_toList.1 ha)
  cases p with
  | nil =>
    simp only [FState.base]
    rw [g.anc c hc]
    congr 1
    exact flatMap_congr_mem fun a ha => g.tids a (hA a ha)
  | cons k ks =>
    simp only [FState.base]
    rw [g.anc c hc]
    congr 1
    exact flatMap_congr_mem fun a ha => by
      simp only [FState.lineIds]; rw [g.lops a (hA a ha)]

end Mochi.Impl.Fast

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

theorem filterMap_congr_mem {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      filterMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **The expanded store only grows at the end.** -/
theorem storeOfF_grow {s t : FState} (I : GInv s) (g : Grow s t) : ∃ T, storeOfF t = storeOfF s ++ T := by
  obtain ⟨T, hT⟩ := g.ord
  refine ⟨T.filterMap fun c => t.changes[c]?.map (expandF t), ?_⟩
  unfold storeOfF
  rw [hT, List.filterMap_append]
  congr 1
  apply filterMap_congr_mem
  intro c hc
  obtain ⟨o, ho⟩ := contains_iff_get.1 ((I.ordMem c).1 hc)
  rw [g.chg c o ho, ho]
  simp only [Option.map_some, Option.some.injEq]
  unfold expandF
  rw [I.chgId c o ho, g.base I ((I.ordMem c).1 hc)]

end Mochi.Impl.Agent
