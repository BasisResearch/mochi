import Mochi.Forge.SiteI
import Mochi.Hot.Flags

/-!
# C16-R-scale step 3: the site's landing flags from the kept flags table

`flagsOf st` replays the full store (every op with its past) for the flags of every landing: 55 s
of a 86 s page build on Mochi's store, and more memory than a large store has. mochid keeps
`flagTab (storeOf st) (mainOf st)`, the landings that are not clean with their flags, in
`.mochi-flags` (C27-M (b), `Hot/Flags.lean`: `flagged_replay`, `extendRows_eq`).

* `landings_replay`: the replay's landings are `main`'s, each with `stepFlags`, the flags of
  landing it on the landings before it.
* `stepFlags_shape`: those flags are the engine's `State.flags`, so a clean landing's are
  exactly `[clean]`.
* `landT M rows`: each landing of `M` with its row's flags, or `[clean]`. `landT_tab`: on a
  table that is `st`'s (`TabOK`, as mochid keeps it) and a `main` with no repeated id, it is
  `flagsOf st`; so `siteJT st (some (landT M rows)) = siteJ st` (`siteJT_tab`).
-/

namespace Mochi.Forge.Site

open Mochi Mochi.Impl Mochi.Impl.Indexed Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json

/-! ## The replay's landings, one at a time -/

def landAt (s : IS) (k : Nat) : Option (ChangeId × List Flag) :=
  match s.log[k]? with
  | some e => match e.op with
    | .land i fs => some (i, fs)
    | _ => none
  | none => none

theorem landings_eq_landAt (s : IS) : landings s = (List.range s.version).filterMap (landAt s) := rfl

theorem landAt_insert {s s' : IS} {e} (hl : s'.log = s.log.insert s.version e) {k : Nat}
    (hk : k < s.version) : landAt s' k = landAt s k := by
  unfold landAt
  rw [hl, Std.TreeMap.getElem?_insert]
  have : compare s.version k ≠ .eq := by rw [Ne, Nat.compare_eq_eq]; omega
  simp only [this, ↓reduceIte]

theorem landings_step {s s' : IS} {e} (hv : s'.version = s.version + 1)
    (hl : s'.log = s.log.insert s.version e) :
    landings s' = landings s ++ (landAt s' s.version).toList := by
  rw [landings_eq_landAt, landings_eq_landAt, hv, List.range_succ, List.filterMap_append]
  congr 1
  exact Agent.filterMap_congr' fun k hk => landAt_insert hl (List.mem_range.1 hk)

theorem landings_submit {s s' : IS} {c : Change R} (h : s.submit c = .ok s') : landings s' = landings s := by
  obtain ⟨hv, e, hl, he⟩ := submit_log h
  rw [landings_step hv hl]
  have : landAt s' s.version = none := by
    unfold landAt; rw [hl, Std.TreeMap.getElem?_insert_self]; simp only [he]
  simp [this]

/-- `land_log`, with the flags' shape: the engine records `State.flags`. -/
theorem land_log' {s s' : IS} {i : ChangeId} (h : s.land gate i none = .ok s') :
    s'.version = s.version + 1 ∧ ∃ e, s'.log = s.log.insert s.version e ∧
      ∃ a b, e.op = .land i (State.flags a b) := by
  unfold IState.land IState.landC at h
  simp only [IState.casOk, Bool.not_true, Bool.false_eq_true, ite_false, val_bind, val_op] at h
  split at h
  · simp at h
  · rename_i c hc
    simp only [val_bind, val_op] at h
    by_cases h1 : s.mainSet.contains i = true
    · simp [h1] at h
    simp only [h1, Bool.false_eq_true, ite_false, val_bind] at h
    cases hm : (IState.firstMissing s.mainSet c.deps).val with
    | some d => simp [hm] at h
    | none =>
      simp only [hm, val_bind, val_op] at h
      by_cases h2 : gate.check s.content (repoB.add s.content c) = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false, val_bind, val_op, val_pure,
          Except.ok.injEq] at h
        subst h
        exact ⟨rfl, _, rfl, _, _, rfl⟩
      · simp [h2] at h

theorem landings_land {s s' : IS} {i : ChangeId} (h : s.land gate i none = .ok s') :
    landings s' = landings s ++ [(i, lastFlags s')] := by
  obtain ⟨hv, e, hl, fs, he⟩ := land_log h
  rw [landings_step hv hl, lastFlags_of hv hl he]
  have : landAt s' s.version = some (i, fs) := by
    unfold landAt; rw [hl, Std.TreeMap.getElem?_insert_self]; simp only [he]
  rw [this]; rfl

theorem lastFlags_shape {s s' : IS} {i : ChangeId} (h : s.land gate i none = .ok s') :
    ∃ a b, lastFlags s' = State.flags a b := by
  obtain ⟨hv, e, hl, a, b, he⟩ := land_log' h
  exact ⟨a, b, lastFlags_of hv hl he⟩

theorem landings_init : landings (IState.init : IS) = [] := by
  rw [landings_eq_landAt]
  show (List.range 1).filterMap _ = []
  simp only [List.range_one, List.filterMap_cons, List.filterMap_nil]
  have : landAt (IState.init : IS) 0 = none := by
    unfold landAt IState.init
    rw [Std.TreeMap.getElem?_insert_self]
  rw [this]

theorem landings_submitAll : ∀ (S : List (Change R)) {s s' : IS}, submitAll s S = .ok s' →
    landings s' = landings s
  | [], s, s', h => by cases h; rfl
  | c :: cs, s, s', h => by
    unfold submitAll at h
    cases hc : s.submit c with
    | error e => rw [hc] at h; cases h
    | ok t => rw [hc] at h; dsimp only at h; rw [landings_submitAll cs h, landings_submit hc]

/-- **The replay's landings are `main`'s, each with the flags of landing it on the ones
before it.** -/
theorem landings_replay : ∀ (S : List (Change R)) (M : List ChangeId) {s : IS},
    Agent.replay S M = .ok s → landings s = M.zipIdx.map fun (i, k) => (i, stepFlags S M k) := by
  intro S M
  refine snoc_induction (P := fun M => ∀ {s : IS}, Agent.replay S M = .ok s →
    landings s = M.zipIdx.map fun (i, k) => (i, stepFlags S M k)) ?_ ?_ M
  · intro s h
    unfold Agent.replay at h
    cases h0 : submitAll IState.init S with
    | error e => rw [h0] at h; cases h
    | ok t =>
      rw [h0] at h
      cases h
      rw [landings_submitAll S h0, landings_init]
      rfl
  · intro M i ih s h
    rw [replay_snoc] at h
    cases hM : Agent.replay S M with
    | error e => rw [hM] at h; cases h
    | ok t =>
      rw [hM] at h
      dsimp only at h
      rw [landings_land h, ih hM, List.zipIdx_append, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro ⟨j, k⟩ hm
        have hk : k < M.length := by simpa using (List.mem_zipIdx hm).2.1
        have := stepFlags_take (S := S) (M := M ++ [i]) (m := M.length) hk
        rw [List.take_left] at this
        simp only [this]
      · have : stepFlags S (M ++ [i]) M.length = lastFlags s := by
          unfold stepFlags
          rw [List.take_of_length_le (by simp), replay_snoc, hM]
          dsimp only
          rw [h]
        simp [List.zipIdx_cons, this]

/-! ## A clean landing's flags are `[clean]` -/

theorem flags_clean (a b : Bool) (h : Flag.clean ∈ State.flags a b) : State.flags a b = [Flag.clean] := by
  cases a <;> cases b <;> simp_all [State.flags]

theorem landAll_append : ∀ (A B : List ChangeId) (s : IS),
    landAll s (A ++ B) = match landAll s A with
      | .ok t => landAll t B
      | .error e => .error e
  | [], B, s => by simp only [List.nil_append, landAll]
  | x :: A, B, s => by
    simp only [List.cons_append, landAll]
    cases s.land gate x none with
    | error e => rfl
    | ok t => exact landAll_append A B t

theorem replay_prefix (S : List (Change R)) (A B : List ChangeId) {s : IS} (h : Agent.replay S (A ++ B) = .ok s) :
    ∃ t, Agent.replay S A = .ok t := by
  unfold Agent.replay at h ⊢
  cases h0 : submitAll IState.init S with
  | error e => rw [h0] at h; cases h
  | ok u =>
    rw [h0] at h
    dsimp only at h ⊢
    rw [landAll_append] at h
    cases hA : landAll u A with
    | error e => rw [hA] at h; cases h
    | ok t => exact ⟨t, rfl⟩

/-- On a store and `main` that replay, every landing's flags are the engine's `State.flags`. -/
theorem stepFlags_shape {S : List (Change R)} {M : List ChangeId} {s : IS} (h : Agent.replay S M = .ok s)
    {k : Nat} (hk : k < M.length) : ∃ a b, stepFlags S M k = State.flags a b := by
  have hsplit : M = M.take (k + 1) ++ M.drop (k + 1) := (List.take_append_drop _ _).symm
  rw [hsplit] at h
  obtain ⟨t, ht⟩ := replay_prefix S _ _ h
  have htake : M.take (k + 1) = M.take k ++ [M[k]] := List.take_succ_eq_append_getElem hk
  unfold stepFlags
  rw [ht]
  dsimp only
  rw [htake, replay_snoc] at ht
  cases hM : Agent.replay S (M.take k) with
  | error e => rw [hM] at ht; cases ht
  | ok u =>
    rw [hM] at ht
    dsimp only at ht
    exact lastFlags_shape ht

/-! ## The landings from the table -/

/-- Each landing of `M` with its row's flags, or `[clean]` if it has no row. -/
def landT (M : List ChangeId) (rows : List (ChangeId × List Flag)) : List (ChangeId × List Flag) :=
  M.map fun i => (i, (rows.lookup i).getD [Flag.clean])

theorem rowOf_pos {i : ChangeId} {fs : List Flag} (h : Flag.clean ∈ fs) : Agent.rowOf i fs = [] := by
  simp [Agent.rowOf, h]

theorem rowOf_neg {i : ChangeId} {fs : List Flag} (h : Flag.clean ∉ fs) : Agent.rowOf i fs = [(i, fs)] := by
  simp [Agent.rowOf, h]

theorem lookup_rows_none {i : ChangeId} : ∀ {L : List (ChangeId × List Flag)}, i ∉ L.map (·.1) →
    (L.flatMap fun x => Agent.rowOf x.1 x.2).lookup i = none
  | [], _ => rfl
  | (j, g) :: L, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.flatMap_cons]
    by_cases hc : Flag.clean ∈ g
    · rw [rowOf_pos hc, List.nil_append]; exact lookup_rows_none h.2
    · rw [rowOf_neg hc, List.singleton_append, List.lookup_cons]
      have : (i == j) = false := beq_eq_false_iff_ne.2 h.1
      simp only [this, Bool.false_eq_true, ite_false]
      exact lookup_rows_none h.2

theorem lookup_rows_mem {i : ChangeId} {fs : List Flag} : ∀ {L : List (ChangeId × List Flag)},
    (L.map (·.1)).Nodup → (i, fs) ∈ L →
    (L.flatMap fun x => Agent.rowOf x.1 x.2).lookup i = if Flag.clean ∈ fs then none else some fs
  | [], _, h => by simp at h
  | (j, g) :: L, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      by_cases hc : Flag.clean ∈ fs
      · rw [rowOf_pos hc, List.nil_append, lookup_rows_none hn.1, if_pos hc]
      · rw [rowOf_neg hc, if_neg hc]; simp
    · have hij : i ≠ j := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      by_cases hc : Flag.clean ∈ g
      · rw [rowOf_pos hc, List.nil_append]; exact lookup_rows_mem hn.2 h
      · rw [rowOf_neg hc, List.singleton_append, List.lookup_cons]
        have : (i == j) = false := beq_eq_false_iff_ne.2 hij
        simp only [this, Bool.false_eq_true, ite_false]
        exact lookup_rows_mem hn.2 h

/-- A list of landings with distinct ids and clean flags `[clean]` is rebuilt from its rows. -/
theorem landT_rows (L : List (ChangeId × List Flag)) (hn : (L.map (·.1)).Nodup)
    (hs : ∀ x ∈ L, Flag.clean ∈ x.2 → x.2 = [Flag.clean]) :
    landT (L.map (·.1)) (L.flatMap fun x => Agent.rowOf x.1 x.2) = L := by
  unfold landT
  rw [List.map_map]
  conv => rhs; rw [← List.map_id L]
  apply List.map_congr_left
  intro ⟨i, fs⟩ h
  simp only [Function.comp, id, lookup_rows_mem hn h]
  by_cases hc : Flag.clean ∈ fs
  · simp only [hc, ite_true, Option.getD_none]; exact congrArg (i, ·) (hs _ h hc).symm
  · simp [hc]

theorem zipIdx_fst : ∀ (M : List ChangeId) (n : Nat), (M.zipIdx n).map Prod.fst = M
  | [], _ => rfl
  | x :: M, n => by simp [List.zipIdx_cons, zipIdx_fst M (n + 1)]

theorem map_fst_zipIdx_map (M : List ChangeId) (g : Nat → List Flag) :
    ((M.zipIdx.map fun (x : ChangeId × Nat) => (x.1, g x.2)).map (·.1)) = M := by
  rw [List.map_map]
  show M.zipIdx.map Prod.fst = M
  exact zipIdx_fst M 0

/-- **The table gives the replay's landings**, on a table that is `st`'s (`TabOK`) and a `main`
with no repeated id. -/
theorem landT_tab {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows)
    (hn : (mainOf st).Nodup) : some (landT (mainOf st) rows) = flagsOf st := by
  obtain ⟨⟨s, hs⟩, hr⟩ := hT
  unfold flagsOf
  rw [hs]
  dsimp only
  congr 1
  rw [landings_replay _ _ hs, hr]
  have hL := landT_rows ((mainOf st).zipIdx.map fun (x : ChangeId × Nat) => (x.1, stepFlags (storeOf st) (mainOf st) x.2))
    (by rw [map_fst_zipIdx_map]; exact hn)
    (by
      intro x hx hc
      obtain ⟨⟨i, k⟩, hm, rfl⟩ := List.mem_map.1 hx
      have hk : k < (mainOf st).length := by simpa using (List.mem_zipIdx hm).2.1
      obtain ⟨a, b, he⟩ := stepFlags_shape hs hk
      dsimp only at hc ⊢
      rw [he] at hc ⊢
      exact flags_clean a b hc)
  rw [map_fst_zipIdx_map, List.flatMap_map] at hL
  unfold flagTab
  exact hL

/-- **The site's answer, with the landings' flags from the table.** -/
theorem siteJT_tab {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows)
    (hn : (mainOf st).Nodup) : siteJT st (some (landT (mainOf st) rows)) = siteJ st := by
  rw [landT_tab hT hn, siteJT_eq]

/-! ## `.mochi-flags`, as mochid writes it -/

def flagOfCodeS : Char → Option Flag
  | 'k' => some .clean | 'c' => some .conflicted | 's' => some .stale | _ => none

/-- mochid's `.mochi-flags` (`Mochid.renderKept`): the log length and hash it was kept for, the
number of landings, and the flagged rows. -/
def parseKeptS (t : String) : Option (Nat × UInt64 × Nat × List (ChangeId × List Flag)) := do
  let h :: rest := t.splitOn "\n" | none
  match h.splitOn " " with
  | ["mochi-flags", "1", a, b, c] =>
    let ll ← a.toNat?
    let lh ← b.toNat?
    let m ← c.toNat?
    let rows ← (rest.filter (· != "")).mapM fun r => match r.splitOn " " with
      | [i, f] => do
        let i ← i.toNat?
        let fs ← f.toList.mapM flagOfCodeS
        pure (i, fs)
      | _ => none
    pure (ll, lh.toUInt64, m, rows)
  | _ => none

/-- The kept table, if it was kept for this log (its first `ll` bytes hash as recorded) and for
all of `main`, and `main` repeats no id. -/
def tabFor (log : Bytes) (st : FState) (kept : Option String) : Option (List (ChangeId × List Flag)) :=
  match kept.bind parseKeptS with
  | some (ll, lh, m, rows) =>
    if ll ≤ log.length && hash (log.take ll) == lh && m == (mainOf st).length &&
        nodupGo {} (mainOf st) then some rows else none
  | none => none

/-- The landings' flags: from the kept table if it is this store's, else by replay
(`flagsOf`), or none with `noFlags`. -/
def flagsK (noFlags : Bool) (log : Bytes) (st : FState) (kept : Option String) :
    Option (List (ChangeId × List Flag)) :=
  match tabFor log st kept with
  | some rows => some (landT (mainOf st) rows)
  | none => if noFlags then none else flagsOf st

theorem nodup_of_tabFor {log : Bytes} {st : FState} {kept : Option String} {rows : List (ChangeId × List Flag)}
    (h : tabFor log st kept = some rows) : (mainOf st).Nodup := by
  unfold tabFor at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact (nodupGo_ok _ _ hc.2).1
    · cases h
  · cases h

/-- **The flags are the replay's**: by replay, or from a table that is the store's (`TabOK`, as
mochid keeps it). -/
theorem flagsK_eq (log : Bytes) (st : FState) (kept : Option String)
    (hT : ∀ rows, tabFor log st kept = some rows → TabOK st rows) :
    flagsK false log st kept = flagsOf st := by
  unfold flagsK
  cases h : tabFor log st kept with
  | none => rfl
  | some rows => exact landT_tab (hT rows h) (nodup_of_tabFor h)

/-- `mochi forge site [--no-flags]`, with the kept table. -/
def serveSiteK (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (String.ofList ((siteJT st (flagsK noFlags log st kept)).enc ++ ['\n'])))]

/-- `mochi forge site-inc [--no-flags]`, with the kept table. -/
def serveSiteIncK (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (String.ofList ((siteIncJ st (flagsK noFlags log st kept) prev).enc ++ ['\n'])))]

/-- **`mochi forge site` with a kept table answers as `serveSiteC`**, when the table, if it
matches the log, is the store's. -/
theorem serveSiteK_eq (kept : Option String) (ck log : Bytes) (objs : Option Bytes)
    (hT : ∀ st objLen pending, loadC ck log objs = .ok st objLen pending →
      ∀ rows, tabFor log st kept = some rows → TabOK st rows) :
    serveSiteK false kept ck log objs = serveSiteC ck log objs := by
  unfold serveSiteK serveSiteC serveSite
  cases hl : loadC ck log objs with
  | needObjects => rfl
  | err e => rfl
  | ok st objLen pending =>
    simp only [flagsK_eq log st kept (hT st objLen pending hl), siteJT_eq]
    rfl

end Mochi.Forge.Site
