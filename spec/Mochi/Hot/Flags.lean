import Mochi.Hot.Gate

/-!
# C27-M (b): the flagged landings as a table, one row per landing

`flagged (replay S M)` replays the whole store and `main` to read the flags the
engine's log recorded (on Mochi's store: 50 s and most of `mochi conflicts`'s
19 GB). Those flags are determined landing by landing: the `k`th landing's are
the flags of landing `M[k]` on the replay of `main`'s first `k` landings
(`stepFlags`). `flagTab S M` lists them, keeping the ones that are not clean,
and `flagged_replay` proves it is exactly what the replay's log lists.

So the table can be kept instead of recomputed: `flagTab_take_append` splits it
at any prefix of `main`, so a table kept for `main`'s first `m` landings extends
to `main` by the rows of the new landings (`extendRows`). The row of the last
landing is the flags of the landing report on the hot state (`hotRep`, equal to
`reportDataOn` on a store whose provenance was verified: `lastRow_eq`), so
extending a kept table by the landing just made replays nothing.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Indexed Mochi.Impl.Cli Mochi.Impl.Fast

/-! ## The log, one landing at a time -/

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem snoc_induction {α : Type} {P : List α → Prop} (h0 : P [])
    (hs : ∀ M i, P M → P (M ++ [i])) : ∀ M, P M := by
  intro M
  rw [← List.reverse_reverse M]
  generalize M.reverse = L
  induction L with
  | nil => exact h0
  | cons x L ih => rw [List.reverse_cons]; exact hs _ x ih

/-- The row `flagged` reads off log entry `k`. -/
def flagAt (s : IS) (k : Nat) : Option (ChangeId × List Flag) :=
  match s.log[k]? with
  | some e => match e.op with
    | .land i fs => if Flag.clean ∈ fs then none else some (i, fs)
    | _ => none
  | none => none

theorem flagged_eq_flagAt (s : IS) : flagged s = (List.range s.version).filterMap (flagAt s) := rfl

theorem submit_log {s s' : IS} {c : Change R} (h : s.submit c = .ok s') :
    s'.version = s.version + 1 ∧ ∃ e, s'.log = s.log.insert s.version e ∧ e.op = .submit c.id := by
  unfold IState.submit IState.submitC at h
  simp only [val_bind, val_op] at h
  by_cases h1 : s.changes.contains c.id = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ite_false, val_bind, val_op, val_pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, _, rfl, rfl⟩

theorem land_log {s s' : IS} {i : ChangeId} (h : s.land gate i none = .ok s') :
    s'.version = s.version + 1 ∧ ∃ e, s'.log = s.log.insert s.version e ∧ ∃ fs, e.op = .land i fs := by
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
        exact ⟨rfl, _, rfl, _, rfl⟩
      · simp [h2] at h

theorem flagAt_insert {s s' : IS} {e} (hl : s'.log = s.log.insert s.version e) {k : Nat}
    (hk : k < s.version) : flagAt s' k = flagAt s k := by
  unfold flagAt
  rw [hl, Std.TreeMap.getElem?_insert]
  have : compare s.version k ≠ .eq := by rw [Ne, Nat.compare_eq_eq]; omega
  simp only [this, ↓reduceIte]

theorem flagged_step {s s' : IS} {e} (hv : s'.version = s.version + 1)
    (hl : s'.log = s.log.insert s.version e) :
    flagged s' = flagged s ++ (flagAt s' s.version).toList := by
  rw [flagged_eq_flagAt, flagged_eq_flagAt, hv, List.range_succ, List.filterMap_append]
  congr 1
  · exact filterMap_congr' fun k hk => flagAt_insert hl (List.mem_range.1 hk)

theorem flagged_submit {s s' : IS} {c : Change R} (h : s.submit c = .ok s') : flagged s' = flagged s := by
  obtain ⟨hv, e, hl, he⟩ := submit_log h
  rw [flagged_step hv hl]
  have : flagAt s' s.version = none := by
    unfold flagAt; rw [hl, Std.TreeMap.getElem?_insert_self]; simp only [he]
  simp [this]

theorem lastFlags_of {s s' : IS} {e} (hv : s'.version = s.version + 1)
    (hl : s'.log = s.log.insert s.version e) {i : ChangeId} {fs : List Flag} (he : e.op = .land i fs) :
    lastFlags s' = fs := by
  unfold lastFlags
  rw [hv, Nat.add_sub_cancel, hl, Std.TreeMap.getElem?_insert_self]
  simp only [he]

/-- A landing adds its row to `flagged`, unless it is clean. -/
theorem flagged_land {s s' : IS} {i : ChangeId} (h : s.land gate i none = .ok s') :
    flagged s' = flagged s ++
      (if Flag.clean ∈ lastFlags s' then [] else [(i, lastFlags s')]) := by
  obtain ⟨hv, e, hl, fs, he⟩ := land_log h
  rw [flagged_step hv hl, lastFlags_of hv hl he]
  have : flagAt s' s.version = if Flag.clean ∈ fs then none else some (i, fs) := by
    unfold flagAt; rw [hl, Std.TreeMap.getElem?_insert_self]; simp only [he]
  rw [this]
  by_cases hc : Flag.clean ∈ fs <;> simp [hc]

theorem flagged_init : flagged (IState.init : IS) = [] := by
  rw [flagged_eq_flagAt]
  show (List.range 1).filterMap _ = []
  simp only [List.range_one, List.filterMap_cons, List.filterMap_nil]
  have : flagAt (IState.init : IS) 0 = none := by
    unfold flagAt IState.init
    rw [Std.TreeMap.getElem?_insert_self]
  rw [this]

theorem flagged_submitAll : ∀ (S : List (Change R)) {s s' : IS}, submitAll s S = .ok s' →
    flagged s' = flagged s
  | [], s, s', h => by cases h; rfl
  | c :: cs, s, s', h => by
    unfold submitAll at h
    cases hc : s.submit c with
    | error e => rw [hc] at h; cases h
    | ok t => rw [hc] at h; dsimp only at h; rw [flagged_submitAll cs h, flagged_submit hc]

theorem landAll_snoc : ∀ (M : List ChangeId) (i : ChangeId) (s : IS),
    landAll s (M ++ [i]) = match landAll s M with
      | .ok t => t.land gate i none
      | .error e => .error e
  | [], i, s => by
    simp only [List.nil_append, landAll]
    cases s.land gate i none <;> rfl
  | x :: xs, i, s => by
    simp only [List.cons_append, landAll]
    cases s.land gate x none with
    | error e => rfl
    | ok t => exact landAll_snoc xs i t

theorem replay_snoc (S : List (Change R)) (M : List ChangeId) (i : ChangeId) :
    replay S (M ++ [i]) = match replay S M with
      | .ok t => t.land gate i none
      | .error e => .error e := by
  unfold replay
  cases submitAll IState.init S with
  | error e => rfl
  | ok s => exact landAll_snoc M i s

/-! ## The table -/

/-- The flags of `main`'s `k`th landing: those the engine records landing it on
the replay of the landings before it. -/
def stepFlags (S : List (Change R)) (M : List ChangeId) (k : Nat) : List Flag :=
  match replay S (M.take (k + 1)) with
  | .ok s => lastFlags s
  | .error _ => []

/-- The row of a landing, if it is not clean. -/
def rowOf (i : ChangeId) (fs : List Flag) : List (ChangeId × List Flag) :=
  if Flag.clean ∈ fs then [] else [(i, fs)]

/-- Every landing on `main` that is not clean, with its flags, in `main`'s order. -/
def flagTab (S : List (Change R)) (M : List ChangeId) : List (ChangeId × List Flag) :=
  M.zipIdx.flatMap fun (i, k) => rowOf i (stepFlags S M k)

theorem stepFlags_take {S : List (Change R)} {M : List ChangeId} {m k : Nat} (hk : k < m) :
    stepFlags S (M.take m) k = stepFlags S M k := by
  unfold stepFlags
  rw [List.take_take, Nat.min_eq_left (by omega)]

theorem zipIdx_take_drop (M : List ChangeId) (m : Nat) :
    M.zipIdx = (M.take m).zipIdx ++ (M.drop m).zipIdx (M.take m).length := by
  conv => lhs; rw [← List.take_append_drop m M]
  rw [List.zipIdx_append, Nat.zero_add]

/-- **The table splits at any prefix of `main`.** -/
theorem flagTab_take_append (S : List (Change R)) (M : List ChangeId) (m : Nat) :
    flagTab S M = flagTab S (M.take m) ++
      ((M.drop m).zipIdx (M.take m).length).flatMap fun (i, k) => rowOf i (stepFlags S M k) := by
  unfold flagTab
  rw [zipIdx_take_drop M m, List.flatMap_append]
  congr 1
  apply flatMap_congr'
  intro ⟨i, k⟩ hm
  have hk : k < (M.take m).length := (List.mem_zipIdx' hm).1 |> fun h => by
    simpa using (List.mem_zipIdx hm).2.1
  simp only
  rw [stepFlags_take (by simp at hk; omega)]

theorem flagTab_snoc (S : List (Change R)) (M : List ChangeId) (i : ChangeId) :
    flagTab S (M ++ [i]) = flagTab S M ++ rowOf i (stepFlags S (M ++ [i]) M.length) := by
  have := flagTab_take_append S (M ++ [i]) M.length
  rw [List.take_left, List.drop_left] at this
  rw [this]
  simp [List.zipIdx_cons]

/-- **The table is what the replay's log lists.** -/
theorem flagged_replay : ∀ (S : List (Change R)) (M : List ChangeId) {s : IS},
    replay S M = .ok s → flagged s = flagTab S M := by
  intro S M
  refine snoc_induction (P := fun M => ∀ {s : IS}, replay S M = .ok s → flagged s = flagTab S M) ?_ ?_ M
  · intro s h
    unfold replay at h
    cases h0 : submitAll IState.init S with
    | error e => rw [h0] at h; cases h
    | ok t =>
      rw [h0] at h
      cases h
      rw [flagged_submitAll S h0, flagged_init]
      rfl
  · intro M i ih s h
    rw [replay_snoc] at h
    cases hM : replay S M with
    | error e => rw [hM] at h; cases h
    | ok t =>
      rw [hM] at h
      dsimp only at h
      rw [flagged_land h, ih hM, flagTab_snoc]
      congr 1
      have : stepFlags S (M ++ [i]) M.length = lastFlags s := by
        unfold stepFlags
        rw [List.take_of_length_le (by simp), replay_snoc, hM]
        dsimp only
        rw [h]
      rw [this]
      rfl

/-! ## Keeping the table -/

/-- The table from one replay (`flagged_replay`): how a table is first made. -/
def bootRows (S : List (Change R)) (M : List ChangeId) : List (ChangeId × List Flag) :=
  match replay S M with
  | .ok s => flagged s
  | .error _ => flagTab S M

theorem bootRows_eq (S : List (Change R)) (M : List ChangeId) : bootRows S M = flagTab S M := by
  unfold bootRows
  cases h : replay S M with
  | ok s => exact flagged_replay S M h
  | error e => rfl

/-- The flags of `main`'s `k`th landing when it is the last one: from the
landing report on the hot state (`lastRow_eq`), or by replay if that report
fails (which it does not on a store whose provenance was verified). -/
def lastRow (st : FState) (k : Nat) : List Flag :=
  match (mainOf st)[k]? with
  | some cid =>
    match hotRep st cid with
    | .ok (_, _, r) => r.flags
    | .error _ => stepFlags (storeOf st) (mainOf st) k
  | none => stepFlags (storeOf st) (mainOf st) k

theorem lastRow_eq {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {k : Nat} (hk : k + 1 = (mainOf st).length) :
    lastRow st k = stepFlags (storeOf st) (mainOf st) k := by
  unfold lastRow
  cases hm : (mainOf st)[k]? with
  | none => rfl
  | some cid =>
  dsimp only
  rw [hotRep_eq h hl]
  have hkl : k < (mainOf st).length := by omega
  have hlast : (mainOf st).getLast? = some cid := by
    rw [List.getLast?_eq_getElem?, show (mainOf st).length - 1 = k by omega, hm]
  have hsplit : mainOf st = (mainOf st).dropLast ++ [cid] := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast
    rw [hys]; simp
  unfold reportDataOn
  simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte]
  cases hf : (storeOf st).find? (·.id == cid) with
  | none => rfl
  | some c =>
  dsimp only
  have hid : c.id = cid := by simpa using List.find?_some hf
  unfold landReport
  cases hr : replay (storeOf st) (mainOf st).dropLast with
  | error e => rfl
  | ok s =>
  dsimp only
  cases hland : s.land gate c.id none with
  | error e => rfl
  | ok s' =>
  dsimp only
  unfold stepFlags
  rw [List.take_of_length_le (by omega), hsplit, replay_snoc, hr]
  dsimp only
  rw [← hid, hland]

/-- A table kept for `main`'s first `m` landings, extended to `main`: the last
landing's row from the hot report (`lastRow`), any other new landing's by
replay. -/
def extendRows (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) :
    List (ChangeId × List Flag) :=
  rows ++ (((mainOf st).drop m).zipIdx m).flatMap fun (i, k) =>
    rowOf i (if k + 1 = (mainOf st).length then lastRow st k else stepFlags (storeOf st) (mainOf st) k)

/-- **Extending a kept table gives the table.** -/
theorem extendRows_eq {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {m : Nat} (hm : m ≤ (mainOf st).length) {rows : List (ChangeId × List Flag)}
    (hr : rows = flagTab (storeOf st) ((mainOf st).take m)) :
    extendRows st m rows = flagTab (storeOf st) (mainOf st) := by
  unfold extendRows
  rw [flagTab_take_append (storeOf st) (mainOf st) m, ← hr, List.length_take, Nat.min_eq_left hm]
  congr 1
  apply flatMap_congr'
  intro ⟨i, k⟩ _
  dsimp only
  split
  · rename_i hk; rw [lastRow_eq h hl hk]
  · rfl

/-! ## The conflicts list from the table -/

/-- The table is `st`'s, and `st` replays. -/
def TabOK (st : FState) (rows : List (ChangeId × List Flag)) : Prop :=
  (∃ s, replay (storeOf st) (mainOf st) = .ok s) ∧ rows = flagTab (storeOf st) (mainOf st)

/-- `itemsWith` with the flagged landings from the table. -/
def itemsWithT (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    (treeConflicts src.tree).eraseDups.map (treeItem src) ++
    (dropped src).map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOn src cf S M i fs)

/-- `items` from the table (`itemsT_eq`): no replay. -/
def itemsT (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  itemsWithT rows st (storeOf st)

theorem itemsT_eq {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows) :
    itemsT rows st = items st := by
  obtain ⟨⟨s, hs⟩, hr⟩ := hT
  rw [← itemsWith_eq]
  unfold itemsT itemsWithT itemsWith
  simp only [hs, flagged_replay _ _ hs, hr]

def openOfT (rows : List (ChangeId × List Flag)) (st : FState) (w : String) : List String :=
  match itemsT rows st with
  | .ok its => (its.filter fun it => it.isOpen && it.id.startsWith "L" &&
      (match it.json with
       | .obj fs => match fs.lookup "workspace" with
         | some (.str x) => x == w
         | _ => false
       | _ => false)).map (·.id)
  | .error _ => []

theorem openOfT_eq {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows) (w : String) :
    openOfT rows st w = openOf st w := by
  unfold openOfT openOf; rw [itemsT_eq hT]; rfl

def conflictsActsT (rows : List (ChangeId × List Flag)) (json : Bool) (st : FState) : List Action :=
  match itemsT rows st with
  | .error e => failA json e
  | .ok its =>
    let code := if its.any (·.isOpen) then exitOpen else exitOk
    (if json then
      [outJ (.obj [("ok", .bool true), ("items", .arr (its.map (·.json))),
        ("open", .arr ((its.filter (·.isOpen)).map fun it => .str it.id)), ("exit", .num code)])]
    else if its.isEmpty then [say "nothing to resolve\n"]
    else its.flatMap fun it => it.text.map fun t => say (t ++ "\n")) ++ [.exit code]

theorem conflictsActsT_eq {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows) (json : Bool) :
    conflictsActsT rows json st = conflictsActs json st := by
  unfold conflictsActsT conflictsActs; rw [itemsT_eq hT]; rfl

end Mochi.Impl.Agent
