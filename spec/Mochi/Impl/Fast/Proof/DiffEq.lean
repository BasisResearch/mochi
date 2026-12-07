import Mochi.Impl.Fast.Diff

/-!
# The fast line diff is the reference line diff

Helpers for `diffLinesF_eq` and `diffLines_pasts` (`Fast/LinesRefine.lean`).
-/

namespace Mochi.Impl.Fast.DiffProof

open Mochi.Lines Mochi.Impl

/-! ## `validPairsF` = `validPairs` -/

theorem validPairsF_head {a b : Array Bytes} {p : Nat × Nat} {rest : List (Nat × Nat)}
    (h : validPairsF a b (p :: rest) = true) : ∀ q ∈ rest, p.1 < q.1 ∧ p.2 < q.2 := by
  induction rest generalizing p with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := r
    rw [validPairsF] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hlt⟩, hr⟩ := h
    have hrs := ih hr
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hlt
    · have := hrs q hq
      simp only at this ⊢
      omega

theorem validPairsF_eq (a b : List Bytes) (l : List (Nat × Nat)) :
    validPairsF a.toArray b.toArray l = validPairs a b l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have hh := validPairsF_head h
      obtain ⟨i, j⟩ := p
      simp only [validPairsF, Bool.and_eq_true, List.getElem?_toArray] at h
      simp only [validPairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ← ih]
      exact ⟨⟨h.1.1, fun q hq => by simpa using hh q hq⟩, h.2⟩
    · intro h
      obtain ⟨i, j⟩ := p
      simp only [validPairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ← ih] at h
      simp only [validPairsF, Bool.and_eq_true, List.getElem?_toArray]
      refine ⟨⟨h.1.1, ?_⟩, h.2⟩
      cases rest with
      | nil => rfl
      | cons r rs =>
        obtain ⟨i', j'⟩ := r
        have := h.1.2 (i', j') (by simp)
        simpa using this

theorem validPairs_nodup {a b : List Bytes} : ∀ {l : List (Nat × Nat)},
    validPairs a b l = true → (l.map (·.2)).Nodup
  | [], _ => List.nodup_nil
  | (i, j) :: rest, h => by
    simp only [validPairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨?_, validPairs_nodup h.2⟩
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨q, hq, hqj⟩ := hm
    have := (h.1.2 q hq).2
    omega

/-! ## `keepMapF` = `keepMap` on pairs with distinct second coordinates -/

theorem keepFold (ids : Array OpId) (n : Nat) : ∀ (rest : List (Nat × Nat)) (acc : Array (Option OpId)),
    acc.size = n → (rest.map (·.2)).Nodup → (∀ p ∈ rest, p.2 < n → acc[p.2]? = some none) →
    (rest.foldl (keepStep ids n) acc).size = n ∧
    ∀ j < n, (rest.foldl (keepStep ids n) acc)[j]? =
      some (match rest.find? (·.2 == j) with | some (i, _) => ids[i]? | none => acc[j]?.join)
  | [], acc, hs, _, _ => by
    refine ⟨hs, fun j hj => ?_⟩
    have : j < acc.size := by omega
    simp [Array.getElem?_eq_getElem this]
  | (i, j0) :: rest, acc, hs, hnd, hnone => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hj0, hnd⟩ := hnd
    simp only [List.foldl_cons]
    by_cases hlt : j0 < n
    · have h0 := hnone (i, j0) (by simp) hlt
      have hstep : keepStep ids n acc (i, j0) = acc.set! j0 ids[i]? := by
        simp only [keepStep, getElem!_def, h0, hlt, decide_true, Bool.and_self, ite_true]
      rw [hstep]
      have hs' : (acc.set! j0 ids[i]?).size = n := by simp [hs]
      have hne : ∀ p ∈ rest, p.2 ≠ j0 := fun p hp he => hj0 ⟨p, hp, he⟩
      obtain ⟨h1, h2⟩ := keepFold ids n rest (acc.set! j0 ids[i]?) hs' hnd (fun p hp hpn => by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg (Ne.symm (hne p hp))]
        exact hnone p (by simp [hp]) hpn)
      refine ⟨h1, fun j hj => ?_⟩
      rw [h2 j hj]
      by_cases hjj : j0 = j
      · subst hjj
        have hfind : rest.find? (·.2 == j0) = none := by
          rw [List.find?_eq_none]
          intro p hp
          simpa using hne p hp
        simp [hfind, Array.set!_eq_setIfInBounds, hs, hlt]
      · have hb : ((i, j0).2 == j) = false := by simpa using hjj
        rw [List.find?_cons, hb]
        cases rest.find? (·.2 == j) with
        | some q => rfl
        | none => simp [Array.set!_eq_setIfInBounds, hjj]
    · have hstep : keepStep ids n acc (i, j0) = acc := by
        simp [keepStep, hlt]
      rw [hstep]
      obtain ⟨h1, h2⟩ := keepFold ids n rest acc hs hnd (fun p hp hpn => hnone p (by simp [hp]) hpn)
      refine ⟨h1, fun j hj => ?_⟩
      rw [h2 j hj]
      have hjj : j0 ≠ j := by omega
      have hb : ((i, j0).2 == j) = false := by simpa using hjj
      rw [List.find?_cons, hb]

theorem keepMapF_toList (pairs : List (Nat × Nat)) (ids : List OpId) (n : Nat)
    (hnd : (pairs.map (·.2)).Nodup) :
    (keepMapF pairs ids.toArray n).toList = keepMap pairs ids n := by
  obtain ⟨h1, h2⟩ := keepFold ids.toArray n pairs (Array.replicate n none) (by simp) hnd
    (fun p _ hp => by simp [hp])
  apply List.ext_getElem?
  intro j
  unfold keepMapF
  by_cases hj : j < n
  · have := h2 j hj
    simp [keepMap, hj, this]
    cases List.find? (fun x => x.snd == j) pairs with
    | none => rfl
    | some q => rfl
  · simp [keepMap, hj]
    omega

/-! ## `nextKeptF` -/

theorem nextFold (l : List (Option OpId)) : ∀ k,
    (l.foldr nextStep [])[k]? =
    if k < l.length then some ((l.drop k).findSome? id) else none := by
  induction l with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    cases k with
    | zero =>
      simp only [List.foldr_cons, nextStep, List.getElem?_cons_zero, List.length_cons, Nat.zero_lt_succ,
        ite_true, List.drop_zero, List.findSome?_cons, id]
      cases x with
      | some z => rfl
      | none =>
        simp only [Option.some.injEq]
        have := ih 0
        rw [List.head?_eq_getElem?, this]
        cases xs with
        | nil => rfl
        | cons _ _ => simp
    | succ k =>
      simp only [List.foldr_cons, nextStep, List.getElem?_cons_succ, List.length_cons, List.drop_succ_cons]
      rw [ih k]
      simp

theorem nextKeptF_get (km : Array (Option OpId)) (k : Nat) :
    (match (nextKeptF km)[k]? with | some (some z) => some z | _ => none) =
      (km.toList.drop k).findSome? id := by
  unfold nextKeptF
  rw [← Array.foldr_toList, List.getElem?_toArray, nextFold]
  by_cases hk : k < km.toList.length
  · simp only [hk, ite_true]
    cases (km.toList.drop k).findSome? id <;> rfl
  · simp only [hk, ite_false]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

/-! ## The kept set -/

theorem keptFold (ids : List OpId) (x : OpId) : ∀ (pairs : List (Nat × Nat)) (s : Std.HashSet OpId),
    (pairs.foldl (keptStep ids.toArray) s).contains x =
      (s.contains x || (pairs.filterMap fun (i, _) => ids[i]?).contains x)
  | [], s => by simp
  | (i, j) :: rest, s => by
    rw [List.foldl_cons, keptFold ids x rest]
    simp only [keptStep, List.getElem?_toArray, List.filterMap_cons]
    cases ids[i]? with
    | none => rfl
    | some y =>
      simp only [Std.HashSet.contains_insert, List.contains_cons]
      have hc : (y == x) = (x == y) := BEq.comm
      rw [hc]
      cases (x == y) <;> cases s.contains x <;> simp

/-! ## The delete loop -/

theorem delLoop_eq (keptS : Std.HashSet OpId) (kept : List OpId)
    (hk : ∀ x, keptS.contains x = kept.contains x) : ∀ (xs : List OpId) ops past n,
    (delLoopF keptS xs ops n).1.toList = ops.toList ++ (delOps kept xs past n).1.map (fun o => (o.id, o.raw)) ∧
    (delLoopF keptS xs ops n).2 = (delOps kept xs past n).2.2
  | [], ops, past, n => by simp [delLoopF, delOps]
  | x :: xs, ops, past, n => by
    by_cases hx : kept.contains x = true
    · have hx' : keptS.contains x = true := by rw [hk]; exact hx
      simp only [delLoopF, delOps, hx, hx', ite_true]
      exact delLoop_eq keptS kept hk xs ops past n
    · have hx' : keptS.contains x = false := by rw [hk]; simpa using hx
      have hxf : kept.contains x = false := by simpa using hx
      simp only [delLoopF, delOps, hxf, hx', Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2⟩ := delLoop_eq keptS kept hk xs (ops.push (n, .del x)) (past ++ [n]) (n + 1)
      refine ⟨?_, h2⟩
      rw [h1]
      simp

/-! ## The insert loop -/

theorem insLoop_eq (kmA nkA : Array (Option OpId)) (km : List (Option OpId)) (hkm : kmA.toList = km)
    (hnk : ∀ k, (match nkA[k]? with | some (some z) => some z | _ => none) = (km.drop k).findSome? id) :
    ∀ (ys : List Bytes) j (doc : List OpId) past ops texts n,
    (insLoopF kmA nkA j ys doc.getLast? ops texts n).1.toList =
        ops.toList ++ (insOps km j ys doc past n).1.map (fun o => (o.id, o.raw)) ∧
    (insLoopF kmA nkA j ys doc.getLast? ops texts n).2.1.toList =
        texts.toList ++ (insOps km j ys doc past n).2.1 ∧
    (insLoopF kmA nkA j ys doc.getLast? ops texts n).2.2 = (insOps km j ys doc past n).2.2
  | [], j, doc, past, ops, texts, n => by simp [insLoopF, insOps]
  | y :: ys, j, doc, past, ops, texts, n => by
    have hget : kmA[j]! = (km[j]?).join := by
      rw [← hkm, getElem!_def, Array.getElem?_toList]
      cases kmA[j]? <;> rfl
    cases hj : km[j]? with
    | some o =>
      cases o with
      | some x =>
        have hA : kmA[j]! = some x := by rw [hget, hj]; rfl
        simp only [insLoopF, insOps, hA, hj]
        have := insLoop_eq kmA nkA km hkm hnk ys (j + 1) (doc ++ [x]) past ops texts n
        simpa using this
      | none =>
        have hA : kmA[j]! = none := by rw [hget, hj]; rfl
        simp only [insLoopF, insOps, hA, hj]
        have hd := hnk (j + 1)
        have ih := insLoop_eq kmA nkA km hkm hnk ys (j + 1) (doc ++ [n]) (past ++ [n])
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at ih
        rcases hw : nkA[j + 1]? with _ | _ | z <;> simp only [hw] at hd ⊢ <;> rw [← hd] <;> simp [ih]
        all_goals (cases doc.getLast? <;> rfl)
    | none =>
      have hA : kmA[j]! = none := by rw [hget, hj]; rfl
      simp only [insLoopF, insOps, hA, hj]
      have hd := hnk (j + 1)
      have ih := insLoop_eq kmA nkA km hkm hnk ys (j + 1) (doc ++ [n]) (past ++ [n])
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at ih
      rcases hw : nkA[j + 1]? with _ | _ | z <;> simp only [hw] at hd ⊢ <;> rw [← hd] <;> simp [ih]
      all_goals (cases doc.getLast? <;> rfl)

/-! ## Pasts -/

/-- Each op's past is `past` plus the ids of the ops before it. -/
def PastOK (past : List Nat) (ops : List Op) : Prop :=
  ∀ k (h : k < ops.length), ops[k].past = past ++ (ops.take k).map (·.id)

theorem pastOK_nil (past : List Nat) : PastOK past [] := fun _ h => absurd h (by simp)

theorem pastOK_cons {past : List Nat} {o : Op} {os : List Op} (h0 : o.past = past)
    (h : PastOK (past ++ [o.id]) os) : PastOK past (o :: os) := by
  intro k hk
  cases k with
  | zero => simpa using h0
  | succ k =>
    have := h k (by simpa using hk)
    simp [this]

theorem pastOK_append {past : List Nat} {A B : List Op} (hA : PastOK past A)
    (hB : PastOK (past ++ A.map (·.id)) B) : PastOK past (A ++ B) := by
  intro k hk
  by_cases hkA : k < A.length
  · rw [List.getElem_append_left hkA, hA k hkA, List.take_append_of_le_length (by omega)]
  · have hk' : k - A.length < B.length := by simp at hk; omega
    rw [List.getElem_append_right (by omega), hB _ hk']
    have : k = A.length + (k - A.length) := by omega
    conv => rhs; rw [this, List.take_length_add_append]
    simp

theorem delOps_past (kept : List OpId) : ∀ (xs : List OpId) past n,
    (delOps kept xs past n).2.1 = past ++ (delOps kept xs past n).1.map (·.id) ∧
    PastOK past (delOps kept xs past n).1
  | [], past, n => by simp [delOps, pastOK_nil]
  | x :: xs, past, n => by
    by_cases hx : kept.contains x = true
    · simp only [delOps, hx, ite_true]
      exact delOps_past kept xs past n
    · simp only [delOps, hx, Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2⟩ := delOps_past kept xs (past ++ [n]) (n + 1)
      exact ⟨by simp [h1], pastOK_cons rfl h2⟩

theorem insOps_past (km : List (Option OpId)) : ∀ (ys : List Bytes) j doc past n,
    PastOK past (insOps km j ys doc past n).1
  | [], j, doc, past, n => by simp [insOps, pastOK_nil]
  | y :: ys, j, doc, past, n => by
    cases hj : km[j]? with
    | some o =>
      cases o with
      | some x =>
        simp only [insOps, hj]
        exact insOps_past km ys (j + 1) (doc ++ [x]) past n
      | none =>
        simp only [insOps, hj]
        exact pastOK_cons rfl (insOps_past km ys (j + 1) (doc ++ [n]) (past ++ [n]) (n + 1))
    | none =>
      simp only [insOps, hj]
      exact pastOK_cons rfl (insOps_past km ys (j + 1) (doc ++ [n]) (past ++ [n]) (n + 1))

theorem diffLines_pastOK (base : List Nat) (old : List (OpId × Bytes)) (new : List Bytes) (next : Nat) :
    PastOK base (diffLines base old new next).1 := by
  simp only [diffLines]
  refine pastOK_append (delOps_past _ _ _ _).2 ?_
  rw [← (delOps_past _ _ base next).1]
  exact insOps_past _ _ _ _ _ _

theorem diffLines_pasts' (base : List Nat) (old : List (OpId × Bytes)) (new : List Bytes) (next : Nat) :
    ∀ k (h : k < (diffLines base old new next).1.length),
      ((diffLines base old new next).1[k]).past = base ++ ((diffLines base old new next).1.take k).map (·.id) :=
  diffLines_pastOK base old new next

/-! ## The main equality -/

theorem diffLinesF_eq' (base : List Nat) (old : List (OpId × Bytes)) (new : List Bytes) (next : Nat) :
    (diffLinesF old new next).1.toList = (diffLines base old new next).1.map (fun o => (o.id, o.raw)) ∧
    (diffLinesF old new next).2.1.toList = (diffLines base old new next).2.1 ∧
    (diffLinesF old new next).2.2 = (diffLines base old new next).2.2 := by
  simp only [diffLinesF, diffLines, validPairsF_eq]
  generalize hp : (if validPairs (old.map (·.2)) new (lcsPairs (old.map (·.2)) new) = true then
    lcsPairs (old.map (·.2)) new else []) = pairs
  have hv : validPairs (old.map (·.2)) new pairs = true := by
    rw [← hp]; split
    · assumption
    · rfl
  generalize old.map (·.1) = ids
  have hk : ∀ x, (pairs.foldl (keptStep ids.toArray) ∅).contains x =
      (pairs.filterMap (fun x => ids[x.fst]?)).contains x := by
    intro x; rw [keptFold]; simp
  obtain ⟨hd1, hd2⟩ := delLoop_eq _ _ hk ids #[] base next
  have hkm := keepMapF_toList pairs ids new.length (validPairs_nodup hv)
  obtain ⟨i1, i2, i3⟩ := insLoop_eq (keepMapF pairs ids.toArray new.length)
    (nextKeptF (keepMapF pairs ids.toArray new.length)) (keepMap pairs ids new.length) hkm
    (fun k => by rw [nextKeptF_get, hkm]) new 0 []
    (delOps (pairs.filterMap (fun x => ids[x.fst]?)) ids base next).2.1
    (delLoopF (pairs.foldl (keptStep ids.toArray) ∅) ids #[] next).1 #[]
    (delLoopF (pairs.foldl (keptStep ids.toArray) ∅) ids #[] next).2
  simp only [List.getLast?_nil] at i1 i2 i3
  rw [hd2] at i1 i2 i3 ⊢
  refine ⟨?_, ?_, i3⟩
  · rw [i1, hd1]; simp
  · rw [i2]; simp

end Mochi.Impl.Fast.DiffProof
