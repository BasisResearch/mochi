import Mochi.Hot.Flags
import Mochi.Hot.StoreOrd

/-!
# C27-P4: a landing's stale witnesses from the index, for any base

`staleH` finds a landing's stale witnesses from the writers index when the
landing is based on a linear prefix of `main`; otherwise it falls back to
`staleByF` on the whole thin store, a scan of every change (on production's
store, 80 of the 85 s it takes to make the flags table one landing at a time).

`staleByG get ix Q spos c` takes the candidates from the index (the writers of
what `c` read), keeps those that satisfy `Q`, and expands only them;
`staleByG_eq`: it is the store filtered by `Q`, then the witnesses.
`staleByF` is that with `Q` = "landed, not `c`, not in `c`'s past"
(`staleByF_filter`), and the past is `pastOf` (`reachB_pastOf`), so
`staleGen` gives `staleByF`'s answer without the scan (`staleGen_eq`).
`staleHT` is `staleH` on the thin change with `staleGen` as its fallback
(`staleHT_eq`), and reads the index only through its lookups (`HotIx.Agree`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-! ## Candidates from the index -/

/-- The stale witnesses of `c` among the changes the index lists as writers of
what `c` read and that satisfy `Q`, in store order. -/
def staleByG (get : ChangeId → Option (Change R)) (ix : Path → List ChangeId)
    (Q : ChangeId → Bool) (spos : ChangeId → Nat) (c : Change R) : List (ChangeId × List Path) :=
  let ids : Std.HashSet ChangeId := ({} : Std.HashSet ChangeId).insertMany (c.reads.flatMap ix)
  let C := (ids.toList.filter Q).filterMap get
  (C.mergeSort fun a b => decide (spos a.id ≤ spos b.id)).filterMap (witness c)

theorem staleByG_eq {S : List (Change R)} {c : Change R}
    {get : ChangeId → Option (Change R)} {ix : Path → List ChangeId}
    {spos : ChangeId → Nat} (Q : ChangeId → Bool)
    (hget : ∀ i c', get i = some c' ↔ c' ∈ S ∧ c'.id = i)
    (hix : ∀ p i, i ∈ ix p ↔ ∃ c' ∈ S, c'.id = i ∧ p ∈ c'.writes)
    (hspos : S.Pairwise (fun a b => spos a.id < spos b.id)) :
    staleByG get ix Q spos c = (S.filter fun c' => Q c'.id).filterMap (witness c) := by
  let ov : Change R → Bool := fun c' => decide (c.reads.filter (· ∈ c'.writes) ≠ [])
  have hov : (S.filter fun c' => Q c'.id).filterMap (witness c) =
      (S.filter fun c' => Q c'.id && ov c').filterMap (witness c) := by
    rw [List.filterMap_filter, List.filterMap_filter]
    apply filterMap_congr'
    intro x _
    by_cases h : c.reads.filter (· ∈ x.writes) ≠ []
    · have hx : ∃ y, y ∈ c.reads ∧ y ∈ x.writes := by
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h
        exact ⟨y, by simpa using List.mem_filter.1 hy⟩
      simp [ov, hx]
    · simp only [ov, h, decide_false, Bool.and_false]
      simp only [witness, h, ↓reduceIte, ite_self]
  rw [hov]
  unfold staleByG
  dsimp only
  congr 1
  have hid : ∀ i c', get i = some c' → c'.id = i := fun i c' h => ((hget i c').1 h).2
  refine sorted_candidates (fun a => spos a.id) hspos ?_ (fun c' => Q c'.id && ov c') ?_
  · refine List.Pairwise.filterMap (R := fun a b : ChangeId => (a == b) = false) get
      (fun a b hab x hx y hy => ?_) ?_
    · intro e; subst e
      have h1 := hid a x hx; have h2 := hid b x hy
      rw [← h1, h2] at hab; simp at hab
    · exact Std.HashSet.distinct_toList.sublist List.filter_sublist
  · intro a
    simp only [List.mem_filterMap, List.mem_filter, mem_ids, List.mem_flatMap, Bool.and_eq_true, ov]
    constructor
    · rintro ⟨i, ⟨⟨p, hp, hi⟩, hq⟩, hg⟩
      obtain ⟨haS, rfl⟩ := (hget _ a).1 hg
      obtain ⟨c', hc', he, hw⟩ := (hix p a.id).1 hi
      refine ⟨haS, hq, ?_⟩
      have := (hget a.id c').2 ⟨hc', he⟩
      rw [hg] at this; cases this
      simp only [decide_eq_true_eq]
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, by simpa using hw⟩)
    · rintro ⟨haS, hq, hr⟩
      simp only [decide_eq_true_eq] at hr
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hr
      obtain ⟨hp, hw⟩ := List.mem_filter.1 hp
      exact ⟨a.id, ⟨⟨p, hp, (hix p a.id).2 ⟨a, haS, rfl, by simpa using hw⟩⟩, hq⟩,
        (hget a.id a).2 ⟨haS, rfl⟩⟩

/-- `staleByF` is the store filtered by "landed, not `c`, not in `c`'s past",
then the witnesses. -/
theorem staleByF_filter (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleByF S M c = (S.filter fun c' => decide (c'.id ∈ M) && decide (c'.id ≠ c.id) &&
      !reachB (depPairs S) c.id c'.id).filterMap (witness c) := by
  unfold staleByF
  rw [List.filterMap_filter, List.filterMap_filter]
  apply filterMap_congr'
  intro x _
  by_cases hm : x.id ∈ M
  · by_cases hne : x.id ≠ c.id
    · by_cases hr : reachB (depPairs S) c.id x.id = false
      · simp only [hm, hne, hr, decide_true, Bool.true_and, Bool.not_false,
          ↓reduceIte, witness, ne_eq, not_false_eq_true, and_true]
      · have hr' : reachB (depPairs S) c.id x.id = true := by simpa using hr
        simp [hm, hne, hr']
    · simp [hm, hne]
  · simp [hm]

/-! ## The fallback without the scan -/

/-- The hot index as lookups, however they are kept. -/
structure HotL where
  ix : Path → List ChangeId
  spos : ChangeId → Nat
  mpos : ChangeId → Nat
  lin : Array Bool

/-- The lookups answer as the index of `st` (`HotIx.build`) does. -/
structure HotL.Agree (X : HotL) (st : FState) : Prop where
  ix : ∀ p, X.ix p = (HotIx.build st).ix.getD p []
  spos : ∀ i, X.spos i = (HotIx.build st).spos.getD i 0
  mpos : ∀ i, X.mpos i = (HotIx.build st).mpos.getD i 0
  lin : X.lin = (HotIx.build st).lin

/-- The stale witnesses of `t`, the last landing of `st`, whatever its base: the
writers of what it read that landed before it and are not in its past. -/
def staleGen (st : FState) (X : HotL) (t : Change R) : List (ChangeId × List Path) :=
  let past := pastOf (depsOf st) st.storeOrder.toList t.id
  staleByG (ixGet st) X.ix
    (fun i => st.mainSet.contains i && i != t.id && !past.contains i) X.spos t

/-- The change `changeOf` finds is stored under its id. -/
theorem changeOf_mem {st : FState} (I : st.Inv) {cid : ChangeId} {c : Change R}
    (hc : changeOf st cid = some c) : cid ∈ st.storeOrder.toList ∧ c.id = cid := by
  unfold changeOf at hc
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hc
  have hf := List.find?_some ho
  have hm := List.mem_of_find?_eq_some ho
  obtain ⟨i, hi, hoi⟩ := List.mem_filterMap.1 hm
  have hid : o.id = i := I.chgId i o hoi
  have hoc : o.id = cid := by simpa using hf
  refine ⟨hoc ▸ hid ▸ hi, ?_⟩
  show (expandF st o).id = cid
  unfold expandF; exact hoc

theorem staleGen_eq {d rd : Cli.Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {X : HotL} (hX : X.Agree st) {cid : ChangeId}
    (hlast : (mainOf st).getLast? = some cid) {c : Change R} (hc : changeOf st cid = some c) :
    staleGen st X (Forge.Thin.thin c) =
      staleByF (Forge.Thin.storeOfT st) (mainOf st).dropLast (Forge.Thin.thin c) := by
  obtain ⟨st₁, cs₁, hl₁, -, -, I, -, -⟩ := twin_inv h
  rw [hl] at hl₁; cases hl₁
  obtain ⟨cs, -, hb, -, -, -, hMcs⟩ := storeOf_twin h hl
  have hnd : (mainOf st).Nodup := by rw [hMcs]; exact (built_inv hb).1.main
  obtain ⟨hcO, hcid⟩ := changeOf_mem I hc
  have htid : (Forge.Thin.thin c).id = cid := hcid
  rw [staleByF_filter]
  unfold staleGen
  dsimp only
  rw [staleByG_eq _ (fun i c' => ixGet_iff I)
    (fun p i => by rw [hX.ix p]; exact writersIx_iff I)
    (by
      have := storePos_pairwise I
      refine this.imp ?_
      intro a b hab
      rw [hX.spos a.id, hX.spos b.id]; exact hab)]
  congr 1
  apply List.filter_congr
  intro c' _
  rw [htid, ← reachB_pastOf h hl hcO c'.id]
  congr 1
  -- landed before `cid` ↔ on `main` but not `cid`
  have hmain : mainOf st = (mainOf st).dropLast ++ [cid] := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast; rw [hys]; simp
  have hms : st.mainSet.contains c'.id = decide (c'.id ∈ mainOf st) := by
    by_cases hm : c'.id ∈ mainOf st
    · rw [decide_eq_true hm]; exact (I.mainSet c'.id).2 hm
    · rw [decide_eq_false hm]
      cases hq : st.mainSet.contains c'.id
      · rfl
      · exact absurd ((I.mainSet c'.id).1 hq) hm
  rw [hms]
  by_cases he : c'.id = cid
  · simp [he]
  · have : c'.id ∈ mainOf st ↔ c'.id ∈ (mainOf st).dropLast := by
      constructor
      · intro hm; rw [hmain] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · exact absurd (List.mem_singleton.1 hm) he
      · intro hm; rw [hmain]; exact List.mem_append_left _ hm
    simp [he, this]

/-! ## The last landing's flags from a given index -/

/-- `staleH` on the thin change, reading the index `X`, with `staleGen` as the
fallback for a landing not based on a linear prefix of `main`. -/
def staleHT (st : FState) (X : HotL) (t : Change R) : List (ChangeId × List Path) :=
  match t.deps with
  | [f] =>
    let k := X.mpos f
    if (k + 1 < st.main.size ∧ st.main[k]? = some f) ∧ X.lin[k]? = some true then
      staleByH (ixGet st) X.ix (fun i => if i = t.id then none else some (X.mpos i))
        X.spos (k + 1) t
    else staleGen st X t
  | _ => staleGen st X t

theorem dropLast_get (st : FState) (k : Nat) (f : ChangeId) :
    (mainOf st).dropLast[k]? = some f ↔ k + 1 < st.main.size ∧ st.main[k]? = some f := by
  unfold mainOf
  rw [List.getElem?_dropLast, Array.length_toList, Array.getElem?_toList]
  split
  · constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  · constructor
    · intro h; cases h
    · intro h; omega

theorem staleHT_eq {d rd : Cli.Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {X : HotL} (hX : X.Agree st) {cid : ChangeId}
    (hlast : (mainOf st).getLast? = some cid) {c : Change R} (hc : changeOf st cid = some c) :
    staleHT st X (Forge.Thin.thin c) = staleH st (HotIx.build st) c := by
  have hg := staleGen_eq h hl hX hlast hc
  have hix : X.ix = fun p => (HotIx.build st).ix.getD p [] := funext hX.ix
  have hsp : X.spos = fun i => (HotIx.build st).spos.getD i 0 := funext hX.spos
  unfold staleHT staleH
  simp only [thin_deps, thin_id, hX.mpos, hX.lin, hix, hsp, hg, ← dropLast_get]
  rcases hd : c.deps with _ | ⟨f, _ | ⟨g, l⟩⟩ <;> rfl

/-- A stored change is the one `changeOf` finds. -/
theorem changeOf_some {st : FState} (I : st.Inv) {cid : ChangeId} {o : CObj}
    (ho : st.changes[cid]? = some o) : changeOf st cid = some (expandF st o) := by
  unfold changeOf
  have hmemL : o ∈ st.storeOrder.toList.filterMap fun i => st.changes[i]? := by
    refine List.mem_filterMap.2 ⟨cid, (I.ordMem cid).2 ?_, ho⟩
    rw [Std.HashMap.contains_eq_isSome_getElem?, ho]; rfl
  cases hf : (st.storeOrder.toList.filterMap fun i => st.changes[i]?).find? (·.id == cid) with
  | none =>
    have := List.find?_eq_none.1 hf o hmemL
    simp [I.chgId cid o ho] at this
  | some o' =>
    have hid : o'.id = cid := by simpa using List.find?_some hf
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
    have hi' := I.chgId i o' hi
    rw [hid] at hi'; subst hi'
    rw [ho] at hi; cases hi; rfl

theorem keys_thin (c : Change R) : keys (Forge.Thin.thin c) = keys c := by
  unfold keys Change.writes Forge.Thin.thin
  simp only [List.map_map]
  congr 2
  exact List.map_congr_left fun e _ => Forge.Thin.thinE_path e

/-- The flags of `main`'s `k`th landing, the last, from the index `X` and the
thin change: `lastRow` without expanding the change's pasts (`lastRowX_eq`). -/
def lastRowX (st : FState) (X : HotL) (k : Nat) : List Flag :=
  match st.main[k]? with
  | some cid =>
    match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      flagList (!(staleHT st X t).isEmpty) (!((keys t).filter fun p => !headClean st p).isEmpty)
    | none => stepFlags (storeOf st) (mainOf st) k
  | none => stepFlags (storeOf st) (mainOf st) k

theorem lastRowX_eq {d rd : Cli.Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {X : HotL} (hX : X.Agree st) {k : Nat} (hk : k + 1 = (mainOf st).length) :
    lastRowX st X k = lastRow st k := by
  obtain ⟨st₁, cs₁, hl₁, -, -, I, -, -⟩ := twin_inv h
  rw [hl] at hl₁; cases hl₁
  unfold lastRowX lastRow
  rw [show st.main[k]? = (mainOf st)[k]? from (Array.getElem?_toList).symm]
  cases hm : (mainOf st)[k]? with
  | none => rfl
  | some cid =>
  dsimp only
  have hlast : (mainOf st).getLast? = some cid := by
    rw [List.getLast?_eq_getElem?, show (mainOf st).length - 1 = k by omega, hm]
  unfold hotRep reportDataOnH
  simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte]
  cases ho : st.changes[cid]? with
  | none =>
    cases hc : changeOf st cid with
    | none => rfl
    | some c =>
      obtain ⟨hcO, -⟩ := changeOf_mem I hc
      have := (I.ordMem cid).1 hcO
      rw [Std.HashMap.contains_eq_isSome_getElem?, ho] at this; cases this
  | some o =>
    have hc := changeOf_some I ho
    simp only [hc, Forge.Thin.expandT_eq st o, staleHT_eq h hl hX hlast hc, keys_thin]

/-! ## The narrow that needs no cut on `main` -/

/-- The stale witnesses of `c` from the read keys' writers, with ancestors
rejected by reachability over `es` rather than by a position on `main`. -/
def staleIxG (get : ChangeId → Option (Change R)) (ix : Path → List ChangeId)
    (es : List (ChangeId × ChangeId)) (fuel : Nat) (M : List ChangeId)
    (spos : ChangeId → Nat) (c : Change R) : List (ChangeId × List Path) :=
  let q := sidePast (adjOf es) fuel c.id
  let main := Std.HashSet.ofList M
  staleByG get ix (fun i => main.contains i && !decide (i = c.id) && !sideHas es q i) spos c

/-- **The index narrow is the scanning fallback's answer**, for any store and
any `main`: no `Based` hypothesis, so no causal cut. -/
theorem staleIxG_eq {S : List (Change R)} {M : List ChangeId} {c : Change R}
    {get : ChangeId → Option (Change R)} {ix : Path → List ChangeId}
    {es : List (ChangeId × ChangeId)} {fuel : Nat} {spos : ChangeId → Nat}
    (hget : ∀ i c', get i = some c' ↔ c' ∈ S ∧ c'.id = i)
    (hix : ∀ p i, i ∈ ix p ↔ ∃ c' ∈ S, c'.id = i ∧ p ∈ c'.writes)
    (hes : es = depPairs S)
    (hspos : S.Pairwise (fun a b => spos a.id < spos b.id)) :
    staleIxG get ix es fuel M spos c = staleByF S M c := by
  rw [staleByF_filter]
  unfold staleIxG
  dsimp only
  rw [staleByG_eq _ hget hix hspos]
  have hQ : (fun c' : Change R => (Std.HashSet.ofList M).contains c'.id &&
        !decide (c'.id = c.id) && !sideHas es (sidePast (adjOf es) fuel c.id) c'.id)
      = (fun c' : Change R => decide (c'.id ∈ M) && decide (c'.id ≠ c.id) &&
          !reachB (depPairs S) c.id c'.id) := by
    funext c'
    have hm : (Std.HashSet.ofList M).contains c'.id = decide (c'.id ∈ M) := by
      rw [Std.HashSet.contains_ofList]
      exact Bool.eq_iff_iff.2 (by simp)
    have hr : sideHas es (sidePast (adjOf es) fuel c.id) c'.id
        = reachB (depPairs S) c.id c'.id := by
      rw [sideHas_eq, reachA_eq, hes]
    rw [hm, hr]
    simp only [ne_eq, decide_not]
  rw [hQ]

end Mochi.Impl.Agent
