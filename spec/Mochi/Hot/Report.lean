import Mochi.Hot.Lin
import Mochi.Hot.StaleIxG
import Mochi.Impl.Agent.CliProof
import Mochi.Impl.Agent.LinearHead

/-!
# C27 E1: the landing report with staleness from the index

`HotIx`: the writers index, store and `main` positions, and the per-position
linearity bit. `staleH`: when the landing's base is a linear position of
`main` (its one dependency, with the bit set), its stale witnesses come from
the index (`staleByH`, the read keys' writers since the base); otherwise from
`staleByF`, as before. `staleH_eq`: on a store built by `mochi` commands, the
two are equal, so `reportDataH` reports exactly what `reportDataF` does
(`reportDataH_eq`), and so what the spec says (`reportDataF_spec`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

def mainPos (st : FState) : Std.HashMap ChangeId Nat :=
  (st.main.toList.zipIdx).foldl (fun m (x, i) => m.insert x i) {}

structure HotIx where
  ix : Std.HashMap Path (List ChangeId)
  spos : Std.HashMap ChangeId Nat
  mpos : Std.HashMap ChangeId Nat
  lin : Array Bool

def HotIx.build (st : FState) : HotIx := ⟨writersIx st, storePos st, mainPos st, linBits st⟩

/-- The store's dep edges, read straight off the compact objects. -/
def depEdgesH (st : FState) : List (ChangeId × ChangeId) :=
  st.storeOrder.toList.flatMap fun i => match st.changes[i]? with
    | none => []
    | some o => o.deps.map (o.id, ·)

theorem depEdgesH_eq (st : FState) : depEdgesH st = depPairs (Forge.Thin.storeOfT st) := by
  unfold depEdgesH depPairs Forge.Thin.storeOfT
  induction st.storeOrder.toList with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    cases st.changes[i]? with
    | none => simpa using ih
    | some o =>
      simp only [Option.map_some, List.flatMap_cons, List.filterMap_cons]
      exact congrArg (fun l => List.map (fun x => (o.id, x)) o.deps ++ l) ih

/-- `staleH`'s fallback, narrowed. The scan it replaces walked and decoded the
whole store; this takes the candidates from the read keys' writers and rejects
ancestors by the same reachability the scan already computed. It needs no
position on `main`, so it serves a landing from any base -- which is the whole
point, because a position like that exists only where `main` has a causal cut
and one head nobody merged leaves every later position without one. -/
def staleIxH (st : FState) (c : Change R) : List (ChangeId × List Path) :=
  staleIxG (ixGet st) (fun p => (writersIx st).getD p []) (depEdgesH st)
    (st.storeOrder.size + 1) ((mainOf st).dropLast)
    (fun i => (storePos st).getD i 0) c

theorem staleIxH_eq {st : FState} (I : st.Inv) (c : Change R) :
    staleIxH st c
      = staleByF (Forge.Thin.storeOfT st) ((mainOf st).dropLast) c :=
  staleIxG_eq (fun i c' => ixGet_iff I) (fun p i => writersIx_iff I) (depEdgesH_eq st)
    (storePos_pairwise I)

/-- The stale witnesses of `c`, the last landing of `st`. -/
def staleH (st : FState) (X : HotIx) (c : Change R) : List (ChangeId × List Path) :=
  let M := (mainOf st).dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos.getD f 0
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (ixGet st) (fun p => X.ix.getD p []) (fun i => if i = c.id then none else some (X.mpos.getD i 0))
        (fun i => X.spos.getD i 0) (k + 1) (Forge.Thin.thin c)
    else staleIxH st (Forge.Thin.thin c)
  | _ => staleIxH st (Forge.Thin.thin c)

/-- **The baseline kept under a stable name** (POLICY-A; Kiran 2026-12-28,
conditional certify, approved 2026-12-29). `staleH` above is proved equal to it
by `staleH_eq_stock`, under the store being well formed -- which is what makes
the index the scan reads from trustworthy in the first place. -/
def staleH_stock (st : FState) (X : HotIx) (c : Change R) : List (ChangeId × List Path) :=
  let M := (mainOf st).dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos.getD f 0
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (ixGet st) (fun p => X.ix.getD p []) (fun i => if i = c.id then none else some (X.mpos.getD i 0))
        (fun i => X.spos.getD i 0) (k + 1) (Forge.Thin.thin c)
    else staleByF (Forge.Thin.storeOfT st) M (Forge.Thin.thin c)
  | _ => staleByF (Forge.Thin.storeOfT st) M (Forge.Thin.thin c)

theorem staleH_eq_stock (st : FState) (I : st.Inv) (X : HotIx) (c : Change R) :
    staleH st X c = staleH_stock st X c := by
  unfold staleH staleH_stock
  rcases c.deps with _ | ⟨f, _ | ⟨g, l⟩⟩ <;>
    simp only [staleIxH_eq I] <;> rfl

/-- `reportDataOnF` with `staleH`. -/
def reportDataOnH (st : FState) (X : HotIx) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  let M := mainOf st
  if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match changeOf st cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := staleH st X c
    let cf := (keys c).filter fun p => !headClean st p
    .ok (st, c, ⟨flagList (!sb.isEmpty) (!cf.isEmpty), sb, cf⟩)

def reportDataH (o l : Bytes) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  match FState.load o l with
  | .error e => .error e
  | .ok st => reportDataOnH st (HotIx.build st) cid

theorem thin_id (c : Change R) : (Forge.Thin.thin c).id = c.id := rfl
theorem thin_deps (c : Change R) : (Forge.Thin.thin c).deps = c.deps := rfl

theorem mainPos_get {st : FState} (hn : (mainOf st).Nodup) {i : ChangeId} :
    (∀ j (hj : j < (mainOf st).length), (mainOf st)[j] = i → (mainPos st).getD i 0 = j) ∧
    (i ∉ mainOf st → (mainPos st).getD i 0 = 0) := by
  have hfst : ((mainOf st).zipIdx.map Prod.fst) = mainOf st := by simp
  constructor
  · intro j hj he
    apply pos_foldl_mem
    · rw [show st.main.toList = mainOf st from rfl, hfst]; exact hn
    · rw [show st.main.toList = mainOf st from rfl, List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hj, he]
  · intro hi
    unfold mainPos
    rw [pos_foldl_notin]
    · simp
    · rw [show st.main.toList = mainOf st from rfl, hfst]; exact hi

theorem staleH_eq {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {cid : ChangeId} (hlast : (mainOf st).getLast? = some cid) {c : Change R}
    (hc : changeOf st cid = some c) :
    staleH st (HotIx.build st) c = staleByF (Forge.Thin.storeOfT st) (mainOf st).dropLast (Forge.Thin.thin c) := by
  obtain ⟨st₁, cs₁, hl₁, -, -, I, -, -⟩ := twin_inv h
  rw [hl] at hl₁; cases hl₁
  obtain ⟨cs, -, hb, -, -, hS, hMcs⟩ := storeOf_twin h hl
  obtain ⟨hiB, hoB⟩ := built_inv hb
  have hrepo : cs.store.repo = (⟨storeOf st, mainOf st⟩ : Mochi.Repo R) := by rw [hS, hMcs]
  rw [hrepo] at hiB hoB
  -- the repository before the landing
  let M' := (mainOf st).dropLast
  have hmain : mainOf st = M' ++ [cid] := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast; simp [M', hys]
  have hcid : c.id = cid := by
    rw [changeOf_eq] at hc; simpa using List.find?_some hc
  have hcS : c ∈ storeOf st := by rw [changeOf_eq] at hc; exact List.mem_of_find?_eq_some hc
  have hnd : (mainOf st).Nodup := hiB.main
  have hcM : c.id ∉ M' := by
    rw [hmain] at hnd; rw [hcid]
    exact fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
  have hM'take : M' = (mainOf st).take (mainOf st).length.pred := by
    simp [M', List.dropLast_eq_take]
  let r' : Mochi.Repo R := ⟨storeOf st, M'⟩
  have hr' : r' = (⟨storeOf st, mainOf st⟩ : Mochi.Repo R).upto (mainOf st).length.pred := by
    simp only [r', Repo.upto, hM'take]
  have hi' : r'.Inv := hr' ▸ Version.upto_inv hiB hoB _
  have ho' : r'.Ordered := hr' ▸ Version.upto_ordered hoB _
  unfold staleH
  dsimp only
  split
  · next f hdeps =>
    split
    · next hcond =>
      obtain ⟨hk, hbit⟩ := hcond
      let k := (HotIx.build st).mpos.getD f 0
      have hkl : k < M'.length := (List.getElem?_eq_some_iff.1 hk).1
      have hMk : M'[k] = f := (List.getElem?_eq_some_iff.1 hk).2
      -- the change at the base
      obtain ⟨cf, hcf, hcfid⟩ := hi'.mainIn f (hMk ▸ List.getElem_mem hkl)
      have hdepsOf : ∀ c ∈ r'.store, c.id ∈ r'.main → depsOf st c.id = c.deps := by
        intro c0 hc0 _
        simp only [r', storeOf, storeOfF, List.mem_filterMap, Option.map_eq_some_iff] at hc0
        obtain ⟨i, -, o, ho, rfl⟩ := hc0
        simp [depsOf, expandF, I.chgId i o ho, ho]
      have hlin : Linear r' k := by
        rw [linear_iff_frontier hi' ho' hkl hcf (hMk.trans hcfid.symm)]
        intro x hx
        have hkm : k < st.main.toList.length := by
          show k < (mainOf st).length; rw [hmain]; simp; omega
        have hbits := linBits_get st hkm
        change (linBits st)[k]? = some true at hbit
        rw [hbits, Option.some.injEq] at hbit
        have htk : st.main.toList.take k = r'.main.take k := by
          show (mainOf st).take k = M'.take k
          rw [hmain, List.take_append_of_le_length (Nat.le_of_lt hkl)]
        have h1 : st.main.toList[k]? = some f := by
          show (mainOf st)[k]? = some f
          rw [hmain, List.getElem?_append_left hkl]; exact hk
        have hmk : st.main.toList[k] = f := by
          obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 h1; exact e
        rw [htk, hmk] at hbit
        have hxl := (frontierList_iff hi' ho' (depsOf st) hdepsOf (Nat.le_of_lt hkl) x).2 hx
        have := List.all_eq_true.1 hbit x hxl
        rw [← hcfid, hdepsOf cf hcf (hcfid ▸ hMk ▸ List.getElem_mem hkl)] at this
        simpa using this
      have hbased : Based r' c (k + 1) :=
        based_of_linear' hi'.ids hcS hk hdeps hlin
      have hbT : Based (⟨Forge.Thin.storeOfT st, M'⟩ : Mochi.Repo R) (Forge.Thin.thin c) (k + 1) := by
        rw [Forge.Thin.storeOfT_eq]
        exact (based_map thin_id thin_deps).2 hbased
      have hiT : (⟨Forge.Thin.storeOfT st, M'⟩ : Mochi.Repo R).Inv := by
        rw [Forge.Thin.storeOfT_eq]; exact inv_map thin_id thin_deps hi'
      rw [staleByF_eq]
      apply staleByH_eq (fun i c' => ixGet_iff I) (fun p i => writersIx_iff I) _ (storePos_pairwise I) hbT hcM
      intro i
      have hgk := (mainPos_get hnd (i := i))
      show (if i = c.id then none else some ((mainPos st).getD i 0)).any (k + 1 ≤ ·) = true ↔ _
      by_cases hic : i = c.id
      · simp only [hic, ↓reduceIte, Option.any_none, Bool.false_eq_true, false_iff, not_and]
        intro h; exact absurd h hcM
      · simp only [hic, ↓reduceIte, Option.any_some, decide_eq_true_eq]
        by_cases him : i ∈ mainOf st
        · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 him
          rw [hgk.1 j hj he]
          have hjM : j < M'.length := by
            rw [hmain] at hj; simp at hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
            · exact h
            · exfalso; apply hic; rw [hcid, ← he]; subst h; simp [hmain]
          have heM : M'[j] = i := by rw [← he]; simp [hmain, List.getElem_append_left hjM]
          constructor
          · intro hle
            exact ⟨heM ▸ List.getElem_mem hjM, heM ▸ Version.not_mem_take hiT.main hjM hle⟩
          · rintro ⟨-, hnt⟩
            apply Classical.byContradiction; intro hlt
            exact hnt (heM ▸ Version.getElem_mem_take hjM (by omega))
        · rw [hgk.2 him]
          simp only [Nat.le_zero, Nat.add_one_ne_zero, false_iff, not_and]
          intro hm; exact absurd (by rw [hmain]; exact List.mem_append_left _ hm) him
    · exact staleIxH_eq I _
  · exact staleIxH_eq I _

theorem reportDataH_eq {d rd : Disk} (h : Twin d rd) (cid : ChangeId) :
    reportDataH d.objs d.log cid = reportDataF d.objs d.log cid := by
  unfold reportDataH reportDataF
  cases hl : FState.load d.objs d.log with
  | error e => rfl
  | ok st =>
    dsimp only
    unfold reportDataOnH reportDataOnF
    dsimp only
    by_cases hlast : (mainOf st).getLast? = some cid
    · simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte]
      cases hc : changeOf st cid with
      | none => rfl
      | some c => simp only [staleH_eq h hl hlast hc]
    · simp only [hlast, ne_eq, not_false_eq_true, ↓reduceIte]

end Mochi.Impl.Agent
