import Mochi.Foot.ColdBad
import Mochi.Hot.ReplayOk
import Mochi.Hot.FlagsExt

namespace Mochi.Foot.ColdRows
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
open Mochi.Impl.Fast.FState

def stale (R : Rd) (es : List (Nat × Nat)) (M : List ChangeId) (cid : ChangeId) (reads : List Path) : Bool :=
  match reads with
  | [] => false
  | rs@(_::_) =>
    let main := Std.HashSet.ofList M
    let q := sidePast (adjOf es) (R.storeOrder.size+1) cid
    rs.any fun p => (R.writers p).any fun i =>
      main.contains i && i != cid && !sideHas es q i

theorem writers_full {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (p : Path) (i : ChangeId) :
    i ∈ R.writers p ↔ ∃ c ∈ storeOf st, c.id = i ∧ p ∈ c.writes := by
  rw [hR.writers,writersIx_iff I,storeOfT_storeOf]
  constructor
  · rintro ⟨d,hd,hi,hp⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.1 hd
    exact ⟨c,hc,hi,by simpa only [Mochi.Forge.Thin.writes_thin] using hp⟩
  · rintro ⟨c,hc,hi,hp⟩
    exact ⟨Mochi.Forge.Thin.thin c,List.mem_map.2 ⟨c,hc,rfl⟩,hi,
      by simpa only [Mochi.Forge.Thin.writes_thin] using hp⟩

theorem edges_full {st : FState} {R : Rd} (hR : R.Agrees st) :
    ReplyRd.edges R = depPairs (storeOf st) := by
  rw [ReplyRd.edges_eq,ReplyRd.store_eq hR,storeOfT_storeOf,depPairs_thin]

theorem stale_spec {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (M : List ChangeId) (c : Change Mochi.Impl.R) :
    stale R (ReplyRd.edges R) M c.id c.reads = true ↔
      Stale (⟨storeOf st,M⟩ : Mochi.Repo Mochi.Impl.R) c := by
  have reach (i : Nat) :
      sideHas (ReplyRd.edges R) (sidePast (adjOf (ReplyRd.edges R)) (R.storeOrder.size+1) c.id) i = true ↔
        InPast (storeOf st) c.id i := by
    rw [sideHas_eq,reachA_eq,edges_full hR,reachB_iff,←inPast_iff_path]
  cases hr : c.reads with
  | nil => simp [stale,hr,Stale]
  | cons p ps =>
    simp only [stale,hr,List.any_eq_true,Bool.and_eq_true,Std.HashSet.contains_ofList,
      List.contains_iff_mem,bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff,Ne,reach]
    unfold Stale
    constructor
    · rintro ⟨q,hq,i,hi,⟨hm,hne⟩,hn⟩
      obtain ⟨d,hd,he,hp⟩ := (writers_full I hR q i).1 hi
      refine ⟨d,List.mem_filter.2 ⟨hd,by simpa [he] using hm⟩,?_,?_,q,?_,hp⟩
      · simpa [he] using hn
      · simpa [he] using hne
      · simpa only [hr] using hq
    · rintro ⟨d,hd,hn,hne,q,hq,hp⟩
      have hmem : d ∈ storeOf st ∧ d.id ∈ M := by simpa only [Mochi.Repo.landed,List.mem_filter,decide_eq_true_eq] using hd
      refine ⟨q,by simpa only [hr] using hq,d.id,(writers_full I hR q d.id).2 ⟨d,hmem.1,rfl,hp⟩,
        ⟨hmem.2,hne⟩,hn⟩

def mainOK (cache : KeyCache) (R : Rd) : Bool :=
  ordGo (cachedDeps cache R) {} R.main.toList

def rows (R : Rd) (bad : Array Bool) : List (ChangeId × List Flag) :=
  let es := ReplyRd.edges R
  let main := R.main.toList
  main.zipIdx.flatMap fun (cid,k) => match R.obj cid with
    | none => []
    | some o => rowOf cid (flagList (stale R es (main.take k) o.id o.reads) (bad[k]?.getD false))

def cold (cache : KeyCache) (R : Rd) : Option (List (ChangeId × List Flag)) := do
  unless mainOK cache R do none
  let bad ← ColdBad.flags cache R
  pure (rows R bad)

theorem store_ids {st : FState} (I : st.Inv) : (storeOf st).map (·.id) = st.storeOrder.toList := by
  unfold storeOf storeOfF
  rw [List.map_filterMap]
  have he : (st.storeOrder.toList.filterMap fun i =>
      (st.changes[i]?.map (expandF st)).map (·.id)) =
      (st.storeOrder.toList.filterMap fun i => some i) := by
    apply Mochi.Impl.Agent.filterMap_congr'
    intro i hi
    obtain ⟨o,ho⟩ := get_of_contains ((I.ordMem i).1 hi)
    simp only [ho,Option.map_some,expandF_eq]
    exact congrArg some (I.chgId i o ho)
  simpa using he

theorem change_deps {st : FState} (I : st.Inv) (c : Change Mochi.Impl.R) (hc : c ∈ storeOf st) :
    depsOf st c.id = c.deps := by
  unfold storeOf storeOfF at hc
  obtain ⟨i,_,hmap⟩ := List.mem_filterMap.1 hc
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.1 hmap
  change depsOf st o.id = o.deps
  rw [I.chgId i o ho]
  simp [depsOf,ho]

theorem main_present {st : FState} (I : st.Inv) (i : ChangeId) (hi : i ∈ st.main.toList) :
    ∃ c ∈ storeOf st, c.id = i := by
  obtain ⟨o,ho⟩ := get_of_contains (I.mainReg i hi)
  refine ⟨st.expandChange o,?_,I.chgId i o ho⟩
  exact (PrefixClean.selected_mem I [i] _).1
    (List.mem_filterMap.2 ⟨i,by simp,by simp [ho]⟩) |>.1

theorem main_order {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (hmain : mainOK cache R = true) :
    ∀ k (hk : k < R.main.toList.length), ∀ c ∈ storeOf st, c.id = R.main.toList[k] →
      ∀ d ∈ c.deps, d ∈ R.main.toList.take k := by
  have hg : ordGo (depsOf st) {} R.main.toList = true := by
    simpa only [mainOK,cachedDeps_eq cache R hc,readDeps_eq hR] using hmain
  intro k hk c hcs hid d hd
  have hdeps : d ∈ depsOf st R.main.toList[k] := by rw [←hid,change_deps I c hcs]; exact hd
  rcases ordGo_sound _ _ _ hg k hk d hdeps with h | h
  · simp at h
  · exact h

theorem flag_spec (r : Mochi.Repo Mochi.Impl.R) (c : Change Mochi.Impl.R) (a b : Bool)
    (ha : a = true ↔ Stale r c) (hb : b = true ↔ Conflicted r c) : FlagsOK r c (flagList a b) := by
  obtain ⟨hs,hc,hcl⟩ := mem_flagList a b
  refine ⟨hs.trans ha,hc.trans hb,?_⟩
  rw [hcl]
  simp only [Bool.eq_false_iff,Ne,ha,hb]

theorem rows_eq {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (hmain : mainOK cache R = true) (bad : Array Bool) (hb : ColdBad.flags cache R = some bad) :
    rows R bad = flagTab (storeOf st) (mainOf st) := by
  unfold rows flagTab mainOf
  rw [←hR.main]
  apply Mochi.Impl.Agent.flatMap_congr'
  intro ⟨cid,k⟩ hmem
  obtain ⟨_,hk,hcid⟩ := List.mem_zipIdx hmem
  simp only [Nat.zero_add,Nat.sub_zero] at hk hcid
  have hlt : k < R.main.size := by simpa using hk
  have hlook : R.main[k]? = some cid := by
    rw [Array.getElem?_eq_getElem hlt]
    exact congrArg some (by simpa using hcid.symm)
  obtain ⟨o,ho⟩ := get_of_contains (I.mainReg cid (by rw [←hR.main,hcid]; exact List.getElem_mem hk))
  have hcS : st.expandChange o ∈ storeOf st :=
    (PrefixClean.selected_mem I [cid] _).1
      (List.mem_filterMap.2 ⟨cid,by simp,by simp [ho]⟩) |>.1
  have hid : (st.expandChange o).id = R.main.toList[k] :=
    (I.chgId cid o ho).trans (by simpa using hcid)
  obtain ⟨hOK,a,b,hab⟩ := stepFlags_ok hk (by rw [store_ids I]; exact I.ordNodup)
    (by rw [hR.main]; exact I.mainNodup)
    (fun i hi => main_present I i (by simpa only [hR.main] using hi))
    (main_order I hR cache hc hmain) hcS hid
  have hnew := flag_spec
    (⟨storeOf st,R.main.toList.take k⟩ : Mochi.Repo Mochi.Impl.R) (st.expandChange o)
    (stale R (ReplyRd.edges R) (R.main.toList.take k) o.id o.reads) (bad[k]?.getD false)
    (stale_spec I hR _ (st.expandChange o))
    (ColdBad.flags_conflicted hl I hR cache hc bad hb k hlt cid hlook o ho)
  rw [hab] at hOK
  have heq := (flagList_eq_flags hnew hOK).trans hab.symm
  simp only [hR.obj,ho]
  rw [heq]

theorem cold_sound {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (rs : List (ChangeId × List Flag)) (hr : cold cache R = some rs) : Agent.TabOK st rs := by
  unfold cold at hr
  cases hm : mainOK cache R <;> simp only [hm, Bool.false_eq_true, ↓reduceIte,
    Option.bind_none, Option.bind_some, pure] at hr
  case false => contradiction
  case true =>
    cases hb : ColdBad.flags cache R with
    | none => simp [hb] at hr
    | some bad =>
      simp only [hb, Bind.bind, Option.bind, Option.some.injEq] at hr
      subst rs
      refine ⟨?_, rows_eq hl I hR cache hc hm bad hb⟩
      rw [mainOf, ←hR.main]
      obtain ⟨s, hs⟩ := Generic.replay_isOk repoB (storeOf st) R.main.toList
        (by rw [store_ids I]; exact I.ordNodup)
        (by rw [hR.main]; exact I.mainNodup)
        (fun i hi => main_present I i (by simpa only [hR.main] using hi))
        (main_order I hR cache hc hm)
      exact ⟨s, by rw [replay_eq_generic]; exact hs⟩

#print axioms cold_sound
#print axioms rows_eq
#print axioms stale_spec
end Mochi.Foot.ColdRows
