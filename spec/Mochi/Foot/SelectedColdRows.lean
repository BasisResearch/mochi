import Mochi.Foot.TreeQueryCold
namespace Mochi.Foot.SelectedColdRows
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
open Mochi.Impl.Fast.FState
set_option maxHeartbeats 2000000

def named (ids : List String) (i : ChangeId) : Bool := ids.contains s!"L{i}"

def keys (R : Rd) (ids : List String) : List Path :=
  let raw := R.main.toList.flatMap fun i => if named ids i then
    ((R.obj i).map fun o => o.edits.map (·.key)).getD [] else []
  (Std.HashSet.ofList raw).toList

theorem key_mem {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (ids : List String) (i : ChangeId) (hm : i ∈ R.main.toList) (hn : named ids i = true)
    (o : CObj) (ho : st.changes[i]? = some o) (p : Path) (hp : p ∈ (st.expandChange o).writes) :
    p ∈ keys R ids := by
  have he : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
  unfold keys
  rw [Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem]
  apply List.mem_flatMap.2
  refine ⟨i,hm,?_⟩
  simpa only [hn,ite_true,hR.obj,ho,Option.map_some,Option.getD_some,he] using hp

theorem collect_conflicted {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (ids : List String) (out : Array Bool)
    (hb : TreeQueryCold.collect cache R (keys R ids) (Array.replicate R.main.size false) = some out)
    (k : Nat) (hk : k < R.main.size) (i : ChangeId) (hi : R.main[k]? = some i)
    (hn : named ids i = true) (o : CObj) (ho : st.changes[i]? = some o) :
    out[k]?.getD false = true ↔
      Conflicted (⟨storeOf st,R.main.toList.take k⟩ : Mochi.Repo Mochi.Impl.R) (st.expandChange o) := by
  have hb' := hb
  rw [TreeQueryCold.collect_eq I hR cache hc,ConflictsCold.collect_eq] at hb'
  have hspec := ColdBad.collect_spec hl I hR cache hc (keys R ids) _ out hb' k hk
  have bits : out[k]?.getD false = true ↔ ∃ p ∈ keys R ids, ColdBad.BadAt R st k p := by
    simpa [Array.getElem?_replicate,hk] using hspec
  have htake : R.main.toList.take (k+1) = R.main.toList.take k ++ [(st.expandChange o).id] := by
    change R.main.toList.take (k+1) = R.main.toList.take k ++ [o.id]
    rw [I.chgId i o ho]
    have hki : R.main[k] = i := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hi)
    have hh := List.take_succ_eq_append_getElem (l := R.main.toList) (by simpa using hk)
    simpa only [Array.getElem_toList,hki] using hh
  have hm : i ∈ R.main.toList := List.mem_of_getElem? (by simpa using hi)
  rw [bits]
  unfold Conflicted
  rw [←htake]
  constructor
  · rintro ⟨p,_,hw,hclean⟩
    have hw' : i ∈ R.writers p := by simpa only [ColdBad.BadAt,hi,Option.getD_some] using hw
    exact ⟨p,(ColdBad.writer_key I hR i o ho p).1 hw',hclean⟩
  · rintro ⟨p,hp,hclean⟩
    refine ⟨p,key_mem I hR ids i hm hn o ho p hp,?_,hclean⟩
    simpa only [hi,Option.getD_some] using (ColdBad.writer_key I hR i o ho p).2 hp

def rows (R : Rd) (ids : List String) (bad : Array Bool) : List (ChangeId × List Flag) :=
  let main := R.main.toList
  main.zipIdx.flatMap fun (cid,k) => if named ids cid then match R.obj cid with
    | none => []
    | some o => rowOf cid (flagList (ColdRowsAnc.stale R (main.take k) o.id o.reads) (bad[k]?.getD false))
    else []

theorem filter_row (ids : List String) (cid : ChangeId) (fs : List Flag) :
    (rowOf cid fs).filter (fun x => named ids x.1) = if named ids cid then rowOf cid fs else [] := by
  unfold rowOf
  split <;> cases h : named ids cid <;> simp [h]

theorem rows_eq {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (hmain : ColdRows.mainOK cache R = true) (hkord : ordOK st = true) (ids : List String)
    (bad : Array Bool)
    (hb : TreeQueryCold.collect cache R (keys R ids) (Array.replicate R.main.size false) = some bad) :
    rows R ids bad = (flagTab (storeOf st) (mainOf st)).filter (fun x => named ids x.1) := by
  unfold rows flagTab mainOf
  rw [←hR.main,List.filter_flatMap]
  apply Mochi.Impl.Agent.flatMap_congr'
  intro ⟨cid,k⟩ hmem
  rw [filter_row]
  by_cases hn : named ids cid = true
  · simp only [hn,ite_true]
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
    have ha : o.id ∈ st.storeOrder.toList := by
      rw [I.chgId cid o ho]
      exact (I.ordMem cid).2 (I.mainReg cid (by rw [←hR.main,hcid]; exact List.getElem_mem hk))
    obtain ⟨hOK,a,b,hab⟩ := stepFlags_ok hk (by rw [ColdRows.store_ids I]; exact I.ordNodup)
      (by rw [hR.main]; exact I.mainNodup)
      (fun i hi => ColdRows.main_present I i (by simpa only [hR.main] using hi))
      (ColdRows.main_order I hR cache hc hmain) hcS hid
    have hnew := ColdRows.flag_spec
      (⟨storeOf st,R.main.toList.take k⟩ : Mochi.Repo Mochi.Impl.R) (st.expandChange o)
      (ColdRows.stale R (ReplyRd.edges R) (R.main.toList.take k) o.id o.reads) (bad[k]?.getD false)
      (ColdRows.stale_spec I hR _ (st.expandChange o))
      (collect_conflicted hl I hR cache hc ids bad hb k hlt cid hlook hn o ho)
    rw [hab] at hOK
    have heq := (flagList_eq_flags hnew hOK).trans hab.symm
    simp only [hR.obj,ho]
    rw [ColdRowsAnc.stale_eq I hR hkord ha,heq]
  · simp only [hn,Bool.false_eq_true,ite_false]

theorem canonical_ok {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (hmain : ColdRows.mainOK cache R = true) :
    Agent.TabOK st (flagTab (storeOf st) (mainOf st)) := by
  refine ⟨?_,rfl⟩
  rw [mainOf,←hR.main]
  obtain ⟨s,hs⟩ := Generic.replay_isOk repoB (storeOf st) R.main.toList
    (by rw [ColdRows.store_ids I]; exact I.ordNodup)
    (by rw [hR.main]; exact I.mainNodup)
    (fun i hi => ColdRows.main_present I i (by simpa only [hR.main] using hi))
    (ColdRows.main_order I hR cache hc hmain)
  exact ⟨s,by rw [replay_eq_generic]; exact hs⟩

def cold (cache : KeyCache) (R : Rd) (ids : List String) : Option (List (ChangeId × List Flag)) := do
  unless cachedGate cache R && ColdRows.mainOK cache R do none
  let bad ← TreeQueryCold.collect cache R (keys R ids) (Array.replicate R.main.size false)
  pure (rows R ids bad)

theorem cold_sound {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (ids : List String) (rs : List (ChangeId × List Flag)) (hr : cold cache R ids = some rs) :
    Agent.TabOK st (flagTab (storeOf st) (mainOf st)) ∧
      rs = (flagTab (storeOf st) (mainOf st)).filter (fun x => named ids x.1) := by
  unfold cold at hr
  cases hg : (cachedGate cache R && ColdRows.mainOK cache R) <;>
    simp only [hg,Bool.false_eq_true,↓reduceIte,Option.bind_none,Option.bind_some,pure] at hr
  case false => contradiction
  case true =>
    have hp : cachedGate cache R = true ∧ ColdRows.mainOK cache R = true := by simpa only [Bool.and_eq_true] using hg
    have hgate : hotGate st = true := by
      have h := hp.1
      rwa [cachedGate_eq cache R hc,readGate_eq hR] at h
    have hkord : ordOK st = true := by
      simp only [hotGate,Bool.and_eq_true] at hgate
      exact hgate.1
    cases hb : TreeQueryCold.collect cache R (keys R ids) (Array.replicate R.main.size false) with
    | none => simp [hb] at hr
    | some bad =>
      simp only [hb,Bind.bind,Option.bind,Option.some.injEq] at hr
      subst rs
      exact ⟨canonical_ok I hR cache hc hp.2,rows_eq hl I hR cache hc hp.2 hkord ids bad hb⟩

#print axioms cold_sound
end Mochi.Foot.SelectedColdRows
