import Mochi.Foot.KeyTrace
import Mochi.Foot.ReplyKeys

namespace Mochi.Foot.ColdBad
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

theorem add_runs_keys (q : Path) (rs : List (Path × Nat)) (p : Path) :
    p ∈ (addWriteRun q rs).map Prod.fst ↔ p = q ∨ p ∈ rs.map Prod.fst := by
  cases rs with
  | nil => simp [addWriteRun]
  | cons row rs =>
    obtain ⟨r,n⟩ := row
    by_cases hq : q = r
    · subst q; simp [addWriteRun]
    · simp [addWriteRun,hq]

theorem runs_keys (ps : List Path) (p : Path) :
    p ∈ (writeRuns ps).map Prod.fst ↔ p ∈ ps := by
  induction ps with
  | nil => simp [writeRuns]
  | cons q ps ih =>
    change p ∈ (addWriteRun q (writeRuns ps)).map Prod.fst ↔ p ∈ q::ps
    rw [add_runs_keys,ih,List.mem_cons]

def keys (cache : KeyCache) (R : Rd) : List Path :=
  let raw := R.storeOrder.toList.flatMap fun i =>
    ((readKeysCache R.obj cache i).map fun m => m.writes.map Prod.fst).getD []
  (Std.HashSet.ofList raw).toList

theorem keys_mem (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (p : Path) :
    p ∈ keys cache R ↔ ∃ c ∈ ReplyRd.store R, p ∈ c.writes := by
  unfold keys
  rw [Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem]
  rw [KeyCache.read_eq cache R hc]
  simp only [List.mem_flatMap,ReplyRd.store,List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,hp⟩
    cases ho : R.obj i with
    | none => simp [ho] at hp
    | some o =>
      simp only [ho,Option.map_some,Option.getD_some,changeKeys,runs_keys] at hp
      refine ⟨Mochi.Forge.Thin.expandT o,⟨i,hi,by simp [ho]⟩,?_⟩
      simpa only [ReplyRd.thinWrites] using hp
  · rintro ⟨c,⟨i,hi,hmap⟩,hp⟩
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.1 hmap
    refine ⟨i,hi,?_⟩
    simpa only [ho,Option.map_some,Option.getD_some,changeKeys,runs_keys,ReplyRd.thinWrites] using hp

def marked (R : Rd) (p : Path) (bits : Array Bool) : Array Bool :=
  let ws := Std.HashSet.ofList (R.writers p)
  (Array.range R.main.size).map fun k => ws.contains (R.main[k]?.getD 0) && !(bits[k]?.getD false)

def join (n : Nat) (a b : Array Bool) : Array Bool :=
  (Array.range n).map fun k => a[k]?.getD false || b[k]?.getD false

theorem range_get {α : Type} (n : Nat) (f : Nat → α) (d : α) (k : Nat) (hk : k < n) :
    ((Array.range n).map f)[k]?.getD d = f k := by
  simp [Array.getElem?_map,Array.getElem?_range,hk]

def BadAt (R : Rd) (st : FState) (k : Nat) (p : Path) : Prop :=
  R.main[k]?.getD 0 ∈ R.writers p ∧
    ¬ (repoRegistry.kindOf p).Clean
      ((⟨storeOf st,R.main.toList.take (k+1)⟩ : Mochi.Repo Mochi.Impl.R).content p)

theorem marked_spec {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (p : Path) (bits : Array Bool) (hb : PrefixClean.keyTrace cache R p = some bits)
    (k : Nat) (hk : k < R.main.size) :
    (marked R p bits)[k]?.getD false = true ↔ BadAt R st k p := by
  have hs := (PrefixClean.keyTrace_sound hl I hR cache hc p bits hb).2 k hk
  unfold marked
  rw [range_get _ _ _ k hk]
  simp only [BadAt,Bool.and_eq_true,Std.HashSet.contains_ofList,List.contains_iff_mem,
    Bool.not_eq_true',Bool.eq_false_iff]
  simp only [Ne,hs]

def collect (cache : KeyCache) (R : Rd) : List Path → Array Bool → Option (Array Bool)
  | [],out => some out
  | p::ps,out => do
    let bits ← PrefixClean.keyTrace cache R p
    collect cache R ps (join R.main.size out (marked R p bits))

theorem collect_spec {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R) :
    ∀ (ps : List Path) (before after : Array Bool), collect cache R ps before = some after →
      ∀ k (hk : k < R.main.size), after[k]?.getD false = true ↔
        before[k]?.getD false = true ∨ ∃ p ∈ ps, BadAt R st k p := by
  intro ps
  induction ps with
  | nil =>
    intro before after hh k hk
    simp only [collect,Option.some.injEq] at hh
    subst after
    simp
  | cons p ps ih =>
    intro before after hh k hk
    unfold collect at hh
    cases hb : PrefixClean.keyTrace cache R p with
    | none => simp [hb] at hh
    | some bits =>
      simp only [hb,bind,Option.bind] at hh
      rw [ih _ _ hh k hk,join,range_get _ _ _ k hk,Bool.or_eq_true,
        marked_spec hl I hR cache hc p bits hb k hk]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨q,hq,h⟩)
        · exact .inl h
        · exact .inr ⟨p,.inl rfl,h⟩
        · exact .inr ⟨q,.inr hq,h⟩
      · rintro (h | ⟨q,hq,h⟩)
        · exact .inl (.inl h)
        · rcases hq with rfl | hq
          · exact .inl (.inr h)
          · exact .inr ⟨q,hq,h⟩

def flags (cache : KeyCache) (R : Rd) : Option (Array Bool) :=
  collect cache R (keys cache R) (Array.replicate R.main.size false)

theorem flags_spec {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (out : Array Bool) (hb : flags cache R = some out) (k : Nat) (hk : k < R.main.size) :
    out[k]?.getD false = true ↔ ∃ p ∈ keys cache R, BadAt R st k p := by
  have hh := collect_spec hl I hR cache hc _ _ out hb k hk
  simpa [Array.getElem?_replicate,hk] using hh

theorem writer_key {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (i : ChangeId) (o : CObj) (ho : st.changes[i]? = some o) (p : Path) :
    i ∈ R.writers p ↔ p ∈ (st.expandChange o).writes := by
  have hw : (Mochi.Forge.Thin.expandT o).writes = (st.expandChange o).writes := by
    rw [Mochi.Forge.Thin.expandT_eq,Mochi.Forge.Thin.writes_thin,expandF_eq]
  rw [hR.writers,writersIx_getD,List.mem_filter]
  simp only [wr,ho,hw,I.mem_storeOrder ho,true_and,decide_eq_true_eq]

theorem flags_conflicted {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (out : Array Bool) (hb : flags cache R = some out) (k : Nat) (hk : k < R.main.size)
    (i : ChangeId) (hi : R.main[k]? = some i) (o : CObj) (ho : st.changes[i]? = some o) :
    out[k]?.getD false = true ↔
      Conflicted (⟨storeOf st,R.main.toList.take k⟩ : Mochi.Repo Mochi.Impl.R) (st.expandChange o) := by
  have htw : (Mochi.Forge.Thin.expandT o).writes = (st.expandChange o).writes := by
    rw [Mochi.Forge.Thin.expandT_eq,Mochi.Forge.Thin.writes_thin,expandF_eq]
  have htake : R.main.toList.take (k+1) = R.main.toList.take k ++ [(st.expandChange o).id] := by
    change R.main.toList.take (k+1) = R.main.toList.take k ++ [o.id]
    rw [I.chgId i o ho]
    have hki : R.main[k] = i := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hi)
    have hh := List.take_succ_eq_append_getElem (l := R.main.toList) (by simpa using hk)
    simpa only [Array.getElem_toList,hki] using hh
  rw [flags_spec hl I hR cache hc out hb k hk]
  unfold Conflicted
  rw [←htake]
  constructor
  · rintro ⟨p,_,hw,hclean⟩
    have hw' : i ∈ R.writers p := by simpa only [BadAt,hi,Option.getD_some] using hw
    exact ⟨p,(writer_key I hR i o ho p).1 hw',hclean⟩
  · rintro ⟨p,hp,hn⟩
    have hmem : Mochi.Forge.Thin.expandT o ∈ ReplyRd.store R := by
      rw [ReplyRd.store_eq hR]
      exact (ixGet_iff (i := i) I).1 (by simp [ixGet,ho]) |>.1
    refine ⟨p,(keys_mem cache R hc p).2 ⟨_,hmem,htw.symm ▸ hp⟩,?_,hn⟩
    simpa only [hi,Option.getD_some] using (writer_key I hR i o ho p).2 hp

#print axioms keys_mem
#print axioms marked_spec
#print axioms collect_spec
#print axioms flags_spec
#print axioms flags_conflicted
end Mochi.Foot.ColdBad
