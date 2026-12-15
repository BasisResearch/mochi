import Mochi.Foot.SnapshotKeys
import Mochi.Impl.Agent.CleanFast

/-! Per-key prefix checks use one graph and an explicitly checked serial rank.
No full replay, historical snapshot table, or reference op past is retained. -/
namespace Mochi.Foot.PrefixClean
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
  Mochi.Disk Mochi.Impl.LinesS Mochi.Lines
open Mochi.Impl.Fast.FState

def selected (st : FState) (xs : List ChangeId) : List (Change Mochi.Impl.R) :=
  xs.filterMap fun i => st.changes[i]?.map st.expandChange

theorem selected_mem {st : FState} (I : st.Inv) (xs : List ChangeId) (c : Change Mochi.Impl.R) :
    c ∈ selected st xs ↔ c ∈ storeOf st ∧ c.id ∈ xs := by
  have hid (i : Nat) (o : CObj) (ho : st.changes[i]? = some o) :
      (st.expandChange o).id = i := I.chgId i o ho
  constructor
  · intro hc
    obtain ⟨i,hi,hmap⟩ := List.mem_filterMap.1 hc
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.1 hmap
    refine ⟨?_,(hid i o ho) ▸ hi⟩
    unfold storeOf storeOfF
    exact List.mem_filterMap.2 ⟨i,I.mem_storeOrder ho,by rw [ho]; simp [expandF_eq]⟩
  · rintro ⟨hc,hi⟩
    unfold storeOf storeOfF at hc
    obtain ⟨i,_,hmap⟩ := List.mem_filterMap.1 hc
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.1 hmap
    rw [expandF_eq] at hi ⊢
    rw [hid i o ho] at hi
    exact List.mem_filterMap.2 ⟨i,hi,by simp [ho]⟩

theorem selected_content {st : FState} (I : st.Inv) (xs : List ChangeId) (p : Path) :
    view (selected st xs) p = (⟨storeOf st,xs⟩ : Mochi.Repo Mochi.Impl.R).content p := by
  apply view_congr
  intro c
  rw [selected_mem I,Store.mem_landed]

theorem fold_abstract {st : FState} (I : st.Inv) (p : Path) :
    ∀ (xs : List ChangeId), (∀ i ∈ xs, st.changes.contains i = true) →
    ∀ (X : FRC) (S : List (Change Mochi.Impl.R)), st.FOK p X →
      RC.absAt p (st.absRC p X) = view S p →
      st.FOK p (xs.foldl (fun h i => st.applyOwn i p h) X) ∧
      RC.absAt p (st.absRC p (xs.foldl (fun h i => st.applyOwn i p h) X)) =
        view (S ++ selected st xs) p := by
  intro xs
  induction xs with
  | nil => intro _ X S hX hS; simpa [selected] using And.intro hX hS
  | cons i xs ih =>
    intro hi X S hX hS
    obtain ⟨o,ho⟩ := get_of_contains (hi i List.mem_cons_self)
    obtain ⟨ha,hf,_⟩ := I.applyOwn_any ho p hX
    have hb : RC.absAt p (st.absRC p (st.applyOwn i p X)) = view (S ++ [st.expandChange o]) p := by
      rw [ha,RC.absAt_apply,hS,Store.view_append (M := repoMerge),Store.view_single]
    have hh := ih (fun j hj => hi j (List.mem_cons_of_mem i hj)) _ (S ++ [st.expandChange o]) hf hb
    simpa [selected,ho,List.append_assoc] using hh

theorem head_prefix {st : FState} (I : st.Inv) (p : Path) (xs : List ChangeId)
    (hi : ∀ i ∈ xs, st.changes.contains i = true) :
    st.FOK p (headAll st p xs.toArray) ∧
    RC.absAt p (st.absRC p (headAll st p xs.toArray)) =
      (⟨storeOf st,xs⟩ : Mochi.Repo Mochi.Impl.R).content p := by
  have he : RC.absAt p (st.absRC p (FRC.empty p)) = view ([] : List (Change Mochi.Impl.R)) p := by
    rw [FState.absRC_empty',RC.absAt_empty,Store.view_nil (M := repoMerge)]
  have hh := fold_abstract I p xs hi (FRC.empty p) [] (FState.fok_empty st p) he
  simpa only [headAll,←Array.foldl_toList,List.toList_toArray,List.nil_append,selected_content I] using hh

def lineCheck (R : Rd) (s : FL) : Option Bool :=
  match FL.orderRead R.op s with
  | none => none
  | some ord =>
    let rank := FL.rankList ord.toList 1 {}
    if FL.rankedOK s rank ord.size && s.verts.toList.all (rank.contains ·) then
      some (if FL.zombie s then false else FL.chainF s ord (FL.liveOf s ord))
    else none

theorem order_eq (R : Rd) (E : Env) (s : FL)
    (hop : ∀ i ∈ s.ops, R.op i = E.ops[i]?) : FL.orderRead R.op s = FL.order E s := by
  unfold FL.orderRead FL.order
  rw [FL.ordRead_fold R.op E s.ops {} hop]
  rfl

theorem lineCheck_some (R : Rd) (E : Env) (s : FL) (b : Bool)
    (hop : ∀ i ∈ s.ops, R.op i = E.ops[i]?) (hb : lineCheck R s = some b) :
    rankedRunF E s = true ∧ b = (FL.flatten E s).isSome := by
  unfold lineCheck at hb
  rw [order_eq R E s hop] at hb
  cases ho : FL.order E s with
  | none => simp [ho] at hb
  | some ord =>
    simp only [ho] at hb
    split at hb
    · next hr =>
      simp only [Option.some.injEq] at hb
      refine ⟨by simpa [rankedRunF,ho] using hr,?_⟩
      rw [←hb]
      simp only [FL.flatten,ho]
      cases hz : FL.zombie s <;> cases hchain : FL.chainF s ord (FL.liveOf s ord) <;> simp [hz,hr,hchain]
    · simp at hb

theorem lineCheck_clean {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (k : String) (ks : List String) (s : FL) (hf : st.FOK (k::ks) (.lines s))
    (b : Bool) (hb : lineCheck R s = some b) :
    b = true ↔ (RC.absAt (k::ks) (st.absRC (k::ks) (.lines s))).Clean := by
  have hcan : FL.Canon st.env s := hf.1.1
  have hex : ExOK st.env (st.exLine (k::ks)) s.ops := I.exOK hf.2
  have ctx : LP.Ctx st.env (st.exLine (k::ks)) s :=
    ⟨LP.cons_canon hex.idOK hcan,(LP.canon_struct hex.idOK hcan).2.1,hex.mem,hex.id,hex.raw,
      fun i hi j hj a b ha hb _ _ => hex.hb i hi j hj a b ha hb⟩
  have habs : FL.abs st.env (st.exLine (k::ks)) s = LP.refS st.env (st.exLine (k::ks)) s := by
    change LSnap.apply (s.ops.filterMap fun i => st.env.ops[i]?.map (st.exLine (k::ks))) LSnap.empty = _
    rw [LP.exs_eq ctx]
    rfl
  obtain ⟨hr,hb'⟩ := lineCheck_some R st.env s b (fun i _ => hR.op i) hb
  have hr' : rankedRun (FL.abs st.env (st.exLine (k::ks)) s) = true := by
    rw [habs,←rankedRunF_eq ctx]
    exact hr
  have hinv : (FL.abs st.env (st.exLine (k::ks)) s).Inv := LSnap.inv_apply _ LSnap.inv_empty
  rw [hb',flatten_eq hcan hex]
  change _ ↔ (LSnap.abs (FL.abs st.env (st.exLine (k::ks)) s)).Clean
  rw [←cleanL_iff hinv]
  simp only [cleanL,hr',ite_true]

def check (R : Rd) : Path → FRC → Option Bool
  | [],X => some (TreeK.flatten ⟨X.treeOps.toList⟩).isSome
  | _::_,X => lineCheck R X.asLines

theorem check_clean {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (p : Path) (X : FRC) (hf : st.FOK p X) (b : Bool) (hb : check R p X = some b) :
    b = true ↔ (repoRegistry.kindOf p).Clean (RC.absAt p (st.absRC p X)) := by
  cases p with
  | nil =>
    simp only [check,Option.some.injEq] at hb
    rw [←hb]
    exact cleanT_iff _
  | cons k ks =>
    have hff : st.FOK (k::ks) (.lines X.asLines) := hf
    exact lineCheck_clean I hR k ks X.asLines hff b hb

#print axioms head_prefix
#print axioms lineCheck_clean
#print axioms check_clean
end Mochi.Foot.PrefixClean
