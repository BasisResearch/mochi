import Mochi.Forge.HeadDiskEq2

/-!
# C16-R-disk S2: `head-disk`'s scan of the store, and its conflicts
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site

/-! ### The scan, one component at a time -/

section
variable (get : ChangeId → Option CObj)

def metaStep (m : Std.HashMap ChangeId Meta) (i : ChangeId) : Std.HashMap ChangeId Meta :=
  match get i with
  | some o => m.insert i o.info
  | none => m

def mergeStep (a : Array ChangeId) (i : ChangeId) : Array ChangeId :=
  match get i with
  | some o => if isMergeO o then a.push o.id else a
  | none => a

def maxStep (n : Nat) (i : ChangeId) : Nat :=
  match get i with
  | some o => o.edits.foldl BlameF.editMax n
  | none => n

theorem scan_split : ∀ (L : List ChangeId) (a : Std.HashMap ChangeId Meta × Array ChangeId × Nat),
    L.foldl (fun (a : Std.HashMap ChangeId Meta × Array ChangeId × Nat) i =>
      match get i with
      | some o => (a.1.insert i o.info, if isMergeO o then a.2.1.push o.id else a.2.1,
          o.edits.foldl BlameF.editMax a.2.2)
      | none => a) a =
    (L.foldl (metaStep get) a.1, L.foldl (mergeStep get) a.2.1, L.foldl (maxStep get) a.2.2)
  | [], _ => rfl
  | i :: L, a => by
    rw [List.foldl_cons, scan_split L, List.foldl_cons, List.foldl_cons, List.foldl_cons]
    unfold metaStep mergeStep maxStep
    cases get i <;> rfl

theorem scanD_eq (L : List ChangeId) :
    scanD get L = (L.foldl (metaStep get) {}, L.foldl (mergeStep get) #[], L.foldl (maxStep get) 0) :=
  scan_split get L _

theorem merges_go : ∀ (L : List ChangeId) (a : Array ChangeId),
    (L.foldl (mergeStep get) a).toList = a.toList ++ mergesD get L
  | [], a => by simp [mergesD]
  | i :: L, a => by
    rw [List.foldl_cons, merges_go L]
    unfold mergeStep mergesD
    rw [List.filterMap_cons]
    cases get i with
    | none => rfl
    | some o =>
      simp only [List.filter_cons]
      cases isMergeO o <;> simp [mergesD]

theorem maxes_go : ∀ (L : List ChangeId) (n : Nat),
    L.foldl (maxStep get) n = (L.filterMap get).foldl (fun m o => o.edits.foldl BlameF.editMax m) n
  | [], _ => rfl
  | i :: L, n => by
    rw [List.foldl_cons, maxes_go L, List.filterMap_cons]
    unfold maxStep
    cases get i <;> rfl

theorem metas_go : ∀ (L : List ChangeId) (m : Std.HashMap ChangeId Meta) (i : ChangeId) (o : CObj),
    get i = some o → (i ∈ L ∨ m[i]? = some o.info) → (L.foldl (metaStep get) m)[i]? = some o.info
  | [], _, _, _, _, h => by
    rcases h with h | h
    · cases h
    · exact h
  | j :: L, m, i, o, hi, h => by
    rw [List.foldl_cons]
    apply metas_go L _ i o hi
    by_cases hj : j = i
    · subst hj; right; unfold metaStep; rw [hi]; simp
    · rcases h with h | h
      · exact .inl ((List.mem_cons.1 h).resolve_left fun e => hj e.symm)
      · right; unfold metaStep
        cases get j with
        | none => exact h
        | some _ => rw [Std.HashMap.getElem?_insert]; simp [hj, h]

end

/-- **The scan's inputs are the store's**: its merges, `nidOf`, and each main change's meta. -/
theorem headIn_ok {st : FState} (I : st.Inv) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (deps : List (ChangeId × List ChangeId)) (main : List ChangeId) (wkeys : List Path) :
    let X := headIn get st.storeOrder.toList deps main wkeys
    X.merges = mergesD get st.storeOrder.toList ∧ X.nid = BuiltBase.nidOf (Forge.Thin.storeOfT st) ∧
      ∀ c ∈ st.main.toList, ∀ o, st.changes[c]? = some o → X.mt c = o.info := by
  simp only [headIn, scanD_eq]
  refine ⟨by rw [merges_go]; rfl, ?_, ?_⟩
  · rw [maxes_go]
    have := BlameF.nidC_eq st
    unfold BlameF.nidC LogF.objsOf at this
    rw [show get = fun c => st.changes[c]? from funext hg]
    exact this
  · intro c hc o ho
    have := metas_go get st.storeOrder.toList {} c o (by rw [hg]; exact ho)
      (.inl ((I.ordMem c).2 (I.mainReg c hc)))
    rw [Std.HashMap.getD_eq_getD_getElem?, this]; rfl

/-- `headIn_ok` for `headInD`: **the scan's inputs are the store's**: its merges, `nidOf`, and each main change's meta. -/
theorem headInD_ok {st : FState} (I : st.Inv) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (deps : ChangeId → List ChangeId) (main : List ChangeId) (wkeys : List Path) :
    let X := headInD get st.storeOrder.toList deps main wkeys
    X.merges = mergesD get st.storeOrder.toList ∧ X.nid = BuiltBase.nidOf (Forge.Thin.storeOfT st) ∧
      ∀ c ∈ st.main.toList, ∀ o, st.changes[c]? = some o → X.mt c = o.info := by
  simp only [headInD, scanD_eq]
  refine ⟨by rw [merges_go]; rfl, ?_, ?_⟩
  · rw [maxes_go]
    have := BlameF.nidC_eq st
    unfold BlameF.nidC LogF.objsOf at this
    rw [show get = fun c => st.changes[c]? from funext hg]
    exact this
  · intro c hc o ho
    have := metas_go get st.storeOrder.toList {} c o (by rw [hg]; exact ho)
      (.inl ((I.ordMem c).2 (I.mainReg c hc)))
    rw [Std.HashMap.getD_eq_getD_getElem?, this]; rfl

/-! ### Conflicts -/

theorem docAtB_nil (get : ChangeId → Option CObj) (pb : ChangeId → ChangeId → Bool) (p : Path) :
    HeadDisk.docAtB get pb p [] = HeadDisk.docAtB get pb [] [] := rfl

theorem mainW_nil (H : HeadV) (p : Path) (h : H.ws p = []) : mainW H p = [] := by
  unfold mainW; rw [h]; simp

section
variable {st : FState} {H : HeadV} {V : DiskV} {mt : ChangeId → Meta} (K : HeadOK st H V mt)
include K

/-- Every file's document from its writers on main is the site's. -/
theorem docAtB_src (f : Nat) :
    HeadDisk.docAtB H.get H.pb (fileKey f) (mainW H (fileKey f)) = (srcWith st (Forge.Thin.storeOfT st)).doc f := by
  rw [show fileKey f = ["f", toString f] from rfl,
    HeadDisk.docAtB_eq K.inv K.ord (hg K) K.pb (K.head _ _) (mainW_eq K.inv H K.main K.ws _)]
  rfl

/-- **`head-disk`'s conflicts are the site's** (`Api.conflictsOut`). -/
theorem confD_eq (X : HeadIn) (hnid : X.nid = BuiltBase.nidOf (Forge.Thin.storeOfT st))
    (hwk : ∀ p, p ∉ X.wkeys → H.ws p = []) :
    let src := srcWith st (Forge.Thin.storeOfT st)
    confD H X (Repo.files src)
        (((Repo.files src).getD []).foldl (fun m fp => m.insert fp.1 (src.doc fp.1).isSome) {}) =
      Mochi.Forge.Api.conflictsOut src := by
  intro src
  unfold confD Mochi.Forge.Api.conflictsOut conflicts conflictedInodes Mochi.Forge.Api.pathOf
  have hst : src.store = Forge.Thin.storeOfT st := rfl
  rw [hst, ← hnid]
  cases hf : Repo.files src with
  | some fs =>
    simp only [Option.getD_some, Option.bind_some]
    rw [BlameF.rangeFilter_eq, List.append_nil, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro f _
    rw [clean_getD (fun f => (src.doc f).isSome)]
    simp only [Std.HashSet.contains_ofList, List.elem_eq_mem, List.any_eq, beq_iff_eq]
    by_cases h : f ∈ fs.map (·.1)
    · have h' : ∃ x ∈ fs, x.1 = f := List.mem_map.1 h
      simp [h, h']
    · have h' : ¬ ∃ x ∈ fs, x.1 = f := fun ⟨x, hx, e⟩ => h (List.mem_map.2 ⟨x, hx, e⟩)
      simp [h, h']
  | none =>
    simp only [Option.bind_none]
    rw [BlameF.rangeFilter_eq, List.append_nil]
    congr 1
    apply List.filter_congr
    intro f _
    split
    · rw [docAtB_src K f]
    · rename_i hc
      have hws : H.ws (fileKey f) = [] := hwk _ (by simpa [Std.HashSet.contains_ofList] using hc)
      rw [← docAtB_nil H.get H.pb (fileKey f), ← mainW_nil H _ hws, docAtB_src K f]

end

end Mochi.Forge.HeadRun
