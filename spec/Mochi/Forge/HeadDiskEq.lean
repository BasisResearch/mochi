import Mochi.Forge.HeadDiskRun
import Mochi.Hot.BootIx
import Mochi.Remote.SearchOwn

/-!
# C16-R-disk S2: `head-disk`'s parts are the site's

Each part of the head line that `mochi forge head-disk` prints, from the mapped reads
(`HeadRun.HeadV`), equals the part of `site --lines`' head line it replaces.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo

theorem foldInsert_contains (i : ChangeId) : ∀ (l : List ChangeId) (s : Std.HashSet ChangeId),
    (l.foldl (fun s j => s.insert j) s).contains i = (s.contains i || l.contains i)
  | [], s => by simp
  | j :: l, s => by
    rw [List.foldl_cons, foldInsert_contains i l, Std.HashSet.contains_insert]
    simp only [List.contains_cons]
    by_cases h : j = i
    · subst h; simp
    · have h' : ¬ i = j := fun e => h e.symm
      have e1 : (j == i) = false := by simpa using h
      have e2 : (i == j) = false := by simpa using h'
      rw [e1, e2]; simp

section
variable {st : FState} (I : st.Inv)
include I

/-- A change on main writes `p` in the store's tables iff its expanded change does. -/
theorem wr_iff {i : ChangeId} (hi : i ∈ st.main.toList) (p : Path) :
    wr st i p = decide (p ∈ st.writesOf i) := by
  have hc := I.mainReg i hi
  obtain ⟨o, ho⟩ : ∃ o, st.changes[i]? = some o := by
    cases h : st.changes[i]? with
    | none => simp [Std.HashMap.contains_eq_isSome_getElem?, h] at hc
    | some o => exact ⟨o, rfl⟩
  unfold wr
  rw [ho]
  dsimp only
  rw [Forge.Thin.expandT_eq, Forge.Thin.writes_thin, expandF_eq]
  exact decide_eq_decide.2 (I.mem_writesOf ho p).symm

/-- **The writers of `p` on main, in main order** (the `W` of `HeadDisk.docAtB_eq`). -/
theorem mainW_eq (H : HeadV) (hm : H.main = st.main.toList)
    (hws : ∀ p, H.ws p = (writersIx st).getD p []) (p : Path) :
    mainW H p = st.main.toList.filter fun i => decide (p ∈ st.writesOf i) := by
  unfold mainW
  rw [hm]
  apply List.filter_congr
  intro i hi
  rw [foldInsert_contains, hws, writersIx_getD]
  have ho : i ∈ st.storeOrder.toList := (I.ordMem i).2 (I.mainReg i hi)
  have hw := wr_iff I hi p
  simp only [Std.HashSet.contains_empty, Bool.false_or, List.contains_eq_mem, List.mem_filter, ho,
    true_and, hw, decide_eq_true_eq]

/-- The store's change with id `i` is the expanded object at `i`. -/
theorem find_store {i : ChangeId} {o : CObj} (ho : st.changes[i]? = some o) :
    ∀ L : List ChangeId, i ∈ L →
      (L.filterMap fun c => st.changes[c]?.map Forge.Thin.expandT).find? (·.id == i) = some (Forge.Thin.expandT o)
  | [], h => by cases h
  | c :: L, h => by
    rw [List.filterMap_cons]
    cases hc : st.changes[c]? with
    | none =>
      have hci : c ≠ i := by rintro rfl; rw [ho] at hc; cases hc
      have : i ∈ L := (List.mem_cons.1 h).resolve_left fun e => hci e.symm
      simp only [Option.map_none]
      exact find_store ho L this
    | some o' =>
      have hid : o'.id = c := I.chgId c o' hc
      simp only [Option.map_some, List.find?_cons]
      by_cases hci : c = i
      · subst hci
        rw [ho] at hc; cases hc
        have : ((Forge.Thin.expandT o).id == c) = true := by
          show (o.id == c) = true; rw [hid]; exact beq_self_eq_true _
        rw [this]
      · have : ((Forge.Thin.expandT o').id == i) = false := by
          show (o'.id == i) = false; rw [hid]; simpa using hci
        rw [this]
        exact find_store ho L ((List.mem_cons.1 h).resolve_left fun e => hci e.symm)

/-- **A live file's history** (`historyOf`, the head line's `history`) is its key's writers on main. -/
theorem history_eq (H : HeadV) (hm : H.main = st.main.toList)
    (hws : ∀ p, H.ws p = (writersIx st).getD p []) (f : Nat) :
    mainW H (fileKey f) = Forge.Site.historyOf (Forge.Thin.storeOfT st) (mainOf st) f := by
  rw [mainW_eq I H hm hws]
  unfold Forge.Site.historyOf mainOf
  apply List.filter_congr
  intro i hi
  have hc := I.mainReg i hi
  obtain ⟨o, ho⟩ : ∃ o, st.changes[i]? = some o := by
    cases h : st.changes[i]? with
    | none => simp [Std.HashMap.contains_eq_isSome_getElem?, h] at hc
    | some o => exact ⟨o, rfl⟩
  have hf := find_store I ho st.storeOrder.toList ((I.ordMem i).2 hc)
  unfold Forge.Thin.storeOfT
  rw [hf]
  simp only [Option.map_some, Option.getD_some]
  have := wr_iff I hi (fileKey f)
  unfold wr at this; rw [ho] at this
  exact this.symm

theorem some_of_order {i : ChangeId} (h : i ∈ st.storeOrder.toList) : ∃ o, st.changes[i]? = some o := by
  have hc := (I.ordMem i).1 h
  cases e : st.changes[i]? with
  | none => simp [Std.HashMap.contains_eq_isSome_getElem?, e] at hc
  | some o => exact ⟨o, rfl⟩

omit I in
theorem isMerge_expandT (o : CObj) : Fold.isMerge (Forge.Thin.expandT o) = isMergeO o := by
  simp [Fold.isMerge, isMergeO, Forge.Thin.expandT]

omit I in
theorem mergesD_go (get : ChangeId → Option CObj) : ∀ L : List ChangeId,
    mergesD get L = Fold.mergeIds (L.filterMap fun c => (get c).map Forge.Thin.expandT)
  | [] => rfl
  | c :: L => by
    have ih := mergesD_go get L
    unfold mergesD Fold.mergeIds at ih ⊢
    rw [List.filterMap_cons, List.filterMap_cons]
    cases get c with
    | none => exact ih
    | some o =>
      simp only [Option.map_some, List.filter_cons, isMerge_expandT]
      cases isMergeO o
      · exact ih
      · simp only [ite_true, List.map_cons]; rw [ih]; rfl

omit I in
/-- **The merges are the store's** (`Fold.mergeIds`). -/
theorem mergesD_eq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?) :
    mergesD get st.storeOrder.toList = Fold.mergeIds (Forge.Thin.storeOfT st) := by
  rw [mergesD_go]; unfold Forge.Thin.storeOfT; simp only [hg]

omit I in
theorem changesD_go (get : ChangeId → Option CObj) (merges : List ChangeId) (E : List (ChangeId × ChangeId))
    (mainS : Std.HashSet ChangeId) (M : List ChangeId) (hM : ∀ i, mainS.contains i = decide (i ∈ M))
    (S : List (Change R)) (hmS : merges = Fold.mergeIds S) (hE : E = Fold.depEdges S) :
    ∀ L : List ChangeId, (∀ c ∈ L, ∀ o, get c = some o → o.id = c) →
      changesD get L merges E mainS =
        ((L.filterMap fun c => (get c).map Forge.Thin.expandT).filter
          (fun c => decide (c.id ∉ Fold.mergeIds S))).map (ChangeInfo.folded S M)
  | [], _ => rfl
  | c :: L, hid => by
    have ih := changesD_go get merges E mainS M hM S hmS hE L fun d hd => hid d (List.mem_cons_of_mem _ hd)
    subst hmS hE
    unfold changesD at ih ⊢
    simp only at ih ⊢
    rw [List.filter_cons, List.filterMap_cons]
    have hms : (Std.HashSet.ofList (Fold.mergeIds S)).contains c = decide (c ∈ Fold.mergeIds S) := by
      simp [Std.HashSet.contains_ofList]
    cases hg : get c with
    | none =>
      simp only [hms, Option.map_none]
      split
      · rw [List.filterMap_cons, hg]; exact ih
      · exact ih
    | some o =>
      have ho : o.id = c := hid c (List.mem_cons_self ..) o hg
      have hoid : (Forge.Thin.expandT o).id = c := ho
      simp only [Option.map_some, List.filter_cons, hoid, hms]
      by_cases hm : c ∈ Fold.mergeIds S
      · simp only [hm, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, not_true_eq_false,
          decide_false]
        exact ih
      · simp only [hm, decide_false, Bool.not_false, ite_true, not_false_eq_true, decide_true,
          List.filterMap_cons, hg, Option.map_some, List.map_cons]
        rw [ih]
        congr 1
        simp only [changeInfoD, ChangeInfo.folded, ChangeInfo.of, Fold.foldedDeps, hM, hoid]

/-- **The bundle's `changes` are the store's** (`Repo.changes`). -/
theorem changesD_eq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (mainS : Std.HashSet ChangeId) (hM : ∀ i, mainS.contains i = decide (i ∈ st.main.toList))
    (E : List (ChangeId × ChangeId)) (hE : E = Fold.depEdges (Forge.Thin.storeOfT st))
    (src : Src) (hs : src.store = Forge.Thin.storeOfT st) (hm : src.main = st.main.toList) :
    changesD get st.storeOrder.toList (mergesD get st.storeOrder.toList) E mainS = Repo.changes src := by
  rw [changesD_go get _ E mainS st.main.toList hM (Forge.Thin.storeOfT st) (mergesD_eq hg) hE
    _ fun c _ o h => I.chgId c o (by rw [← hg]; exact h)]
  unfold Repo.changes
  rw [hs, hm]
  unfold Forge.Thin.storeOfT
  simp only [hg]

/-! ### Blame owners -/

omit I in
theorem insAll_none : ∀ (l : List (Nat × COp)) (m : Std.HashMap Nat COp) (x : Nat),
    m[x]? = none → x ∉ l.map (·.1) → (HeadDisk.insAll m l)[x]? = none
  | [], _, _, hm, _ => hm
  | e :: l, m, x, hm, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    unfold HeadDisk.insAll
    rw [List.foldl_cons]
    apply insAll_none l _ x _ hx.2
    rw [Std.HashMap.getElem?_insert]
    have : (e.1 == x) = false := by simpa using fun h => hx.1 h.symm
    rw [this]; exact hm

/-- Whether a raw line op inserts. -/
def isInsR (r : Lines.Raw) : Bool := isIns ⟨0, r, []⟩

omit I in
theorem mem_atKey {es : List CEdit} {p : Path} {e : CEdit} : e ∈ atKey es p ↔ e ∈ es ∧ e.key = p := by
  unfold atKey; simp

omit I in
/-- **A change inserts `x` at a line key iff one of its edits there has id `x` and inserts.** -/
theorem insertsB_expandT (o : CObj) (k : String) (ks : List String) (x : Nat) :
    insertsB (Forge.Thin.expandT o) (k :: ks) x = true ↔
      ∃ e ∈ atKey o.edits (k :: ks), e.id = x ∧ isInsR e.lraw = true := by
  unfold insertsB
  rw [← Mochi.Remote.Flat.lopsC_eq, ← HeadDisk.edsOf_lopsC]
  unfold HeadDisk.edsOf
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_map]
  constructor
  · rintro ⟨o', ho', hid, hins⟩
    exact ⟨.line k ks o'.id o'.raw, ⟨o', ho', rfl⟩, hid, hins⟩
  · rintro ⟨e, ⟨o', ho', rfl⟩, hid, hins⟩
    exact ⟨o', ho', hid, hins⟩

omit I in
theorem find_unique {α} (P : α → Bool) {y : α} : ∀ {l : List α}, y ∈ l → P y = true →
    (∀ z ∈ l, P z = true → z = y) → l.find? P = some y
  | [], h, _, _ => by cases h
  | z :: l, h, hy, hu => by
    rw [List.find?_cons]
    cases hz : P z
    · have hzy : z ≠ y := by rintro rfl; rw [hy] at hz; cases hz
      exact find_unique P ((List.mem_cons.1 h).resolve_left fun e => hzy e.symm) hy
        fun w hw => hu w (List.mem_cons_of_mem _ hw)
    · exact congrArg some (hu z (List.mem_cons_self ..) hz)

omit I in
theorem find_none {α} (P : α → Bool) {l : List α} (h : ∀ z ∈ l, P z = false) : l.find? P = none := by
  rw [List.find?_eq_none]; intro z hz; simp [h z hz]

omit I in
theorem mem_storeOfT {z : Change R} (hz : z ∈ Forge.Thin.storeOfT st) :
    ∃ c o, c ∈ st.storeOrder.toList ∧ st.changes[c]? = some o ∧ z = Forge.Thin.expandT o := by
  unfold Forge.Thin.storeOfT at hz
  obtain ⟨c, hc, hz⟩ := List.mem_filterMap.1 hz
  cases ho : st.changes[c]? with
  | none => rw [ho] at hz; cases hz
  | some o => rw [ho] at hz; exact ⟨c, o, hc, ho, (Option.some.inj hz).symm⟩

theorem writes_of_edit {c : ChangeId} {o : CObj} (ho : st.changes[c]? = some o) {e : CEdit}
    (he : e ∈ o.edits) : e.key ∈ st.writesOf c := by
  rw [I.mem_writesOf ho]
  have hw : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
  rw [hw]; exact List.mem_map_of_mem he

/-- What a blame reads of a change. -/
def keyC (c : Change R) : ChangeId × Meta := (c.id, c.info)

/-- **The owner read off the writers' ops names the store's owner** (`Repo.owner`), for every id. -/
theorem ownerD_eq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (pb : ChangeId → ChangeId → Bool) (mt : ChangeId → Meta)
    (hmt : ∀ c ∈ st.main.toList, ∀ o, st.changes[c]? = some o → mt c = o.info)
    (src : Src) (hs : src.store = Forge.Thin.storeOfT st) (hm : src.main = st.main.toList)
    (k : String) (ks : List String) (W : List ChangeId)
    (hW : W = st.main.toList.filter fun i => decide ((k :: ks) ∈ st.writesOf i)) (x : Nat) :
    (ownerD mt (HeadDisk.envOfB get pb (k :: ks) W) x).map keyC = (owner src (k :: ks) x).map keyC := by
  have hland : ∀ z, z ∈ src.landed ↔ z ∈ Forge.Thin.storeOfT st ∧ z.id ∈ st.main.toList := by
    intro z; unfold Src.landed; rw [hs, hm]; simp
  -- every landed inserter of `x` at the key is a writer with such an edit
  have hins : ∀ z ∈ src.landed, insertsB z (k :: ks) x = true →
      ∃ c o e, c ∈ W ∧ st.changes[c]? = some o ∧ z = Forge.Thin.expandT o ∧ e ∈ atKey o.edits (k :: ks) ∧
        e.id = x ∧ isInsR e.lraw = true := by
    intro z hz hi
    obtain ⟨hzS, hzm⟩ := (hland z).1 hz
    obtain ⟨c, o, _, ho, rfl⟩ := mem_storeOfT hzS
    obtain ⟨e, he, hid, hr⟩ := (insertsB_expandT o k ks x).1 hi
    have hoc : o.id = c := I.chgId c o ho
    have hcm : c ∈ st.main.toList := by rw [← hoc]; exact hzm
    have hcw : c ∈ W := by
      rw [hW, List.mem_filter]
      refine ⟨hcm, decide_eq_true ?_⟩
      have := writes_of_edit I ho (mem_atKey.1 he).1
      rwa [(mem_atKey.1 he).2] at this
    exact ⟨c, o, e, hcw, ho, rfl, he, hid, hr⟩
  unfold owner ownerD
  by_cases hx : x ∈ (HeadDisk.entsOf get (k :: ks) W).map (·.1)
  · obtain ⟨⟨x', v⟩, hxv, rfl⟩ := List.mem_map.1 hx
    have hok := HeadDisk.ents_ok I hg hxv
    have hE : (HeadDisk.envOfB get pb (k :: ks) W).ops[x']? = some v := by
      unfold HeadDisk.envOfB
      rw [HeadDisk.insAll_get (fun y => st.env.ops[y]?) (fun e he => (HeadDisk.ents_ok I hg he).1) hx]
      exact hok.1
    simp only [hE]
    -- the writer and edit behind `v`
    obtain ⟨c, hcW, hcx⟩ := List.mem_flatMap.1 hxv
    rw [hg c] at hcx
    cases ho : st.changes[c]? with
    | none => rw [ho] at hcx; cases hcx
    | some o =>
      rw [ho] at hcx
      obtain ⟨j, hj, hxj, hvj⟩ := HeadDisk.mem_copsFrom c 0 _ _ _ hcx
      obtain ⟨e, he_def⟩ : ∃ e, e = (atKey o.edits (k :: ks))[j] := ⟨_, rfl⟩
      have he : e ∈ atKey o.edits (k :: ks) := by rw [he_def]; exact List.getElem_mem hj
      rw [← he_def] at hxj hvj
      have hcm : c ∈ st.main.toList := by rw [hW] at hcW; exact (List.mem_filter.1 hcW).1
      have hoc : o.id = c := I.chgId c o ho
      have hu : ∀ z ∈ src.landed, insertsB z (k :: ks) x' = true → z = Forge.Thin.expandT o ∧ ∃ e' ∈ atKey o.edits (k :: ks), e' = e ∧ isInsR e'.lraw = true := by
        intro z hz hi
        obtain ⟨c', o', e', _, ho', rfl, he', hid', hr'⟩ := hins z hz hi
        obtain ⟨hcc, hee⟩ := I.uniq ho ho' (mem_atKey.1 he).1 (mem_atKey.1 he').1 (by rw [hid', hxj])
        subst hcc
        rw [ho] at ho'; cases ho'
        exact ⟨rfl, e', he', hee.symm, hr'⟩
      rw [hvj]
      cases hab : e.lraw with
      | ins a b =>
        have hr : isInsR e.lraw = true := by rw [hab]; rfl
        simp only []
        have hy : Forge.Thin.expandT o ∈ src.landed := by
          rw [hland]
          refine ⟨?_, by show o.id ∈ _; rw [hoc]; exact hcm⟩
          unfold Forge.Thin.storeOfT
          exact List.mem_filterMap.2 ⟨c, (I.ordMem c).2 (I.mainReg c hcm), by rw [ho]; rfl⟩
        have hP : insertsB (Forge.Thin.expandT o) (k :: ks) x' = true :=
          (insertsB_expandT o k ks x').2 ⟨e, he, hxj.symm, hr⟩
        rw [find_unique _ hy hP fun z hz hi => (hu z hz hi).1]
        simp only [Option.map_some, keyC, metaC, hmt c hcm o ho]
        rw [show (Forge.Thin.expandT o).id = c from hoc]; rfl
      | del a =>
        have hr : isInsR e.lraw = false := by rw [hab]; rfl
        simp only []
        rw [find_none]
        intro z hz
        cases hi : insertsB z (k :: ks) x'
        · rfl
        · obtain ⟨_, e', he', hee, hr'⟩ := hu z hz hi
          rw [hee, hr] at hr'; cases hr'
  · have hE : (HeadDisk.envOfB get pb (k :: ks) W).ops[x]? = none := by
      unfold HeadDisk.envOfB; exact insAll_none _ {} x (by simp) hx
    simp only [hE, Option.map_none]
    rw [find_none]
    · rfl
    intro z hz
    cases hi : insertsB z (k :: ks) x
    · rfl
    · exfalso
      obtain ⟨c, o, e, hcW, ho, _, he, hid, _⟩ := hins z hz hi
      apply hx
      rw [HeadDisk.fst_entsOf]
      unfold HeadDisk.idsOf
      refine List.mem_flatMap.2 ⟨c, hcW, ?_⟩
      rw [hg c, ho]
      exact List.mem_map.2 ⟨e, he, hid⟩

omit I in
theorem group_key : ∀ (l l' : List (Lines.OpId × Change R)),
    l.map (fun y => (y.1, keyC y.2)) = l'.map (fun y => (y.1, keyC y.2)) → group l = group l'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (x, c) :: l, (x', c') :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hk⟩, hl⟩ := h
    have ih := group_key l l' hl
    have hid : c.id = c'.id := congrArg Prod.fst hk
    have hinfo : c.info = c'.info := congrArg Prod.snd hk
    simp only [group, ih, hid, Hunk.single, hinfo]

omit I in
theorem mapM_key (A B : Nat → Option (Change R)) (h : ∀ x, (A x).map keyC = (B x).map keyC) :
    ∀ d : List Nat, ((d.mapM fun x => (A x).map (x, ·)).map fun l => l.map fun y => (y.1, keyC y.2)) =
      ((d.mapM fun x => (B x).map (x, ·)).map fun l => l.map fun y => (y.1, keyC y.2))
  | [] => rfl
  | x :: d => by
    have ih := mapM_key A B h d
    have hx := h x
    simp only [List.mapM_cons]
    cases ha : A x <;> cases hb : B x <;> rw [ha, hb] at hx <;> simp at hx
    · rfl
    · cases hA : d.mapM (fun x => (A x).map (x, ·)) <;> cases hB : d.mapM (fun x => (B x).map (x, ·)) <;>
        rw [hA, hB] at ih <;> simp at ih ⊢
      · simp [ih, hx]

omit I in
theorem mapM_group (A B : Nat → Option (Change R)) (h : ∀ x, (A x).map keyC = (B x).map keyC) (d : List Nat) :
    (d.mapM fun x => (A x).map (x, ·)).map group = (d.mapM fun x => (B x).map (x, ·)).map group := by
  have hk := mapM_key A B h d
  cases hA : d.mapM (fun x => (A x).map (x, ·)) <;> cases hB : d.mapM (fun x => (B x).map (x, ·)) <;>
    rw [hA, hB] at hk <;> simp at hk ⊢
  exact group_key _ _ hk

/-- **A live file's blame is the site's** (`Repo.blame`, its lines' texts by `tx`). -/
theorem blameH_eq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (pb : ChangeId → ChangeId → Bool) (mt : ChangeId → Meta)
    (hmt : ∀ c ∈ st.main.toList, ∀ o, st.changes[c]? = some o → mt c = o.info)
    (src : Src) (hs : src.store = Forge.Thin.storeOfT st) (hm : src.main = st.main.toList)
    (tx : Nat → Option Bytes) (htx : ∀ x, tx x = src.text x)
    (f : Nat) (W : List ChangeId)
    (hW : W = st.main.toList.filter fun i => decide (fileKey f ∈ st.writesOf i))
    (doc : Option Lines.Doc) (hd : doc = src.doc f) :
    blameH mt tx (HeadDisk.envOfB get pb (fileKey f) W) doc =
      (blame src f).map (·.map (Mochi.Forge.Api.hunkOut src.text)) := by
  have htx' : tx = src.text := funext htx
  subst htx' hd
  unfold blameH blame
  cases src.doc f with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    have := mapM_group _ (fun x => owner src (fileKey f) x)
      (ownerD_eq I hg pb mt hmt src hs hm "f" [toString f] W hW) d
    rw [show fileKey f = ["f", toString f] from rfl, this]
    rw [show (["f", toString f] : Path) = fileKey f from rfl]
    show _ = Option.map _ ((d.mapM fun x => (owner src (fileKey f) x).map (x, ·)).bind fun owned => some (group owned))
    generalize d.mapM (fun x => (owner src (fileKey f) x).map (x, ·)) = M
    cases M <;> rfl

end

end Mochi.Forge.HeadRun
