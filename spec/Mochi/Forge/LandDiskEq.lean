import Mochi.Forge.LandDisk
import Mochi.Forge.RestDiskEq

/-!
# C16-R-disk S4: the landings from the reads are the site's

`tlD` is `tlSpec` (`tlD_eq`): a landing's change is the index's, its past is the ancestor bits
(`memQ_eq`, `reachB_pastOf_of_ord`), the writers of each read are the writers table's
(`writersIx_getD`, `wr`), and keys show through the head tree with pasts cut (`lastPath_cut`).
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site Mochi.Forge.Json

theorem tabFor_M (log : Bytes) (st : FState) (kept : Option String) :
    tabFor log st kept = tabForM log (mainOf st) kept := rfl

theorem lastLoc_cut (R : Std.HashMap Nat (List Nat)) (ops : List Tree.Op) (f : Tree.Inode) :
    lastLoc (ops.map (HeadTree.cut R)) f = lastLoc ops f := by
  unfold lastLoc
  rw [List.foldl_map]
  rfl

theorem lastPath_cut (R : Std.HashMap Nat (List Nat)) (ops : List Tree.Op) :
    ∀ n f, lastPath (ops.map (HeadTree.cut R)) n f = lastPath ops n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [lastPath, lastPath, lastLoc_cut]
    cases lastLoc ops f with
    | none => rfl
    | some l =>
      obtain ⟨p, nm⟩ := l
      cases p with
      | root => rfl
      | inode d => show (lastPath (ops.map (HeadTree.cut R)) n d).map (· ++ [nm]) = (lastPath ops n d).map (· ++ [nm])
                   rw [lastPath_cut R ops n d]

theorem showKey_cut (R : Std.HashMap Nat (List Nat)) (src : Src) (pm : Option (Std.HashMap Nat (List String)))
    (p : Path) : showKeyD (src.tree.map (HeadTree.cut R)) pm p = showKeyIn src pm p := by
  have e : ∀ f, lastPath (src.tree.map (HeadTree.cut R)) ((src.tree.map (HeadTree.cut R)).length + 1) f =
      lastPath src.tree (src.tree.length + 1) f := fun f => by rw [List.length_map, lastPath_cut]
  unfold showKeyD showKeyIn
  dsimp only
  split
  · rfl
  · split
    · split
      · rfl
      · rw [e]
    · rfl
  · rfl

theorem contains_foldIns {β : Type} (f : β → List ChangeId) (j : ChangeId) :
    ∀ (l : List β) (s : Std.HashSet ChangeId),
      (l.foldl (fun s p => s.insertMany (f p)) s).contains j = (s.contains j || l.any fun p => (f p).contains j)
  | [], s => by simp
  | p :: l, s => by
    rw [List.foldl_cons, contains_foldIns f j l, Std.HashSet.contains_insertMany_list]
    simp only [List.any_cons, Bool.or_assoc]

section
variable {st : FState} {H : HeadV} {V : DiskV} {mt : ChangeId → Meta} (K : HeadOK st H V mt)
include K

theorem ws_contains {j : ChangeId} {oj : CObj} (hj : st.changes[j]? = some oj) (p : Path) :
    (H.ws p).contains j = decide (p ∈ (Forge.Thin.expandT oj : Change R).writes) := by
  rw [K.ws, writersIx_getD]
  have hjL : j ∈ st.storeOrder.toList := (K.inv.ordMem j).2 (by
    simp [Std.HashMap.contains_eq_isSome_getElem?, hj])
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, decide_eq_true_iff]
  unfold wr; rw [hj]
  simp [hjL]

omit K in
/-- The filters commute with reading each id's change, given each id's answer. -/
theorem stale_go {β : Type} (B : List ChangeId) (gD : ChangeId → Option β) (g : Change R → Option β)
    (hfun : ∀ j o, st.changes[j]? = some o → gD j = if j ∈ B then g (Forge.Thin.expandT o) else none)
    (hid : ∀ j o, st.changes[j]? = some o → (Forge.Thin.expandT o).id = j) :
    ∀ Ls : List ChangeId, (∀ j ∈ Ls, ∃ o, st.changes[j]? = some o) →
    Ls.filterMap gD =
      ((Ls.filterMap fun c => st.changes[c]?.map Forge.Thin.expandT).filter fun c' => decide (c'.id ∈ B)).filterMap g
  | [], _ => rfl
  | j :: Ls, hL => by
    have ih := stale_go B gD g hfun hid Ls fun k hk => hL k (List.mem_cons_of_mem _ hk)
    obtain ⟨oj, hoj⟩ := hL j (List.mem_cons_self ..)
    rw [List.filterMap_cons, List.filterMap_cons, hoj]
    simp only [Option.map_some, List.filter_cons, hid j oj hoj]
    rw [hfun j oj hoj]
    by_cases hB : j ∈ B
    · simp only [hB, if_true, decide_true, List.filterMap_cons]
      cases g (Forge.Thin.expandT oj) <;> simp [ih]
    · simp only [hB, if_false, decide_false]
      exact ih

theorem stale_elem (reads : List Path) (i : ChangeId) (B : List ChangeId) (cand : Std.HashSet ChangeId)
    (hcand : ∀ j, cand.contains j = reads.any fun p => (H.ws p).contains j)
    (inP : ChangeId → Bool) (hP : ∀ j, inP j = H.pb i j) (j : ChangeId) (oj : CObj)
    (hoj : st.changes[j]? = some oj) :
    (if (Std.HashSet.ofList B).contains j && cand.contains j && j != i && !(H.pb i j) then
        (if reads.filter (fun p => (H.ws p).contains j) ≠ [] then some (j, reads.filter fun p => (H.ws p).contains j)
          else none) else none) =
      if j ∈ B then
        (if (Forge.Thin.expandT oj).id ≠ i ∧ inP (Forge.Thin.expandT oj).id = false ∧
            reads.filter (· ∈ (Forge.Thin.expandT oj : Change R).writes) ≠ [] then
          some ((Forge.Thin.expandT oj).id, reads.filter (· ∈ (Forge.Thin.expandT oj : Change R).writes)) else none)
      else none := by
  have hid : (Forge.Thin.expandT oj).id = j := K.inv.chgId j oj hoj
  have hw : ∀ p, (H.ws p).contains j = decide (p ∈ (Forge.Thin.expandT oj : Change R).writes) := ws_contains K hoj
  rw [hid, hP, Std.HashSet.contains_ofList, hcand]
  simp only [hw]
  generalize hF : reads.filter (· ∈ (Forge.Thin.expandT oj : Change R).writes) = F
  have hany : (reads.any fun p => decide (p ∈ (Forge.Thin.expandT oj : Change R).writes)) = !F.isEmpty := by
    rw [← hF]
    cases h : (reads.filter (· ∈ (Forge.Thin.expandT oj : Change R).writes)).isEmpty
    · simp only [Bool.not_false]
      rw [List.isEmpty_eq_false_iff_exists_mem] at h
      obtain ⟨x, hx⟩ := h
      rw [List.mem_filter] at hx
      exact List.any_eq_true.2 ⟨x, hx.1, hx.2⟩
    · simp only [Bool.not_true]
      rw [List.isEmpty_iff, List.filter_eq_nil_iff] at h
      rw [Bool.eq_false_iff]
      intro ha
      obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 ha
      exact h x hx hx'
  rw [hany]
  by_cases hB : j ∈ B
  · have hB' : B.contains j = true := List.contains_iff_mem.2 hB
    simp only [hB', hB, if_true, Bool.true_and]
    by_cases hji : j = i
    · subst hji; cases F <;> simp
    · by_cases hb : H.pb i j = true
      · cases F <;> simp [hji, hb]
      · simp only [Bool.not_eq_true] at hb
        cases F <;> simp [hji, hb]
  · have hB' : B.contains j = false := by
      rw [Bool.eq_false_iff]; intro h; exact hB (List.contains_iff_mem.1 h)
    simp [hB', hB]

/-- **A landing's stale list is the site's.** -/
theorem staleD_eq (hord : H.ord = st.storeOrder.toList) {i : ChangeId} {o : CObj} (ho : st.changes[i]? = some o) :
    staleD H i (Forge.Thin.expandT o).reads =
      staleByP (memQ (depPairs (Forge.Thin.storeOfT st)) (Forge.Thin.expandT o).id
          (pastF (adjOf (depPairs (Forge.Thin.storeOfT st))) ((depPairs (Forge.Thin.storeOfT st)).length + 1)
            (Forge.Thin.expandT o).id))
        (Forge.Thin.storeOfT st) ((mainOf st).takeWhile (· != i)) (Forge.Thin.expandT o) := by
  have hid : (Forge.Thin.expandT o).id = i := K.inv.chgId i o ho
  have hiL : i ∈ st.storeOrder.toList := (K.inv.ordMem i).2 (by
    simp [Std.HashMap.contains_eq_isSome_getElem?, ho])
  rw [memQ_eq, hid]
  have hP : ∀ j, reachB (depPairs (Forge.Thin.storeOfT st)) i j = H.pb i j := by
    intro j
    rw [K.pb i hiL, reachB_pastOf_of_ord K.inv (ordOK_hord K.ord) hiL j]
  unfold staleD staleByP Forge.Thin.storeOfT
  simp only [hid]
  rw [K.main, hord]
  apply stale_go
  · intro j oj hoj
    exact stale_elem K _ i _ _ (fun j => (contains_foldIns (fun p => H.ws p) j _ {}).trans (by simp)) _ hP j oj hoj
  · exact fun j o h => K.inv.chgId j o h
  · exact fun j hj => some_of_order K.inv hj

theorem get_find (i : ChangeId) :
    (H.get i).map Forge.Thin.expandT = (Forge.Thin.storeOfT st).find? (·.id == i) := by
  rw [hg K]
  cases ho : st.changes[i]? with
  | some o =>
    have hiL : i ∈ st.storeOrder.toList := (K.inv.ordMem i).2 (by
      simp [Std.HashMap.contains_eq_isSome_getElem?, ho])
    exact (find_store K.inv ho _ hiL).symm
  | none =>
    symm
    apply find_none
    intro z hz
    obtain ⟨c, o, _, hco, rfl⟩ := mem_storeOfT hz
    have hid : (Forge.Thin.expandT o).id = c := K.inv.chgId c o hco
    rw [hid]
    simp only [beq_eq_false_iff_ne]
    rintro rfl
    rw [ho] at hco; cases hco

theorem treeH_cut : ∃ R, treeH H = (srcWith st (Forge.Thin.storeOfT st)).tree.map (HeadTree.cut R) := by
  unfold treeH
  rw [HeadTree.treeDB_eq K.inv (hg K) H.pb K.tree (mainW_eq K.inv H K.main K.ws [])]
  exact ⟨_, rfl⟩

/-- **The landings from the reads are the site's.** -/
theorem tlD_eq (hord : H.ord = st.storeOrder.toList) (pm : Option (Std.HashMap Nat (List String)))
    (hpm : pm = (files (srcWith st (Forge.Thin.storeOfT st))).map pathMap)
    (fl : Option (List (ChangeId × List Flag))) :
    tlD H (treeH H) pm fl = tlSpec st fl := by
  obtain ⟨R, hR⟩ := treeH_cut K
  have hk : ∀ p, showKeyD (treeH H) pm p = showKeyIn (srcWith st (Forge.Thin.storeOfT st))
      ((files (srcWith st (Forge.Thin.storeOfT st))).map pathMap) p := by
    intro p; rw [hR, showKey_cut, hpm]
  cases fl with
  | none => rfl
  | some ls =>
    unfold tlD tlSpec
    simp only []
    congr 1
    apply List.map_congr_left
    intro ⟨i, fs⟩ _
    simp only [hk, ← get_find K i]
    cases ho : st.changes[i]? with
    | none => rw [hg K, ho]; rfl
    | some o =>
      rw [hg K, ho]
      simp only [Option.map_some]
      rw [staleD_eq K hord ho]

end

end Mochi.Forge.HeadRun
