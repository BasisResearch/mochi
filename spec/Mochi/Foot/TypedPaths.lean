import Mochi.Foot.LandRead
import Mochi.Hot.ReadyPrepare

/-! The mapped field reader uses the same path coverage shortcut as the
loaded reader. A complete workspace already names every possible typed head
path, so rendering the checkout cannot add another typed path. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem mapM_mem_witness {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  intro xs
  induction xs with
  | nil => intro ys h; cases h; simp
  | cons x xs ih =>
    intro ys h
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hs : xs.mapM f with
      | none => simp [hx,hs] at h
      | some bs =>
        simp only [hx,hs] at h
        cases h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x,List.mem_cons_self,hx⟩
        · obtain ⟨a,ha,he⟩ := ih bs hs y hy
          exact ⟨a,List.mem_cons_of_mem x ha,he⟩

def headPathsRd (get : Path → FRC) : List (List String) :=
  let tops := (get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t => ((liveFiles tops t).filter fun x => !x.2.contains ".mochi").map Prod.snd

theorem viewFilesRd_path_subset (R : Rd) (get : Path → FRC) (p : List String)
    (hp : p ∈ ((viewFilesRd R get).getD []).map Prod.fst) : p ∈ headPathsRd get := by
  unfold viewFilesRd at hp
  dsimp only at hp
  cases ht : TreeK.flatten ⟨(get treePath).treeOps.toList⟩ with
  | none => simp [ht] at hp
  | some t =>
    let fs := (liveFiles (get treePath).treeOps.toList t).filter fun x => !x.2.contains ".mochi"
    let render := fun x : Nat × List String =>
      (fileLinesARd R (get (fileKey x.1))).map fun ls => (x.2,joinBA (ls.map (·.2)))
    simp only [ht] at hp
    change p ∈ (((fs.mapM render).map mkWorkspaceB).getD []).map Prod.fst at hp
    cases hm : fs.mapM render with
    | none => simp [hm] at hp
    | some out =>
      simp only [hm,Option.map_some,Option.getD_some] at hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hp
      have hv' : v ∈ out := by simpa only [mkWorkspaceB,List.mem_mergeSort] using hv
      obtain ⟨x,hx,he⟩ := mapM_mem_witness render fs out hm v hv'
      have he' : v.1 = x.2 := by
        unfold render at he
        cases h : fileLinesARd R (get (fileKey x.1)) with
        | none => simp [h] at he
        | some ls => simp only [h,Option.map_some,Option.some.injEq] at he; cases he; rfl
      simp only [headPathsRd,ht]
      rw [he']
      exact List.mem_map.2 ⟨x,hx,rfl⟩

def typedPathsCoveredRd (R : Rd) (get : Path → FRC) (files : WorkspaceB) : List (List String) :=
  let ws := (files.map Prod.fst).filter ReadyPrepare.isTyped
  let present := Std.HashSet.ofList ws
  if ((headPathsRd get).filter ReadyPrepare.isTyped).all present.contains then ws.eraseDups
  else typedPathsRd R get files

theorem typedPathsCoveredRd_eq (R : Rd) (get : Path → FRC) (files : WorkspaceB) :
    typedPathsCoveredRd R get files = typedPathsRd R get files := by
  unfold typedPathsCoveredRd
  dsimp only
  split
  · next h =>
    unfold typedPathsRd
    rw [List.filter_append]
    symm
    apply ReadyPrepare.dedup_append
    intro p hp
    have hm := List.mem_filter.1 hp
    have hh : p ∈ (headPathsRd get).filter ReadyPrepare.isTyped :=
      List.mem_filter.2 ⟨viewFilesRd_path_subset R get p hm.1,hm.2⟩
    have hm := List.all_eq_true.1 h p hh
    have hmem : p ∈ (files.map Prod.fst).filter ReadyPrepare.isTyped := by
      simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem] using hm
    exact hmem
  · rfl

def fieldStatusWithPathsRd (R : Rd) (base main : Path → FRC) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  -- the board only when both sides changed it: what could conflict (and it is large)
  let bc := readCache R base
  let hc := readCache R main
  let both := fun (p : List String) =>
    let bb := Agent.cacheBytes bc p
    (files.lookup p).map ByteArray.toList != bb && Agent.cacheBytes hc p != bb
  let ps := (typedPathsCoveredRd R main files).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match Agent.cacheFields bc p, Agent.cacheFields hc p,
        (match (files.lookup p).map ByteArray.toList with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (Agent.cacheBytes bc p)) (txt (Agent.cacheBytes hc p)) (txt ((files.lookup p).map ByteArray.toList))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)


theorem fieldStatusWithPathsRd_eq (R base main files) :
    fieldStatusWithPathsRd R base main files = fieldStatusWithRd R base main files := by
  rw [fieldStatusWithRd_eq_M]
  simp only [fieldStatusWithPathsRd,fieldStatusWithRdM,typedPathsCoveredRd_eq]
  rfl

def fieldStatusPathsRd (R : Rd) (on : Option ChangeId) (files : WorkspaceB) :=
  fieldStatusWithPathsRd R (baseGetRd R on) R.head files

theorem fieldStatusPathsRd_eq (R on files) :
    fieldStatusPathsRd R on files = fieldStatusRd R on files :=
  fieldStatusWithPathsRd_eq _ _ _ _

@[csimp] theorem fieldStatusRd_eq_paths : @fieldStatusRd = @fieldStatusPathsRd := by
  funext R on files
  exact (fieldStatusPathsRd_eq R on files).symm

#print axioms typedPathsCoveredRd_eq
#print axioms fieldStatusPathsRd_eq

end Mochi.Foot
