import Mochi.Impl.Agent.Expand

/-!
# The forge reads no op's past: a thin store answers the same

An expanded change carries, on every op, its `past`: the ids of the earlier
ops at its key (`Agent/Expand.lean`). On Mochi's own store that is about
51 million list cells, most of what a forge read allocates (`docs/wasm-spike.md`).
No forge query looks at a `past`: they read changes' ids, deps, writes and
provenance, and ops' ids and raw ops.

* `thin c`: `c` with every op's past emptied.
* `expandT`, `storeOfT`, `srcOfT`: the fast store expanded straight to thin
  changes, without computing any past (`storeOfT_eq`: it is `storeOfF`,
  thinned; `srcOfT_eq`: `srcOfF` with its store thinned).
* `answer_thin`: **every query answers the same on the thinned source**, so
  `answer (srcOfT st) q = answer (Src.ofF st) q` (`answer_srcOfT`).
-/

namespace Mochi.Forge.Thin

open Mochi.Impl Mochi.Impl.Fast Mochi.Forge.Repo Mochi.Forge.Api
open Mochi.Impl.Agent (expandEditsF expandF storeOfF srcOfF)

/-! ## Thinning -/

def thinL (o : Lines.Op) : Lines.Op := ⟨o.id, o.raw, []⟩

def thinE : Edit R → Edit R
  | ⟨[], o⟩ => ⟨[], (⟨Tree.Op.id o, Tree.Op.raw o, []⟩ : Tree.Op)⟩
  | ⟨k :: ks, o⟩ => ⟨k :: ks, thinL o⟩

/-- `c` without any op's past. -/
def thin (c : Change R) : Change R := ⟨c.id, c.deps, c.edits.map thinE, c.reads, c.info⟩

theorem thinE_path (e : Edit R) : (thinE e).path = e.path := by
  obtain ⟨p, o⟩ := e; cases p <;> rfl

theorem writes_thin (c : Change R) : (thin c).writes = c.writes := by
  simp only [thin, Change.writes, List.map_map]
  congr 1; funext e; exact thinE_path e

theorem lopsAt_thin (c : Change R) (p : Path) : lopsAt (thin c) p = (lopsAt c p).map thinL := by
  cases p with
  | nil => rfl
  | cons k ks =>
    simp only [lopsAt, thin, Change.opsAt, List.filterMap_map]
    induction c.edits with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨q, o⟩ := e
      cases q with
      | nil => simpa [List.filterMap_cons, thinE] using ih
      | cons k' ks' =>
        by_cases h : k' :: ks' = k :: ks
        · cases h; simp [List.filterMap_cons, thinE, ih]; rfl
        · simp [thinE, h, ih]

theorem changeInfo_thin (m : List ChangeId) (c : Change R) :
    ChangeInfo.of m (thin c) = ChangeInfo.of m c := by
  simp only [ChangeInfo.of, writes_thin]; rfl

theorem insertsB_thin (c : Change R) (p : Path) (x : Nat) : insertsB (thin c) p x = insertsB c p x := by
  simp only [insertsB, lopsAt_thin, List.any_map]; rfl

theorem insIds_thin (c : Change R) (p : Path) : Views.insIds (thin c) p = Views.insIds c p := by
  simp only [Views.insIds, lopsAt_thin, List.filterMap_map]; rfl

theorem delIds_thin (c : Change R) (p : Path) : Views.delIds (thin c) p = Views.delIds c p := by
  simp only [Views.delIds, lopsAt_thin, List.filterMap_map]; rfl

theorem editIds_thin (e : Edit R) : BuiltBase.editIds (thinE e) = BuiltBase.editIds e := by
  obtain ⟨p, o⟩ := e; cases p <;> rfl

theorem nidOf_thin (S : List (Change R)) : BuiltBase.nidOf (S.map thin) = BuiltBase.nidOf S := by
  simp only [BuiltBase.nidOf, List.flatMap_map, thin]
  congr 3; funext c; congr 1; funext e; exact editIds_thin e

/-! ## The thinned source -/

/-- `src` with its store thinned. -/
def thinSrc (src : Src) : Src := ⟨src.store.map thin, src.main, src.doc, src.tree, src.text⟩

theorem files_thin (src : Src) : files (thinSrc src) = files src := rfl

theorem isMerge_thin (c : Change R) : Fold.isMerge (thin c) = Fold.isMerge c := by
  simp [Fold.isMerge, thin]

/-- **Thinning does not change how a tree op reads** (C31-R-empty-duplicate-landing).
`thinE` keeps a tree op's id and raw and drops only its past, and `opOut` reads the raw, so
the ops `mochi show` prints are the same on the thinned source as on the full one. -/
theorem withOps_thin (src : Src) (c : Change R) (e : Wire.EditOut) :
    withOps (thinSrc src) (thin c) e = withOps src c e := by
  unfold withOps
  have h2 : ((thin c).opsAt []).map (opOut (thinSrc src)) = (c.opsAt []).map (opOut src) := by
    simp only [thin, Change.opsAt, List.filterMap_map]
    induction c.edits with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨q, o⟩ := e
      cases q with
      | nil =>
        -- the head: `opOut` reads an op's raw, which `thinE` keeps, and `thinSrc` has the
        -- same files and texts, so the two render the same line
        simp only [List.filterMap_cons, thinE, Function.comp_def, dif_pos]
        exact congrArg (opOut src o :: ·) ih
      | cons k ks => simpa [List.filterMap_cons, thinE] using ih
  rw [h2]

theorem mergeIds_thin (S : List (Change R)) : Fold.mergeIds (S.map thin) = Fold.mergeIds S := by
  simp only [Fold.mergeIds, List.filter_map, List.map_map]
  have : (Fold.isMerge ∘ thin) = Fold.isMerge := funext isMerge_thin
  rw [this]; rfl

theorem depEdges_thin (S : List (Change R)) : Fold.depEdges (S.map thin) = Fold.depEdges S := by
  simp only [Fold.depEdges, List.flatMap_map]; rfl

theorem changes_thin (src : Src) : changes (thinSrc src) = changes src := by
  simp only [changes, thinSrc, List.filter_map, List.map_map, mergeIds_thin]
  have hf : ((fun c => decide (c.id ∉ Fold.mergeIds src.store)) ∘ thin) =
      fun c => decide (c.id ∉ Fold.mergeIds src.store) := rfl
  rw [hf]
  congr 1; funext c
  simp only [Function.comp, ChangeInfo.folded, changeInfo_thin, Fold.foldedDeps, mergeIds_thin,
    depEdges_thin]; rfl

theorem conflictedInodes_thin (src : Src) : conflictedInodes (thinSrc src) = conflictedInodes src := by
  simp only [conflictedInodes, thinSrc, nidOf_thin]

theorem conflicts_thin (src : Src) : conflicts (thinSrc src) = conflicts src := by
  simp only [conflicts, files_thin, conflictedInodes_thin]

theorem landed_thin (src : Src) : (thinSrc src).landed = src.landed.map thin := by
  simp only [Src.landed, thinSrc, List.filter_map]; rfl

theorem owner_thin (src : Src) (p : Path) (x : Nat) :
    owner (thinSrc src) p x = (owner src p x).map thin := by
  simp only [owner, landed_thin, List.find?_map]
  congr 2; funext c; simp [insertsB_thin]

theorem changeAt_thin (src : Src) (i : ChangeId) :
    Views.changeAt (thinSrc src) i = (Views.changeAt src i).map thin := by
  simp only [Views.changeAt, thinSrc, List.find?_map]; rfl

theorem group_thin : ∀ L : List (Lines.OpId × Change R),
    group (L.map fun y => (y.1, thin y.2)) = group L
  | [] => rfl
  | (x, c) :: L => by
    simp only [List.map_cons, group, group_thin L]; rfl

theorem mapM_owner {α : Type} (g : Nat → Option α) (f : α → α) : ∀ d : List Nat,
    d.mapM (fun x => ((g x).map f).map (x, ·)) =
      (d.mapM fun x => (g x).map (x, ·)).map (List.map fun y => (y.1, f y.2))
  | [] => rfl
  | x :: d => by
    simp only [List.mapM_cons, mapM_owner g f d]
    cases g x <;> simp
    cases List.mapM (fun x => (g x).map (x, ·)) d <;> simp

theorem blame_thin (src : Src) (f : Nat) : blame (thinSrc src) f = blame src f := by
  unfold blame
  simp only [owner_thin]
  show (do let d ← src.doc f; let owned ← d.mapM _; pure (group owned)) = _
  cases src.doc f with
  | none => rfl
  | some d =>
    simp only [mapM_owner]
    show (Option.map _ (List.mapM (fun x => (owner src (fileKey f) x).map (x, ·)) d)).bind _ =
      (List.mapM (fun x => (owner src (fileKey f) x).map (x, ·)) d).bind _
    generalize List.mapM (fun x => (owner src (fileKey f) x).map (x, ·)) d = r
    cases r with
    | none => rfl
    | some L => exact congrArg some (group_thin L)

theorem fileHits_thin (src : Src) (n : String) (x : Nat × List String) :
    Views.fileHits (thinSrc src) (owner (thinSrc src)) n x = Views.fileHits src (owner src) n x := by
  unfold Views.fileHits
  show (match src.doc x.1 with | none => [] | some d => _) = _
  cases src.doc x.1 with
  | none => rfl
  | some d =>
    simp only [owner_thin, Option.map_map]; rfl

theorem searchLines_thin (src : Src) (n : String) :
    Views.searchLines (thinSrc src) (owner (thinSrc src)) n = Views.searchLines src (owner src) n := by
  unfold Views.searchLines
  rw [files_thin]; congr 1; funext x; exact fileHits_thin src n x

theorem editsOf_thin (src : Src) (c : Change R) :
    Views.editsOf (thinSrc src) (thin c) = Views.editsOf src c := by
  simp only [Views.editsOf, writes_thin, insIds_thin, delIds_thin, files_thin]

theorem history_thin (src : Src) (p : List String) : Views.history (thinSrc src) p = Views.history src p := by
  simp only [Views.history, files_thin, changes_thin]

theorem histories_thin (src : Src) : Views.histories (thinSrc src) = Views.histories src := by
  simp only [Views.histories, history_thin]; rfl

/-- **Every query answers the same on the thinned source.** -/
theorem answer_thin (src : Src) (q : Query) : answer (thinSrc src) q = answer src q := by
  cases q with
  | change i =>
    simp only [answer, changeAt_thin]
    cases Views.changeAt src i with
    | none => rfl
    | some c => simp only [Option.map_some, changeInfo_thin, editsOut, editsOf_thin, withOps_thin]; rfl
  | blame q =>
    simp only [answer]
    show (match resolve src q with | none => _ | some f => _) = _
    cases resolve src q <;> simp [blame_thin] <;> rfl
  | bundle =>
    simp only [answer, changes_thin, conflictsOut, conflicts_thin, blamesOut, blame_thin]; rfl
  | search n =>
    simp only [answer, searchLines_thin]; rfl
  | changes => simp only [answer, changes_thin]
  | conflicts => simp only [answer, conflicts_thin]; rfl
  | history q => simp only [answer, history_thin]
  | histories => simp only [answer, histories_thin]
  | _ => rfl

/-! ## Expanding straight to thin changes -/

/-- A compact edit as a thin edit: no past to compute. -/
def thinEdit : CEdit → Edit R
  | .tree i r => ⟨[], (⟨i, r, []⟩ : Tree.Op)⟩
  | .line k ks i r => ⟨k :: ks, (⟨i, r, []⟩ : Lines.Op)⟩

theorem expandEditsF_thin (base : Path → List Nat) :
    ∀ (acc : Agent.Acc) (es : List CEdit), (expandEditsF base acc es).map thinE = es.map thinEdit
  | _, [] => rfl
  | acc, e :: es => by
    unfold expandEditsF
    simp only [List.map_cons, expandEditsF_thin base _ es]
    congr 1
    cases e <;> rfl

/-- A compact change, expanded without pasts. -/
def expandT (o : CObj) : Change R := ⟨o.id, o.deps, o.edits.map thinEdit, o.reads, o.info⟩

theorem expandT_eq (st : FState) (o : CObj) : expandT o = thin (expandF st o) := by
  simp only [expandT, thin, expandF, expandEditsF_thin]

/-- The changes of a fast state in store order, expanded thin. -/
def storeOfT (st : FState) : List (Change R) :=
  st.storeOrder.toList.filterMap fun c => st.changes[c]?.map expandT

theorem storeOfT_eq (st : FState) : storeOfT st = (storeOfF st).map thin := by
  simp only [storeOfT, storeOfF, List.map_filterMap]
  congr 1; funext c
  cases st.changes[c]? <;> simp [expandT_eq st]

/-- `srcOfF` with a thin store (`srcOfT_eq`). -/
def srcOfT (st : FState) : Src :=
  ⟨storeOfT st, st.main.toList, fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines,
    (st.head.get treePath).treeOps.toList, fun x => st.texts[x]?.map (·.toList)⟩

theorem srcOfT_eq (st : FState) : srcOfT st = thinSrc (srcOfF st) := by
  unfold srcOfT thinSrc; rw [storeOfT_eq]; rfl

/-- **The thin source answers every query as the forge does.** -/
theorem answer_srcOfT (st : FState) (q : Query) : answer (srcOfT st) q = answer (Src.ofF st) q := by
  rw [srcOfT_eq, answer_thin, Agent.srcOfF_eq]

end Mochi.Forge.Thin
