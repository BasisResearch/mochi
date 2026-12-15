import Mochi.Impl.Fast.Snapshot
import Mochi.Impl.Fast.TreeFast
import Mochi.Impl.Fast.DiffSame

/-!
# The fast snapshot with hash maps

`FView.snapshot` scans lists inside loops over the files: `wantedDirs`
deduplicates with `eraseDups`, `keep` tests `wanted.contains` and checks every
live entry for a file ancestor, `pathOf` looks up each level in a list,
`Tree.kindOf` scans every tree op, `toMake` scans `kept`, and the line diffs
look up each kept file in the workspace list. `snapshotF` makes the same
traversals in the same order with hash sets and maps in place of those scans,
and `snapshot_eq_snapshotF` proves it equal, with no hypotheses; the `csimp`
theorem makes compiled code use it, so `Twin` and every other theorem about
`FView.snapshot` hold unchanged. (The tree flattening it calls is already the
hash-map `TreeK.flattenF`, by `TreeK.flatten_csimp`.)
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

/-! ## Generic helpers -/

section
variable {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]

/-- A map from a list of pairs; the first pair for a key wins, as in `lookup`. -/
def firstMap (l : List (α × β)) : Std.HashMap α β := l.foldr (fun e m => m.insert e.1 e.2) ∅

theorem firstMap_get (l : List (α × β)) (a : α) : (firstMap l)[a]? = l.lookup a := by
  induction l with
  | nil => simp [firstMap]
  | cons e l ih =>
    obtain ⟨k, x⟩ := e
    simp only [firstMap, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have h1 : (k == a) = false := by simpa using h
      have h2 : (a == k) = false := by simpa using Ne.symm h
      simp [h1, h2, ih]

/-- `eraseDups` in linear time. -/
def dedupH (seen : Std.HashSet α) : List α → List α
  | [] => []
  | a :: l => if seen.contains a then dedupH seen l else a :: dedupH (seen.insert a) l

theorem dedupH_eq (l : List α) : ∀ seen : Std.HashSet α,
    dedupH seen l = (l.filter fun x => !seen.contains x).eraseDups := by
  induction l with
  | nil => intro seen; simp [dedupH]
  | cons a l ih =>
    intro seen
    simp only [dedupH, List.filter_cons]
    by_cases ha : seen.contains a
    · simp [ha, ih]
    · have ha' : seen.contains a = false := by simpa using ha
      simp only [ha', Bool.not_false, if_true, List.eraseDups_cons, ih, List.filter_filter,
        Bool.false_eq_true, ite_false]
      congr 2
      apply List.filter_congr
      intro x _
      rw [Std.HashSet.contains_insert]
      cases h : seen.contains x <;> cases h' : (x == a) <;> simp_all [beq_iff_eq] <;>
        exact fun e => h' e.symm

theorem dedupH_empty (l : List α) : dedupH ∅ l = l.eraseDups := by
  rw [dedupH_eq]
  have : l.filter (fun x => !(∅ : Std.HashSet α).contains x) = l := List.filter_eq_self.2 (by simp)
  rw [this]

end

/-! ## The pieces -/

def wantedDirsF (W : Workspace) : List (List String) :=
  dedupH ∅ (W.flatMap fun (path, _) => (List.range path.length).filterMap fun k =>
    if k = 0 then none else some (path.take k))

theorem wantedDirsF_eq (W : Workspace) : wantedDirsF W = wantedDirs W := by
  simp only [wantedDirsF, wantedDirs, dedupH_empty]

def pathOfM (m : Std.HashMap Tree.Inode Tree.Loc) : Nat → Tree.Parent → Option (List String)
  | _, .root => some []
  | 0, .inode _ => none
  | n + 1, .inode f => do
    let (p, nm) ← m[f]?
    let ps ← pathOfM m n p
    pure (ps ++ [nm])

theorem pathOfM_eq (t : List (Tree.Inode × Tree.Loc)) :
    ∀ n p, pathOfM (firstMap t) n p = pathOf t n p
  | _, .root => by cases ‹Nat› <;> simp [pathOfM, pathOf]
  | 0, .inode _ => rfl
  | n + 1, .inode f => by
    simp only [pathOfM, pathOf, firstMap_get]
    cases t.lookup f with
    | none => rfl
    | some l => simp only [Option.bind_some, pathOfM_eq t n]

/-- Each inode's kind (the first `mk` wins, as in `Tree.kindOf`). -/
def kindMapT (ops : List Tree.Op) : Std.HashMap Tree.Inode Tree.Kind :=
  ops.foldr (fun o m => match o.raw with
    | .mk _ _ k => m.insert o.id k
    | _ => m) ∅

theorem kindMapT_get (ops : List Tree.Op) (f : Tree.Inode) : (kindMapT ops)[f]? = Tree.kindOf ops f := by
  induction ops with
  | nil => simp [kindMapT, Tree.kindOf]
  | cons o ops ih =>
    simp only [kindMapT, Tree.kindOf, List.foldr_cons, List.findSome?_cons] at ih ⊢
    cases hr : o.raw with
    | mk p n k =>
      simp only
      rw [Std.HashMap.getElem?_insert]
      by_cases hf : o.id = f
      · simp [hf]
      · have : (o.id == f) = false := by simp; exact hf
        simp [this, hf, ih]
    | mv => simp [ih]
    | rm => simp [ih]
    | chmod => simp [ih]

/-- A proper prefix of `p` is `p.take k` for some `k < p.length`. -/
theorem properPrefix_iff (q p : List String) :
    (q.isPrefixOf p && q != p) = true ↔ ∃ k, k < p.length ∧ q = p.take k := by
  rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix, bne_iff_ne]
  constructor
  · rintro ⟨hp, hne⟩
    refine ⟨q.length, ?_, List.prefix_iff_eq_take.1 hp⟩
    have hle := hp.length_le
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (List.IsPrefix.eq_of_length hp h) hne
  · rintro ⟨k, hk, rfl⟩
    refine ⟨List.take_prefix k p, fun h => ?_⟩
    have := congrArg List.length h
    simp at this; omega

/-- The "no live ancestor is a file" check, by looking up `p`'s proper
prefixes in the set of live file paths. -/
theorem all_prefix_eq {γ : Type} (live : List (Tree.Inode × List String × Bool × γ)) (p : List String) :
    (live.all fun e' => !(e'.2.1.isPrefixOf p && e'.2.1 != p) || !e'.2.2.1) =
      (List.range p.length).all fun k =>
        !(Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))).contains (p.take k) := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.mem_range,
    Std.HashSet.contains_ofList]
  constructor
  · intro h k hk
    rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨e', he'f, heq⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
    obtain ⟨he', hfile⟩ := List.mem_filter.1 he'f
    rcases h e' he' with h1 | h1
    · have : (e'.2.1.isPrefixOf p && e'.2.1 != p) = true := (properPrefix_iff _ _).2 ⟨k, hk, heq⟩
      rw [this] at h1; cases h1
    · rw [hfile] at h1; cases h1
  · intro h e' he'
    cases hf : e'.2.2.1
    · exact Or.inr rfl
    · left
      cases hpp : (e'.2.1.isPrefixOf p && e'.2.1 != p)
      · rfl
      · obtain ⟨k, hk, heq⟩ := (properPrefix_iff _ _).1 hpp
        have := h k hk
        rw [Bool.eq_false_iff] at this
        exact absurd (List.contains_iff_mem.2 (List.mem_map.2 ⟨e', List.mem_filter.2 ⟨he', hf⟩, heq⟩)) this


/-- `all_prefix_eq` with the set unfolded to list membership. -/
theorem all_prefix_eq' {γ : Type} (live : List (Tree.Inode × List String × Bool × γ)) (p : List String) :
    (live.all fun e' => !(e'.2.1.isPrefixOf p && e'.2.1 != p) || !e'.2.2.1) =
      (List.range p.length).all fun k => !((live.filter (·.2.2.1)).map (·.2.1)).contains (p.take k) := by
  rw [all_prefix_eq]; simp only [Std.HashSet.contains_ofList]

/-! ## The snapshot -/

/-- `lineOps`, skipping the diff when the file is unchanged (`diffLinesF_same`). -/
def BuildF.lineOpsF (b : BuildF) (v : FView) (f : Tree.Inode) (old : List (Nat × Bytes)) (new : List Bytes) :
    BuildF :=
  if old.map (·.2) == new then b else b.lineOps v f old new

theorem BuildF.lineOpsF_eq (b : BuildF) (v : FView) (f : Tree.Inode) (old : List (Nat × Bytes))
    (new : List Bytes) : b.lineOpsF v f old new = b.lineOps v f old new := by
  unfold lineOpsF
  split
  · rename_i h
    unfold lineOps
    rw [diffLinesF_same old new b.next (by simpa using h)]
    simp
  · rfl

/-- `FView.snapshot` with hash sets and maps in place of its list scans. -/
def FView.snapshotF (v : FView) (W : Workspace) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  let wanted : List (List String × Bool) := (wantedDirsF W).map (·, false) ++ W.map fun (p, _) => (p, true)
  let wantedS := Std.HashSet.ofList wanted
  let km := kindMapT tops
  let live : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, if isFile then v.fileLines f else none)
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) : Bool :=
    wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let keptS := Std.HashSet.ofList (kept.map (·.2.1))
  let toMake := (wanted.map (·.1)).filter (fun p => !keptS.contains p)
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let wm := firstMap W
  let b3 := kept.foldl (fun b e => match e.2.2.2, wm[e.2.1]? with
    | some old, some bytes => b.lineOpsF v e.1 old (splitLines bytes)
    | _, _ => b) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

theorem any_path_eq {γ : Type} (kept : List (Tree.Inode × List String × γ)) (p : List String) :
    kept.any (·.2.1 == p) = (kept.map (·.2.1)).contains p := by
  induction kept with
  | nil => rfl
  | cons e kept ih =>
    have : (e.2.1 == p) = (p == e.2.1) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    simp [List.any_cons, ih, this]

theorem snapshot_eq_snapshotF (v : FView) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) :
    v.snapshot W cid deps info next rd = v.snapshotF W cid deps info next rd := by
  unfold FView.snapshot FView.snapshotF
  simp only [wantedDirsF_eq, kindMapT_get, pathOfM_eq, Std.HashSet.contains_ofList, firstMap_get,
    all_prefix_eq', any_path_eq, BuildF.lineOpsF_eq]
  rfl

@[csimp] theorem snapshot_csimp : @FView.snapshot = @FView.snapshotF := by
  funext v W cid deps info next rd; exact snapshot_eq_snapshotF v W cid deps info next rd

/-! ## The workspace check -/

/-- `wfB` with hash sets: distinct paths, nonempty components, and no path a
proper prefix of another. -/
def wfBF (W : Workspace) : Bool :=
  let paths := W.map (·.1)
  let S := Std.HashSet.ofList paths
  dedupH ∅ paths == paths && W.all (fun x => decide (x.1 ≠ []) && x.1.all (· != "")) &&
    W.all fun x => (List.range x.1.length).all fun k => !S.contains (x.1.take k)

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.Nodup
  | _, [], _ => List.nodup_nil
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_eraseDups n _ ?_⟩
    · have := (List.mem_filter.1 (List.mem_eraseDups.1 hm)).2
      simp at this
    · have := List.length_filter_le (fun b => !b == a) as
      simp at h; omega
  | 0, _ :: _, h => by simp at h

theorem eraseDups_eq_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups = l ↔ l.Nodup := by
  constructor
  · intro h; rw [← h]; exact nodup_eraseDups _ l (Nat.le_refl _)
  · intro h
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.nodup_cons] at h
      rw [List.eraseDups_cons, List.filter_eq_self.2, ih h.2]
      intro b hb
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      rintro rfl; exact h.1 hb

theorem wfB_eq_wfBF (W : Workspace) : Cli.wfB W = wfBF W := by
  unfold Cli.wfB wfBF
  have h1 : decide (W.map (·.1)).Nodup = (dedupH ∅ (W.map (·.1)) == W.map (·.1)) := by
    rw [dedupH_empty]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, beq_iff_eq, eraseDups_eq_iff]
  have h3 : (W.all fun x => W.all fun y => !(x.1.isPrefixOf y.1) || x.1 == y.1) =
      W.all fun x => (List.range x.1.length).all fun k =>
        !(Std.HashSet.ofList (W.map (·.1))).contains (x.1.take k) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.mem_range,
      Std.HashSet.contains_ofList]
    constructor
    · intro h y hy k hk
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨x, hx, heq⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
      have hpre : x.1.isPrefixOf y.1 = true := by
        rw [heq, List.isPrefixOf_iff_prefix]; exact List.take_prefix k y.1
      rcases h x hx y hy with h' | h'
      · rw [hpre] at h'; cases h'
      · have := congrArg List.length h'
        rw [heq] at this; simp at this; omega
    · intro h x hx y hy
      cases hp : x.1.isPrefixOf y.1
      · exact Or.inl rfl
      · right
        by_cases hne : x.1 = y.1
        · exact hne
        · exfalso
          obtain ⟨k, hk, heq⟩ := (properPrefix_iff x.1 y.1).1 (by simp [hp, hne])
          have := h y hy k hk
          rw [Bool.eq_false_iff] at this
          exact this (List.contains_iff_mem.2 (List.mem_map.2 ⟨x, hx, heq⟩))
  dsimp only
  rw [h1, h3]

@[csimp] theorem wfB_csimp : @Cli.wfB = @wfBF := by
  funext W; exact wfB_eq_wfBF W

end Mochi.Impl.Fast
