import Mochi.Impl.Agent.CliProof
import Mochi.Impl.Agent.ReplyEffect
import Init.Data.String.Lemmas.Pattern.Find.Char
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred

/-! C4: workspace creation writes its base checkout, with the existing
exclusion of `.mochi` paths, and writes only checkout files and metadata. -/

namespace Mochi.Impl.Agent.WorkspaceCheckout
open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- Successful explicit-base creation takes the checkout branch. -/
theorem wsNew_actions (name : String) (base : Option ChangeId) (j : Bool)
    (inp : Input) (o l : Bytes) (st : FState) (i : ChangeId)
    (hbase : base = some i)
    (hok : exitOf (runAOn (.wsNew name base j) inp o l st) = some exitOk) :
    runAOn (.wsNew name base j) inp o l st =
      checkoutActs inp.now j name st (st.changeView i) (wsDir name) (.change i) := by
  subst base
  simp only [runAOn, ACmd.json] at hok ⊢
  split
  · next hn => simp only [hn, ↓reduceIte, exitOf_failA] at hok; cases hok
  · next hn =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hok
    split
    · next he => simp only [he, ↓reduceIte, exitOf_failA] at hok; cases hok
    · next he =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hok
      split
      · rfl
      · next hm => simp only [hm, Bool.false_eq_true, ↓reduceIte, exitOf_failA] at hok; cases hok

private theorem split_slash (pre post : List Char)
    (hp : '/' ∉ pre) (hs : '/' ∉ post) :
    ∀ d tail, d ++ '/' :: tail = pre ++ '/' :: post → d = pre := by
  induction pre with
  | nil =>
    intro d tail h
    cases d with
    | nil => rfl
    | cons c ds =>
      have hh := List.cons.inj h
      have hm : '/' ∈ ds ++ '/' :: tail := List.mem_append_right _ (.head _)
      have hm' : '/' ∈ post := hh.2 ▸ hm
      exact False.elim (hs hm')
  | cons c cs ih =>
    intro d tail h
    cases d with
    | nil =>
      have hh := List.cons.inj h
      exact False.elim (hp (by simp [← hh.1]))
    | cons a ds =>
      have hh := List.cons.inj h
      have hd := ih (fun hm => hp (.tail _ hm)) ds tail hh.2
      simp [hh.1, hd]
private theorem underDir_ne_store (dir : String) (hdir : dir ≠ ".mochi") (p : List String) :
    underDir dir p ≠ objFile ∧ underDir dir p ≠ logFile := by
  constructor <;> intro h
  all_goals
    have he := congrArg String.toList h
    simp only [underDir, objFile, logFile, String.toList_append] at he
    simp only [List.append_assoc] at he
    have hd : dir.toList = ".mochi".toList :=
      by
        first
        | exact split_slash ".mochi".toList "objects".toList (by decide) (by decide) dir.toList _ he
        | exact split_slash ".mochi".toList "log".toList (by decide) (by decide) dir.toList _ he
    exact hdir (String.toList_inj.mp hd)
private theorem wsDir_ne_metadata (name : String) : wsDir name ≠ ".mochi" := by
  unfold wsDir
  split
  · next hn =>
    intro h; subst name
    exact (show ".mochi".contains '/' ≠ true by simp [String.contains_char_eq]) hn
  · intro h
    have he := congrArg String.toList h
    simp only [String.toList_append] at he
    cases he

/-- Workspace-relative destinations are never either protected store file. -/
theorem safeWrite_workspace (name : String) (p : List String) (b : Bytes) :
    safeWrite (underDir (wsDir name) p) b = .write (underDir (wsDir name) p) b := by
  obtain ⟨ho, hl⟩ := underDir_ne_store (wsDir name) (wsDir_ne_metadata name) p
  simp [safeWrite, ho, hl]

/-- Metadata writes use the same workspace directory and safe-write guard. -/
theorem safeWrite_metadata (name : String) (b : Bytes) :
    safeWrite (wsDir name ++ "/" ++ createdMark) b = .write (wsDir name ++ "/" ++ createdMark) b ∧
    safeWrite (startFile (wsDir name)) b = .write (startFile (wsDir name)) b ∧
    safeWrite (baseFile (wsDir name)) b = .write (baseFile (wsDir name)) b ∧
    safeWrite (readsFile (wsDir name)) b = .write (readsFile (wsDir name)) b ∧
    safeWrite (modesFile (wsDir name)) b = .write (modesFile (wsDir name)) b := by
  constructor
  · simpa [underDir, pathStr, createdMark] using safeWrite_workspace name [".mochi", "created"] b
  constructor
  · simpa [underDir, pathStr, startFile, String.append_assoc] using safeWrite_workspace name [".mochi", "start"] b
  constructor
  · simpa [underDir, pathStr, baseFile, String.append_assoc] using safeWrite_workspace name [".mochi", "base"] b
  constructor
  · simpa [underDir, pathStr, readsFile, String.append_assoc] using safeWrite_workspace name [".mochi", "reads"] b
  · simpa [underDir, pathStr, modesFile, String.append_assoc] using safeWrite_workspace name [".mochi", "modes"] b

private theorem mapM_flatMap {α β γ : Type} (f : α → Option β)
    (g : α → List γ) (k : β → List γ)
    (hrel : ∀ x y, f x = some y → g x = k y) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → xs.flatMap g = ys.flatMap k := by
  intro xs
  induction xs with
  | nil => intro ys h; simp at h; subst ys; rfl
  | cons x xs ih =>
    intro ys h
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases hs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hs] at h
      | some bs =>
        simp only [List.mapM_cons, hx, hs, bind, Option.bind, pure,
          Option.some.injEq] at h
        subst ys
        simp only [List.flatMap_cons, hrel x y hx, ih bs hs]

private theorem filtered_flatMap {α β : Type} (xs : List α) (p : α → Bool)
    (f : α → List β) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx, ih]

/-- When checkout is clean there are no conflict-side writes. -/
theorem checkout_fileActs (st : FState) (v : FView) (dir : String)
    (W : Workspace) (hco : v.checkout = some W) :
    ((liveFiles (v.get treePath).treeOps.toList
      (lenientTree (v.get treePath).treeOps.toList)).filter
        (fun x => !x.2.contains ".mochi")).flatMap (fileActs st v dir) =
    W.flatMap (fun x => if x.1.contains ".mochi" then [] else
      [mkParent dir x.1, safeWrite (underDir dir x.1) x.2]) := by
  unfold FView.checkout at hco
  cases ht : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => simp [ht] at hco
  | some t =>
    simp only [ht] at hco
    rw [lenientTree_clean ht]
    rw [filtered_flatMap]
    apply mapM_flatMap _ _ _ ?_ _ _ hco
    intro ⟨f, p⟩ ⟨q, b⟩ hval
    cases hl : v.fileLines f with
    | none => simp [hl] at hval
    | some ls =>
      simp only [hl, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at hval
      rcases hval with ⟨rfl, rfl⟩
      simp [fileActs, hl]

/-- Creation writes every non-metadata checkout entry at its own path. -/
theorem checkout_writes (now : Nat) (j : Bool) (name : String) (st : FState)
    (v : FView) (marker : Base) (W : Workspace) (hco : v.checkout = some W)
    (p : List String) (b : Bytes) (hmem : (p, b) ∈ W) (hp : p.contains ".mochi" = false) :
    .write (underDir (wsDir name) p) b ∈ checkoutActs now j name st v (wsDir name) marker := by
  simp only [checkoutActs]
  rw [checkout_fileActs st v (wsDir name) W hco]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(p, b), hmem, by
    have hp' : ".mochi" ∉ p := by simpa using hp
    simp [hp', safeWrite_workspace]⟩

/-- The four workspace bookkeeping files; no directory-prefix exception. -/
def MetadataPath (name q : String) : Prop :=
  q = wsDir name ++ "/" ++ createdMark ∨ q = startFile (wsDir name) ∨
    q = baseFile (wsDir name) ∨ q = readsFile (wsDir name) ∨ q = modesFile (wsDir name)

private theorem checkoutOut_no_write (j : Bool) (name dir : String) (marker : Base)
    (n : Nat) (cf : List (List String)) (q : String) (b : Bytes) :
    .write q b ∉ checkoutOut j name dir marker n cf := by
  cases j <;> simp [checkoutOut, outJ, say]

/-- A clean checkout writes only its entries or the four metadata files. -/
theorem checkout_writes_only (now : Nat) (j : Bool) (name : String) (st : FState)
    (v : FView) (marker : Base) (W : Workspace) (hco : v.checkout = some W)
    (q : String) (b : Bytes)
    (hw : .write q b ∈ checkoutActs now j name st v (wsDir name) marker) :
    MetadataPath name q ∨ ∃ p, (p, b) ∈ W ∧ p.contains ".mochi" = false ∧
      q = underDir (wsDir name) p := by
  simp only [checkoutActs] at hw
  rw [checkout_fileActs st v (wsDir name) W hco] at hw
  rw [(safeWrite_metadata name []).1,
    (safeWrite_metadata name (createdMark ++ "\n").toUTF8.toList).2.1,
    (safeWrite_metadata name marker.render.toUTF8.toList).2.2.1,
    (safeWrite_metadata name []).2.2.2.1,
    (safeWrite_metadata name (modesText (v.get treePath).treeOps.toList
      ((liveFiles (v.get treePath).treeOps.toList
        (lenientTree (v.get treePath).treeOps.toList)).filter
          fun (_, p) => !p.contains ".mochi"))).2.2.2.2] at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
    Action.write.injEq, reduceCtorEq, false_or, or_false, checkoutOut_no_write,
    event] at hw
  rcases hw with ((⟨rfl, _⟩ | ⟨rfl, _⟩) | hfile) | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · obtain ⟨⟨p, bytes⟩, hp, ha⟩ := List.mem_flatMap.mp hfile
    dsimp only at ha
    cases hm : p.contains ".mochi" with
    | true => rw [hm] at ha; simp at ha
    | false =>
      rw [hm] at ha
      simp only [mkParent, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
        or_false, safeWrite_workspace, reduceCtorEq, false_or, Action.write.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact .inr ⟨p, hp, hm, rfl⟩
  · exact .inl (.inr (.inr (.inl rfl)))
  · exact .inl (.inr (.inr (.inr (.inl rfl))))
  · exact .inl (.inr (.inr (.inr (.inr rfl))))

/-- S0's write projection records exactly the write actions, including bytes. -/
theorem mem_writesOf (acts : List Action) (q : String) (b : Bytes) :
    (q, b) ∈ writesOf acts ↔ .write q b ∈ acts := by
  simp only [writesOf, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a <;> simp_all
  · intro h
    exact ⟨.write q b, h, rfl⟩

/-- C4, forward: every checkout file outside the reserved metadata namespace
is written at its own workspace path. The path premise is necessary: checkout
itself can contain `.mochi`, but workspace creation deliberately excludes it. -/
theorem wsNew_is_checkout (name : String) (base : Option ChangeId) (j : Bool)
    (inp : Input) (o l : Bytes) (st : FState) (i : ChangeId) (W : Workspace)
    (hbase : base = some i)
    (hok : exitOf (runAOn (.wsNew name base j) inp o l st) = some exitOk)
    (hco : (st.changeView i).checkout = some W)
    (hpaths : ∀ p b, W.lookup p = some b → p.contains ".mochi" = false) :
    ∀ p b, W.lookup p = some b →
      (underDir (wsDir name) p, b) ∈ writesOf (runAOn (.wsNew name base j) inp o l st) := by
  intro p b hp
  apply (mem_writesOf _ _ _).mpr
  rw [wsNew_actions name base j inp o l st i hbase hok]
  have hm : (p, b) ∈ W := by
    obtain ⟨a, bs, rfl, _⟩ := List.lookup_eq_some_iff.mp hp
    simp
  exact checkout_writes inp.now j name st (st.changeView i) (.change i) W hco p b hm (hpaths p b hp)

/-- C4, converse: every write is a checkout entry or one of four metadata
files. No checkout-path hypothesis, state invariant, or hash assumption. -/
theorem wsNew_writes_only (name : String) (base : Option ChangeId) (j : Bool)
    (inp : Input) (o l : Bytes) (st : FState) (i : ChangeId) (W : Workspace)
    (hbase : base = some i)
    (hok : exitOf (runAOn (.wsNew name base j) inp o l st) = some exitOk)
    (hco : (st.changeView i).checkout = some W)
    (q : String) (b : Bytes)
    (hw : (q, b) ∈ writesOf (runAOn (.wsNew name base j) inp o l st)) :
    MetadataPath name q ∨ ∃ p, (p, b) ∈ W ∧ p.contains ".mochi" = false ∧
      q = underDir (wsDir name) p := by
  apply checkout_writes_only inp.now j name st (st.changeView i) (.change i) W hco q b
  rw [← wsNew_actions name base j inp o l st i hbase hok]
  exact (mem_writesOf _ _ _).mp hw

/-- Outside the four metadata files, both directions characterize writes exactly,
including bytes, without assuming checkout uniqueness or path admissibility. -/
theorem wsNew_checkout_iff (name : String) (base : Option ChangeId) (j : Bool)
    (inp : Input) (o l : Bytes) (st : FState) (i : ChangeId) (W : Workspace)
    (hbase : base = some i)
    (hok : exitOf (runAOn (.wsNew name base j) inp o l st) = some exitOk)
    (hco : (st.changeView i).checkout = some W)
    (q : String) (b : Bytes) (hmeta : ¬ MetadataPath name q) :
    (q, b) ∈ writesOf (runAOn (.wsNew name base j) inp o l st) ↔
      ∃ p, (p, b) ∈ W ∧ p.contains ".mochi" = false ∧ q = underDir (wsDir name) p := by
  constructor
  · intro hw
    rcases wsNew_writes_only name base j inp o l st i W hbase hok hco q b hw with hm | hf
    · exact False.elim (hmeta hm)
    · exact hf
  · rintro ⟨p, hp, hn, rfl⟩
    apply (mem_writesOf _ _ _).mpr
    rw [wsNew_actions name base j inp o l st i hbase hok]
    exact checkout_writes inp.now j name st (st.changeView i) (.change i) W hco p b hp hn

private theorem empty_flat (env : Env) : FL.flatten env FL.empty = some [] := by
  simp [FL.flatten, FL.empty, FL.zombie, FL.order, FL.rankedOK, FL.rankList,
    FL.liveOf, FL.chainF, FL.ops, FL.walk, FL.withRank, FL.alive, aKey]

private def reservedState : FState :=
  { mainSet := ({} : Std.HashSet Nat).insert 1
    snaps := ({} : Std.HashMap Nat PMapF).insert 1
      (({} : PMapF).insert treePath (.tree #[⟨1, .mk .root ".mochi" .file, []⟩] {})) }
private theorem reserved_fileLines (f : Tree.Inode) :
    (reservedState.changeView 1).fileLines f = some [] := by
  simp [reservedState, FState.changeView, FState.snapAt, PMapF.get, FView.fileLines,
    FRC.asLines, FRC.empty, treePath, fileKey, empty_flat, Std.HashMap.getD_insert]
private theorem reserved_checkout : (reservedState.changeView 1).checkout = some [([".mochi"], [])] := by
  unfold FView.checkout
  simp only [reserved_fileLines]
  simp [reservedState, FState.changeView, FState.snapAt, PMapF.get, FRC.treeOps, treePath]
  cbv
private theorem reserved_actions :
    runAOn (.wsNew "c4" (some 1) false) {} [] [] reservedState =
      checkoutActs 0 false "c4" reservedState (reservedState.changeView 1) (wsDir "c4") (.change 1) := by
  simp [runAOn, ACmd.json, validWsName, String.all_bool_eq, reservedState]
private theorem reserved_ok : exitOf (runAOn (.wsNew "c4" (some 1) false) {} [] [] reservedState) = some exitOk := by
  rw [reserved_actions]
  unfold checkoutActs
  exact exitOf_append_exit2 _ _ _

/-- Regression for the missing premise in the original C4 draft: a successful
creation may omit a checkout path in the reserved metadata namespace. -/
theorem reserved_checkout_counterexample :
    ∃ (st : FState) (W : Workspace),
      (st.changeView 1).checkout = some W ∧
      exitOf (runAOn (.wsNew "c4" (some 1) false) {} [] [] st) = some exitOk ∧
      W.lookup [".mochi"] = some [] ∧
      ("ws/c4/.mochi", []) ∉ writesOf (runAOn (.wsNew "c4" (some 1) false) {} [] [] st) := by
  refine ⟨reservedState, [([".mochi"], [])], reserved_checkout, reserved_ok, rfl, ?_⟩
  intro hw
  rcases wsNew_writes_only "c4" (some 1) false {} [] [] reservedState 1
      [([".mochi"], [])] rfl reserved_ok reserved_checkout "ws/c4/.mochi" [] hw with hm | hf
  · simp [MetadataPath, wsDir, String.contains_char_eq, createdMark, startFile, baseFile, readsFile,
      modesFile] at hm
  · obtain ⟨p, hp, hn, _⟩ := hf
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    simp at hn

#print axioms wsNew_is_checkout
#print axioms wsNew_writes_only
#print axioms wsNew_checkout_iff
#print axioms reserved_checkout_counterexample

end Mochi.Impl.Agent.WorkspaceCheckout





