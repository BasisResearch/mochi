import Mochi.Forge.Views

/-!
# A path's full history (C16-R-follow)

`Views.history` lists the changes that wrote the files now at or under a path, by inode, so a file
removed and created again at the same path loses its earlier changes (production's
coord/tasks.json showed 7). `historyP` follows the path (lead, 2026-12-10, option (b)): the files
ever given a path at or under it, where an inode's paths are each place a `mk` or `mv` op put it
under each path its parent was ever given (`everPaths`). `history_sub_historyP`: it keeps every
change `history` lists. `filesEverM_eq`: the same from one pass over the ops.
-/

namespace Mochi.Forge.Views
open Mochi.Impl Mochi.Forge.Repo

/-- Where an op puts an inode: `mk` puts its own id, `mv` the inode it moves. -/
def placeOp (o : Tree.Op) : Option (Tree.Inode × Tree.Loc) :=
  match o.raw with
  | .mk par nm _ => some (o.id, (par, nm))
  | .mv f par nm => some (f, (par, nm))
  | .rm _ => none
  -- a mode change carries the place it saw, so it places its inode like a move
  | .chmod f par nm _ => some (f, (par, nm))

/-- Every path a parent was ever given: the root's is `[]`; an inode's, each place an op put it,
under each path its parent was ever given (`fuel` bounds a cycle of moves). -/
def everPaths (ops : List Tree.Op) : Nat → Tree.Parent → List (List String)
  | _, .root => [[]]
  | 0, .inode _ => []
  | n + 1, .inode d =>
    (ops.filterMap fun o => (placeOp o).bind fun (f, l) => if f = d then some l else none).flatMap
      fun (par, nm) => (everPaths ops n par).map (· ++ [nm])

/-- The file inodes with every path each was ever given. -/
def filesEver (ops : List Tree.Op) : List (Nat × List String) :=
  ((ops.filterMap fun o => match o.raw with
    | .mk _ _ k => if k.isFile then some o.id else none | _ => none)).flatMap
    fun f => (everPaths ops (ops.length + 1) (.inode f)).map (f, ·)

/-- **A path's full history**: the landed changes that wrote a file that was ever given a path at
or under `p` (deleted and re-created there, renamed to or from it, or under a directory that was). -/
def historyP (src : Src) (p : List String) : List ChangeInfo :=
  let ks := (filesUnder (filesEver src.tree) p).map fun x => fileKey x.1
  (changes src).filter fun c => c.landed && c.writes.any fun w => ks.contains w

end Mochi.Forge.Views

namespace Mochi.Forge.Views
open Mochi.Impl Mochi.Impl.TreeK Mochi.Forge.Repo Mochi.Tree

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {f : α} {v : β} : ∀ {t : List (α × β)}, t.lookup f = some v → (f, v) ∈ t
  | [], h => by simp at h
  | (a, b) :: t, h => by
    by_cases hf : f = a
    · subst hf; simp at h; subst h; simp
    · have : (f == a) = false := by simpa using hf
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem placeOp_of (o : Tree.Op) (l : Tree.Loc) (h : o.effect = some l) : placeOp o = some (o.inode, l) := by
  unfold placeOp Tree.Op.effect Tree.Op.inode at *
  cases hr : o.raw <;> simp_all

/-- A place `placeOf` gives an inode is where one of its ops put it. -/
theorem placeOf_op {ops : List Tree.Op} {f : Tree.Inode} {l : Tree.Loc} (h : placeOf ops f = some (some l)) :
    ∃ o ∈ ops, o.inode = f ∧ o.effect = some l := by
  unfold placeOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    · rename_i l' hl
      cases h
      have hm : l ∈ ((aliveTargets' ops f).filterMap id).eraseDups := by rw [hl]; simp
      rw [List.mem_eraseDups, List.mem_filterMap] at hm
      obtain ⟨x, hx, hxl⟩ := hm
      unfold aliveTargets' at hx
      rw [List.mem_filterMap] at hx
      obtain ⟨o, ho, he⟩ := hx
      rw [List.mem_filter] at ho
      split at he
      · cases he
      · cases he
        simp only [id] at hxl
        exact ⟨o, ho.1, by simpa using ho.2, hxl⟩
    · cases h

theorem placesOf_op {ops : List Tree.Op} {t : List (Tree.Inode × Tree.Loc)} (h : placesOf ops = some t) :
    ∀ e ∈ t, ∃ o ∈ ops, o.inode = e.1 ∧ o.effect = some e.2 := by
  unfold placesOf at h
  revert t
  induction support ops with
  | nil => intro t h e he; simp at h; subst h; simp at he
  | cons f fs ih =>
    intro t h e he
    rw [List.foldr_cons] at h
    cases hacc : List.foldr _ (some []) fs with
    | none => rw [hacc] at h; cases h
    | some t' =>
      rw [hacc] at h
      simp only [Option.bind_some] at h
      cases hp : placeOf ops f with
      | none => rw [hp] at h; cases h
      | some x =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        cases x with
        | none => subst h; exact ih hacc e he
        | some l =>
          subst h
          rcases List.mem_cons.1 he with rfl | he
          · exact placeOf_op hp
          · exact ih hacc e he

theorem placesOf_length {ops : List Tree.Op} {t : List (Tree.Inode × Tree.Loc)} (h : placesOf ops = some t) :
    t.length ≤ (support ops).length := by
  unfold placesOf at h
  revert t
  induction support ops with
  | nil => intro t h; simp at h; subst h; simp
  | cons f fs ih =>
    intro t h
    rw [List.foldr_cons] at h
    cases hacc : List.foldr _ (some []) fs with
    | none => rw [hacc] at h; cases h
    | some t' =>
      rw [hacc] at h
      simp only [Option.bind_some] at h
      cases hp : placeOf ops f with
      | none => rw [hp] at h; cases h
      | some x =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := ih hacc
        cases x <;> (subst h; simp; omega)

theorem everPaths_mono (ops : List Tree.Op) : ∀ n m, n ≤ m → ∀ p x, x ∈ everPaths ops n p → x ∈ everPaths ops m p
  | _, _, _, .root, x, hx => by cases ‹Nat› <;> simpa [everPaths] using hx
  | 0, _, _, .inode _, x, hx => by simp [everPaths] at hx
  | n + 1, 0, h, .inode _, _, _ => by omega
  | n + 1, m + 1, h, .inode d, x, hx => by
    unfold everPaths at hx ⊢
    rw [List.mem_flatMap] at hx ⊢
    obtain ⟨l, hl, hx⟩ := hx
    refine ⟨l, hl, ?_⟩
    rw [List.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, everPaths_mono ops n m (by omega) l.1 y hy, rfl⟩

/-- **A live path is one the inode was given**: `pathOf` over a flattened tree is in `everPaths`. -/
theorem pathOf_ever {ops : List Tree.Op} {t : List (Tree.Inode × Tree.Loc)}
    (ht : ∀ e ∈ t, ∃ o ∈ ops, o.inode = e.1 ∧ o.effect = some e.2) :
    ∀ n p x, pathOf t n p = some x → x ∈ everPaths ops n p
  | _, .root, x, h => by cases ‹Nat› <;> simp_all [pathOf, everPaths]
  | 0, .inode _, x, h => by simp [pathOf] at h
  | n + 1, .inode f, x, h => by
    unfold pathOf at h
    cases hl : t.lookup f with
    | none => rw [hl] at h; cases h
    | some pl =>
      rw [hl] at h
      obtain ⟨par, nm⟩ := pl
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases hp : pathOf t n par with
      | none => rw [hp] at h; cases h
      | some ps =>
        rw [hp] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        have hm : (f, (par, nm)) ∈ t := mem_of_lookup hl
        obtain ⟨o, ho, hof, hoe⟩ := ht _ hm
        unfold everPaths
        rw [List.mem_flatMap]
        refine ⟨(par, nm), ?_, ?_⟩
        · rw [List.mem_filterMap]
          refine ⟨o, ho, ?_⟩
          rw [placeOp_of o _ hoe]
          simp [hof]
        · rw [List.mem_map]
          exact ⟨ps, pathOf_ever ht n par ps hp, rfl⟩

end Mochi.Forge.Views

namespace Mochi.Forge.Views
open Mochi.Impl Mochi.Impl.TreeK Mochi.Forge.Repo Mochi.Tree

theorem kindOf_mk {ops : List Tree.Op} {f : Tree.Inode} (h : Tree.isFileK (Tree.kindOf ops f) = true) :
    f ∈ ops.filterMap fun o => match o.raw with
      | .mk _ _ k => if k.isFile then some o.id else none | _ => none := by
  cases hko : Tree.kindOf ops f with
  | none => rw [hko] at h; cases h
  | some k0 =>
    rw [hko] at h
    unfold Tree.kindOf at hko
    obtain ⟨o, ho, hs⟩ := List.exists_of_findSome?_eq_some hko
    rw [List.mem_filterMap]
    refine ⟨o, ho, ?_⟩
    split at hs
    · rename_i p n k hr
      split at hs
      · rename_i hid
        cases hs
        rw [hr, hid]
        simp only [Tree.isFileK] at h
        simp [h]
      · cases hs
    · cases hs

theorem eraseDups_len {α : Type} [BEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have hf : (as.filter fun b => !b == a).length ≤ as.length := List.length_filter_le _ _
    have := eraseDups_len n (as.filter fun b => !b == a) (by simp at h; omega)
    simp only [List.length_cons]; omega

theorem support_length (ops : List Tree.Op) : (support ops).length ≤ ops.length := by
  unfold support
  have := eraseDups_len _ (ops.map Op.inode) (Nat.le_refl _)
  simp only [List.length_map] at this; exact this

/-- **The live files are among the files ever**, each at its live path. -/
theorem files_sub_ever (src : Src) (x : Nat × List String) (h : x ∈ (files src).getD []) :
    x ∈ filesEver src.tree := by
  unfold files at h
  cases hf : TreeK.flatten ⟨src.tree⟩ with
  | none => rw [hf] at h; simp at h
  | some t =>
    rw [hf] at h
    change x ∈ liveFiles src.tree t at h
    unfold TreeK.flatten at hf
    cases hp : placesOf src.tree with
    | none => rw [hp] at hf; cases hf
    | some t' =>
      rw [hp] at hf
      simp only [Option.bind_some] at hf
      split at hf
      · cases hf
        unfold liveFiles at h
        rw [List.mem_filterMap] at h
        obtain ⟨⟨f, l⟩, _, he⟩ := h
        dsimp only at he
        by_cases hk : Tree.isFileK (Tree.kindOf src.tree f) = true
        · rw [if_pos hk, Option.map_eq_some_iff] at he
          obtain ⟨ps, hps, rfl⟩ := he
          unfold filesEver
          rw [List.mem_flatMap]
          refine ⟨f, kindOf_mk hk, ?_⟩
          rw [List.mem_map]
          refine ⟨ps, ?_, rfl⟩
          have hlen := Nat.le_trans (placesOf_length hp) (support_length src.tree)
          exact everPaths_mono _ _ _ (by omega) _ _ (pathOf_ever (placesOf_op hp) _ _ _ hps)
        · rw [if_neg hk] at he; cases he
      · cases hf

/-- **`historyP` extends `history`**: every change the inode history lists is in the path one. -/
theorem history_sub_historyP (src : Src) (p : List String) (c : ChangeInfo)
    (h : c ∈ history src p) : c ∈ historyP src p := by
  unfold history at h; unfold historyP
  simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem,
    List.mem_map, filesUnder] at *
  obtain ⟨hc, hl, w, hw, x, ⟨hx, hp⟩, rfl⟩ := h
  exact ⟨hc, hl, _, hw, x, ⟨files_sub_ever src x hx, hp⟩, rfl⟩

end Mochi.Forge.Views

namespace Mochi.Forge.Views
open Mochi.Impl Mochi.Impl.TreeK Mochi.Forge.Repo Mochi.Tree

/-- Each inode's places, from one pass over the ops, in op order (`placeMap_get`). -/
def placeMap (ops : List Tree.Op) : Std.HashMap Tree.Inode (List Tree.Loc) :=
  ops.foldr (fun o m => match placeOp o with
    | some (f, l) => m.insert f (l :: m.getD f [])
    | none => m) {}

theorem placeMap_get (d : Tree.Inode) : ∀ ops : List Tree.Op,
    (placeMap ops).getD d [] = ops.filterMap fun o => (placeOp o).bind fun (f, l) => if f = d then some l else none
  | [] => by simp [placeMap]
  | o :: ops => by
    have ih := placeMap_get d ops
    unfold placeMap at ih ⊢
    rw [List.foldr_cons, List.filterMap_cons]
    cases hp : placeOp o with
    | none => simp only [Option.bind_none]; exact ih
    | some fl =>
      obtain ⟨f, l⟩ := fl
      simp only [Option.bind_some]
      rw [Std.HashMap.getD_insert]
      by_cases hf : f = d
      · subst hf; simp [ih]
      · simp [hf, ih]

/-- `everPaths` with the places looked up. -/
def everPathsM (P : Std.HashMap Tree.Inode (List Tree.Loc)) : Nat → Tree.Parent → List (List String)
  | _, .root => [[]]
  | 0, .inode _ => []
  | n + 1, .inode d => (P.getD d []).flatMap fun (par, nm) => (everPathsM P n par).map (· ++ [nm])

theorem everPathsM_eq (ops : List Tree.Op) : ∀ n p, everPathsM (placeMap ops) n p = everPaths ops n p
  | _, .root => by cases ‹Nat› <;> rfl
  | 0, .inode _ => rfl
  | n + 1, .inode d => by
    unfold everPathsM everPaths
    rw [placeMap_get]
    congr 1; funext l
    obtain ⟨par, nm⟩ := l
    dsimp only
    rw [everPathsM_eq ops n par]

/-- `filesEver` with the places looked up (`filesEverM_eq`). -/
def filesEverM (ops : List Tree.Op) : List (Nat × List String) :=
  let P := placeMap ops
  ((ops.filterMap fun o => match o.raw with
    | .mk _ _ k => if k.isFile then some o.id else none | _ => none)).flatMap
    fun f => (everPathsM P (ops.length + 1) (.inode f)).map (f, ·)

theorem filesEverM_eq (ops : List Tree.Op) : filesEverM ops = filesEver ops := by
  unfold filesEverM filesEver
  simp only [everPathsM_eq]

end Mochi.Forge.Views

namespace Mochi.Forge.Views
open Mochi.Impl Mochi.Forge.Repo

/-- **Every live path's full history** (`historyP`), as change ids. -/
def historiesP (src : Src) : List (List String × List ChangeId) :=
  (allPaths src).map fun p => (p, (historyP src p).map (·.id))

end Mochi.Forge.Views
