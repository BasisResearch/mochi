import Mochi.Impl.Agent.Decls
import Mochi.Impl.Fast.Snapshot

/-!
# C14 P5: a declaration is a contiguous block of its file's lines

`DeclS1Span` (`Agent/DeclS1.lean`) is about a block `X` of the change's
document. A declaration's read set is its ids as the facts provider reports
them (`declReads`). This file proves that the provider's ids are such a block.

* `DeclsContiguous prov`: every declaration a provider reports for a file's
  lines `(id, text)` has ids that form a contiguous block of the file's line
  ids, in order, and is not empty. Stated for any provider, so the
  elaborator provider (C17) can replace C9's.
* `fileDecls_contiguous`: C9's syntactic provider (`Search.fileDecls`)
  satisfies it.
* `fileLines_ids`: the lines a view gives the provider (`FView.fileLines`)
  have ids exactly the file's document, the flattening of the view's file.
* `decl_block`: so a declaration's ids are a block of the change's document.
-/

namespace Mochi.Impl.Agent

open Mochi.Search

/-- Every declaration `prov` reports for a file's lines is a non-empty
contiguous block of the file's line ids, in order. -/
def DeclsContiguous (prov : List String → List (Nat × Bytes) → List Decl) : Prop :=
  ∀ path lines, ∀ d ∈ prov path lines, d.ids ≠ [] ∧
    ∃ i, d.ids = ((lines.map (·.1)).drop i).take d.ids.length

/-! ## Suffixes and infixes -/

theorem db_suffix_snoc {α} {l L : List α} (h : l <:+ L) (x : α) : l ++ [x] <:+ L ++ [x] := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, by simp⟩

theorem db_infix_snoc {α} {l L : List α} (h : l <:+: L) (x : α) : l <:+: L ++ [x] := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s, t ++ [x], by simp⟩

theorem db_block_of_infix {α} {l L : List α} (h : l <:+: L) : ∃ i, l = (L.drop i).take l.length := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, ?_⟩
  rw [List.append_assoc, List.drop_left, List.take_left]

/-! ## The walk keeps the invariant -/

/-- The walk's invariant after the lines with ids `L`: every finished
declaration is a block of `L`; the pending lines are its last lines; the
current declaration's lines followed by the pending ones are its last lines. -/
abbrev WalkInv (L : List Nat) (s : PState) : Prop :=
  (∀ d ∈ s.out, d.ids ≠ [] ∧ d.ids <:+: L) ∧ ((s.pend.map (·.2.1)).reverse <:+ L) ∧
    (∀ d, s.cur = some d → d.ids ≠ [] ∧ d.ids.reverse ++ (s.pend.map (·.2.1)).reverse <:+ L)

theorem walkInv_init : WalkInv [] ({} : PState) :=
  ⟨fun _ h => (by cases h), List.nil_suffix, fun _ h => (by cases h)⟩

theorem flush_pend (s : PState) : s.flush.pend = [] := by
  unfold PState.flush; split <;> rfl

theorem flush_cur (s : PState) : s.flush.cur = none := by
  unfold PState.flush; split <;> simp_all

theorem flush_out (s : PState) : ∀ e ∈ s.flush.out, e ∈ s.out ∨ ∃ d, s.cur = some d ∧ e.ids = d.ids.reverse := by
  unfold PState.flush
  split
  · exact fun e he => .inl he
  · next d hc =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr ⟨d, hc, rfl⟩
    · exact .inl he

theorem walkInv_flush {L : List Nat} {s : PState} (h : WalkInv L s) : WalkInv L s.flush := by
  refine ⟨fun e he => ?_, by rw [flush_pend]; exact List.nil_suffix, fun d hd => by rw [flush_cur] at hd; cases hd⟩
  rcases flush_out s e he with he | ⟨d, hc, he⟩
  · exact h.1 e he
  · obtain ⟨hne, hs⟩ := h.2.2 d hc
    rw [he]
    exact ⟨by simpa using hne, (List.prefix_append _ _).isInfix.trans hs.isInfix⟩

/-! ### The shapes a step's result takes -/

section Shapes
variable {L : List Nat} {id : Nat} {s t : PState} (h : WalkInv L s)
include h

theorem shape_flush (ho : t.out = s.flush.out) (hp : t.pend = []) (hc : t.cur = none) :
    WalkInv (L ++ [id]) t := by
  have hf := walkInv_flush h
  refine ⟨fun e he => ?_, by rw [hp]; exact List.nil_suffix, fun d hd => by rw [hc] at hd; cases hd⟩
  rw [ho] at he
  exact ⟨(hf.1 e he).1, db_infix_snoc (hf.1 e he).2 id⟩

theorem shape_decl (ho : t.out = s.flush.out) (hp : t.pend = []) {D : Decl} (hc : t.cur = some D)
    (hD : D.ids = id :: ((s.pend.reverse.dropWhile (·.2.2)).map (·.2.1)).reverse) :
    WalkInv (L ++ [id]) t := by
  have hf := walkInv_flush h
  refine ⟨fun e he => ?_, by rw [hp]; exact List.nil_suffix, fun d hd => ?_⟩
  · rw [ho] at he
    exact ⟨(hf.1 e he).1, db_infix_snoc (hf.1 e he).2 id⟩
  · rw [hc] at hd; cases hd
    rw [hD, hp]
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.reverse_cons, List.reverse_reverse, List.map_nil, List.reverse_nil, List.append_nil]
    refine db_suffix_snoc ?_ id
    have h1 := (List.dropWhile_suffix (l := s.pend.reverse) (·.2.2)).map (·.2.1)
    rw [List.map_reverse] at h1
    exact h1.trans h.2.1

theorem shape_blank (ho : t.out = s.out) {x : Nat × Nat × Bool} (hp : t.pend = x :: s.pend) (hx : x.2.1 = id)
    (hc : t.cur = s.cur) : WalkInv (L ++ [id]) t := by
  refine ⟨fun e he => ?_, ?_, fun d hd => ?_⟩
  · rw [ho] at he
    exact ⟨(h.1 e he).1, db_infix_snoc (h.1 e he).2 id⟩
  · rw [hp, List.map_cons, List.reverse_cons, hx]
    exact db_suffix_snoc h.2.1 id
  · rw [hc] at hd
    obtain ⟨hne, hs⟩ := h.2.2 d hd
    refine ⟨hne, ?_⟩
    rw [hp, List.map_cons, List.reverse_cons, hx, ← List.append_assoc]
    exact db_suffix_snoc hs id

theorem shape_reset (ho : t.out = s.out) (hp : t.pend = []) (hc : t.cur = none) :
    WalkInv (L ++ [id]) t := by
  refine ⟨fun e he => ?_, by rw [hp]; exact List.nil_suffix, fun d hd => by rw [hc] at hd; cases hd⟩
  rw [ho] at he
  exact ⟨(h.1 e he).1, db_infix_snoc (h.1 e he).2 id⟩

theorem shape_cont (ho : t.out = s.out) (hp : t.pend = []) {d D : Decl} (hs : s.cur = some d)
    (hc : t.cur = some D) (hD : D.ids = id :: (s.pend.map (·.2.1) ++ d.ids)) :
    WalkInv (L ++ [id]) t := by
  refine ⟨fun e he => ?_, by rw [hp]; exact List.nil_suffix, fun e he => ?_⟩
  · rw [ho] at he
    exact ⟨(h.1 e he).1, db_infix_snoc (h.1 e he).2 id⟩
  · rw [hc] at he; cases he
    rw [hD, hp]
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [List.reverse_cons, List.reverse_append, List.map_nil, List.reverse_nil, List.append_nil]
    refine db_suffix_snoc ?_ id
    exact (h.2.2 d hs).2

end Shapes

theorem walkInv_step {L : List Nat} {s : PState} (h : WalkInv L s) (path : List String)
    (no id : Nat) (text : Bytes) : WalkInv (L ++ [id]) (PState.step path s (no, id, text)) := by
  unfold PState.step
  dsimp only
  generalize scan s.depth false text = r
  obtain ⟨code, depth⟩ := r
  dsimp only
  have h' : WalkInv L { s with depth } := h
  split
  · exact shape_decl h' rfl (flush_pend _) rfl rfl
  · exact shape_flush h' rfl rfl (flush_cur _)
  · exact shape_flush h' rfl (flush_pend _) (flush_cur _)
  · exact shape_flush h' rfl (flush_pend _) (flush_cur _)
  · split
    · exact shape_flush h' rfl (flush_pend _) (flush_cur _)
    · exact shape_flush h' rfl (flush_pend _) (flush_cur _)
  · exact shape_flush h' rfl (flush_pend _) (flush_cur _)
  · split
    · exact shape_blank h' rfl rfl rfl rfl
    · split
      · next hc => exact shape_reset h' rfl rfl hc
      · next d hc => exact shape_cont h' rfl rfl hc rfl rfl

theorem walkInv_fold (path : List String) : ∀ (ns : List (Nat × Nat × Bytes)) (L : List Nat) (s : PState),
    WalkInv L s → WalkInv (L ++ ns.map (·.2.1)) (ns.foldl (PState.step path) s)
  | [], L, s, h => by simpa using h
  | (no, id, text) :: ns, L, s, h => by
    rw [List.foldl_cons, List.map_cons, ← List.singleton_append, ← List.append_assoc]
    exact walkInv_fold path ns _ _ (walkInv_step h path no id text)

/-- **C9's provider reports contiguous blocks.** -/
theorem fileDecls_contiguous : DeclsContiguous fileDecls := by
  intro path lines d hd
  unfold fileDecls at hd
  dsimp only at hd
  rw [List.mem_reverse] at hd
  have hw := walkInv_flush (walkInv_fold path
    (((List.range lines.length).zip lines).map fun (i, (id, t)) => (i + 1, id, t)) [] {} walkInv_init)
  obtain ⟨hne, hinf⟩ := hw.1 d hd
  have hids : ((((List.range lines.length).zip lines).map fun (i, (id, t)) => (i + 1, id, t)).map
      (·.2.1)) = lines.map (·.1) := by
    rw [List.map_map]
    have : ((fun x : Nat × Nat × Bytes => x.2.1) ∘ fun (p : Nat × (Nat × Bytes)) => (p.1 + 1, p.2.1, p.2.2)) =
        (Prod.fst ∘ Prod.snd) := rfl
    rw [this, ← List.map_map, List.map_snd_zip (by simp)]
  rw [List.nil_append, hids] at hinf
  exact ⟨hne, db_block_of_infix hinf⟩

/-! ## The lines a view gives the provider are its document -/

theorem db_mapM_fst {β γ : Type} (g : Nat → Option γ) (k : γ → β) :
    ∀ (d : List Nat) (ls : List (Nat × β)), d.mapM (fun x => (g x).map fun b => (x, k b)) = some ls →
      ls.map (·.1) = d
  | [], ls, h => by simp at h; subst h; rfl
  | x :: d, ls, h => by
    rw [List.mapM_cons] at h
    cases hg : g x with
    | none => simp [hg] at h
    | some b =>
      cases hr : d.mapM (fun x => (g x).map fun b => (x, k b)) with
      | none => simp [hg, hr] at h
      | some r =>
        simp [hg, hr] at h
        subst h
        simp [db_mapM_fst g k d r hr]

/-- **The provider's lines are the document.** The ids of the lines a view
gives the provider are the flattening of the view's file. -/
theorem fileLines_ids {v : Fast.FView} {f : Tree.Inode} {ls : List (Nat × Bytes)}
    (h : v.fileLines f = some ls) :
    ∃ d, Fast.FL.flatten v.env (v.get (fileKey f)).asLines = some d ∧ ls.map (·.1) = d := by
  unfold Fast.FView.fileLines at h
  cases hd : Fast.FL.flatten v.env (v.get (fileKey f)).asLines with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    exact ⟨d, rfl, db_mapM_fst _ _ d ls h⟩

/-- **A declaration is a block of the change's document**, for any provider
with `DeclsContiguous`. -/
theorem decl_block {prov : List String → List (Nat × Bytes) → List Decl} (hp : DeclsContiguous prov)
    {v : Fast.FView} {f : Tree.Inode} {ls : List (Nat × Bytes)} (h : v.fileLines f = some ls)
    {path : List String} {D : Decl} (hD : D ∈ prov path ls) :
    ∃ d, Fast.FL.flatten v.env (v.get (fileKey f)).asLines = some d ∧ D.ids ≠ [] ∧
      ∃ i, D.ids = (d.drop i).take D.ids.length := by
  obtain ⟨d, hd, he⟩ := fileLines_ids h
  obtain ⟨hne, i, hi⟩ := hp path ls D hD
  exact ⟨d, hd, hne, i, he ▸ hi⟩

/-! ## A declaration carries its file's path -/

/-- Every declaration the walk has read or is reading carries `path`. -/
abbrev PathInv (path : List String) (s : PState) : Prop :=
  (∀ d ∈ s.out, d.path = path) ∧ ∀ d, s.cur = some d → d.path = path

theorem pathInv_flush {path : List String} {s : PState} (h : PathInv path s) : PathInv path s.flush := by
  refine ⟨fun e he => ?_, fun d hd => by rw [flush_cur] at hd; cases hd⟩
  unfold PState.flush at he
  split at he
  · exact h.1 e he
  · next d hc =>
    rcases List.mem_cons.1 he with rfl | he
    · exact h.2 d hc
    · exact h.1 e he

theorem pathInv_step {path : List String} {s : PState} (h : PathInv path s) (no id : Nat) (text : Bytes) :
    PathInv path (PState.step path s (no, id, text)) := by
  unfold PState.step
  dsimp only
  generalize scan s.depth false text = r
  obtain ⟨code, depth⟩ := r
  dsimp only
  have h' : PathInv path { s with depth } := h
  have hf := pathInv_flush h'
  split
  · exact ⟨hf.1, fun d hd => by cases hd; rfl⟩
  · exact ⟨hf.1, fun d hd => by simp [flush_cur] at hd⟩
  · exact ⟨hf.1, fun d hd => by simp [flush_cur] at hd⟩
  · exact ⟨hf.1, fun d hd => by simp [flush_cur] at hd⟩
  · split
    · exact ⟨hf.1, fun d hd => by simp [flush_cur] at hd⟩
    · exact ⟨hf.1, fun d hd => by simp [flush_cur] at hd⟩
  · exact ⟨hf.1, fun d hd => by simp [flush_cur] at hd⟩
  · split
    · exact ⟨h'.1, h'.2⟩
    · split
      · exact ⟨h'.1, fun d hd => by simp_all⟩
      · next d hc => exact ⟨h'.1, fun e he => by cases he; exact h'.2 d hc⟩

theorem pathInv_fold (path : List String) : ∀ (ns : List (Nat × Nat × Bytes)) (s : PState),
    PathInv path s → PathInv path (ns.foldl (PState.step path) s)
  | [], s, h => h
  | (no, id, text) :: ns, s, h => pathInv_fold path ns _ (pathInv_step h no id text)

/-- C9's declarations carry the path they were read from. -/
theorem fileDecls_path {path : List String} {lines : List (Nat × Bytes)} {d : Decl}
    (hd : d ∈ fileDecls path lines) : d.path = path := by
  unfold fileDecls at hd
  dsimp only at hd
  rw [List.mem_reverse] at hd
  exact (pathInv_flush (pathInv_fold path _ {} ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)).1 d hd

end Mochi.Impl.Agent
