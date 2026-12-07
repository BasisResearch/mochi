import Mochi.Impl.Fast.Proof.Compact

/-!
# `FL.compact` agrees with `G.compact` (C11): `compact_agree : CompactAgree`

* The canonical snapshot's edges are the history's edges, reversed, under
  `toE` (`canonF_edges`).
* `closeX` with enough fuel is the set of `XTo`-reachable anchors (`mem_closeX`).
* `exitsFrom` with fuel `edgesRev.length + 1` returns the exits of the lines
  reachable through `X` (`exitsFrom_spec`), by a potential argument: the
  length of the work list plus the number of edges leaving unseen lines of `X`
  never exceeds the fuel and drops at every pop.
* Both merges keep one pseudo-edge per (source, target, dead flag) of the same
  set of pairs, so the merged lists have the same triples and the same length.
* Alive and zombie are read off the vertices and the triples (`GraphAgree`'s
  first two parts), for any snapshot whose `inc` indexes its edges.
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines Mochi.Lines.Incr

/-! ## The canonical snapshot's edges -/

theorem step_edgesRev (E : Env) (o : COp) (s : FL) : (FL.step E o s).edgesRev =
    match o.raw with
    | .ins u v => (.atom o.id, v, o.id, true) :: (u, .atom o.id, o.id, false) :: s.edgesRev
    | .del _ => s.edgesRev := by
  unfold FL.step
  cases o.raw with
  | ins u v => simp only [killIns_edgesRev, addEdge_edgesRev]
  | del x => rfl

theorem edges_cons (p : Op) (l : List Op) : edges (p :: l) = edges [p] ++ edges l := by
  simp [edges]

theorem stepAll_edges {E : Env} {ex : COp → Op} (hid : ∀ o, (ex o).id = o.id) (hraw : ∀ o, (ex o).raw = o.raw) :
    ∀ (A : List Nat) (s : FL), (∀ i ∈ A, ∃ o, E.ops[i]? = some o ∧ o.id = i) →
    (stepAll E A s).edgesRev.map (toE E ex) = (edges (A.map (xop E ex))).reverse ++ s.edgesRev.map (toE E ex)
  | [], s, _ => by simp [stepAll, edges]
  | i :: A, s, h => by
    obtain ⟨o, ho, hoi⟩ := h i (List.mem_cons_self ..)
    have hst : stepI E s i = FL.step E o s := by simp [stepI, ho]
    show (stepAll E A (stepI E s i)).edgesRev.map (toE E ex) = _
    rw [stepAll_edges hid hraw A _ (fun j hj => h j (List.mem_cons_of_mem _ hj)), hst, step_edgesRev,
      List.map_cons, edges_cons, List.reverse_append, List.append_assoc, xop_of ho]
    congr 1
    unfold edges
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hraw]
    cases hr : o.raw with
    | ins u v =>
      simp only [List.map_cons, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        toE, FEdge.creator, hoi, xop_of ho, hid]
    | del x => simp

section
variable {E : Env} {ex : COp → Op} {ops : List Op} (hh : Hist ops) (hm : Models E ex ops)
include hh hm

theorem canonF_eq_stepAll : canonF E ops = stepAll E (ops.map (·.id)) FL.empty := by
  have hl := hm.idOK
  have hlook : ∀ i ∈ ops.map (·.id), ∃ o, E.ops[i]? = some o ∧ o.id = i := by
    intro i hi
    obtain ⟨-, -, -, c, hc, -⟩ := hm.lookId hi
    exact ⟨c, hc, hl i hi c hc⟩
  unfold canonF
  exact apply_fresh hl hasOK_empty (fun i hi => ⟨by simp [FL.empty, FL.ops], (hlook i hi).imp fun _ h => h.1⟩)
    (hist_ids_nodup hh)

/-- The canonical snapshot's edges are the history's, reversed. -/
theorem canonF_edges : (canonF E ops).edgesRev.map (toE E ex) = (edges ops).reverse := by
  have hl := hm.idOK
  have hlook : ∀ i ∈ ops.map (·.id), ∃ o, E.ops[i]? = some o ∧ o.id = i := by
    intro i hi
    obtain ⟨-, -, -, c, hc, -⟩ := hm.lookId hi
    exact ⟨c, hc, hl i hi c hc⟩
  rw [canonF_eq_stepAll hh hm, stepAll_edges hm.id hm.raw _ _ hlook]
  have : (ops.map (·.id)).map (xop E ex) = ops := by
    have := canonF_xop hh hm
    rwa [canonF_ops hh hm] at this
  rw [this]
  simp [FL.empty]

end

/-! ## `closeX` is reachability through `X` -/

theorem xto_closed {g : G} {X : List OpId} {C : List Anchor}
    (hc : ∀ e ∈ g.edges, e.src ∈ C → inX X e.dst = true → e.dst ∈ C) {b t : Anchor} (ht : XTo g X b t) :
    b ∈ C → t ∈ C := by
  induction ht with
  | refl _ => exact id
  | step he hx _ ih => exact fun hb => ih (hc _ he hb hx)

theorem mem_closeX {g : G} {X : List OpId} {a t : Anchor} :
    t ∈ closeX g X (g.edges.length + 1) [a] ↔ XTo g X a t := by
  constructor
  · exact closeX_sound g X (XTo g X a) (fun e he hp hx => hp.snoc he rfl hx) _ [a]
      (fun y hy => by rw [List.mem_singleton.1 hy]; exact .refl _) t
  · intro ht
    have hcl := closeX_closed g X (g.edges.map (·.dst)) (fun e he => List.mem_map_of_mem he)
      (g.edges.length + 1) [a] (Nat.lt_succ_of_le (by
        rw [← List.length_map (f := (·.dst)) (as := g.edges)]
        exact List.length_filter_le _ _))
    have ha : a ∈ closeX g X (g.edges.length + 1) [a] := closeX_sup g X _ [a] a (List.mem_singleton_self _)
    exact xto_closed hcl ht ha

/-! ## The outgoing index of `X` -/

section Out
variable (X : Std.HashSet Nat)

/-- `e` leaves line `y` of `X`. -/
def srcIn (y : Nat) (e : FEdge) : Bool := e.1 == .atom y && X.contains y

/-- The step of `outX`. -/
def outStep (m : NMap (List FEdge)) (e : FEdge) : NMap (List FEdge) := match e.1 with
  | .atom x => if X.contains x then m.insert x (e :: m.getD x []) else m
  | _ => m

theorem outX_eq (s : FL) : FL.outX X s = s.edgesRev.foldl (outStep X) {} := rfl

theorem outX_fold : ∀ (l : List FEdge) (m : NMap (List FEdge)) (y : Nat),
    (l.foldl (outStep X) m).getD y [] = (l.filter (srcIn X y)).reverse ++ m.getD y []
  | [], m, y => by simp
  | e :: l, m, y => by
    rw [List.foldl_cons, outX_fold l _ y, List.filter_cons]
    rcases e with ⟨a, b, c, d⟩
    cases a with
    | atom x =>
      simp only [outStep]
      by_cases hx : X.contains x = true
      · rw [if_pos hx, nat_map_getD_insert]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl, if_pos (by simp [srcIn, hx])]
          simp
        · rw [if_neg hxy, if_neg (by simp [srcIn, hxy])]
      · rw [if_neg hx, if_neg (by simp only [srcIn, Bool.and_eq_true, beq_iff_eq, Anchor.atom.injEq]; rintro ⟨rfl, h⟩; exact hx h)]
    | start => simp [srcIn, outStep]
    | stop => simp [srcIn, outStep]

theorem outX_get (s : FL) (y : Nat) : (FL.outX X s).getD y [] = (s.edgesRev.filter (srcIn X y)).reverse := by
  rw [outX_eq, outX_fold]
  simp

end Out

/-! ## The search -/

section Search
variable (X : Std.HashSet Nat) (out : NMap (List FEdge))

/-- The lines of `X` one edge after `y`. -/
def nxtX (y : Nat) : List Nat := (out.getD y []).filterMap fun e => match e.2.1 with
  | .atom z => if X.contains z then some z else none
  | _ => none

/-- The exits (edges leaving `X`) of `y`. -/
def exX (y : Nat) : List FEdge := (out.getD y []).filter fun e => !FL.inXS X e.2.1

/-- Reachable through `nxtX`, extending at the front. -/
inductive NR : Nat → Nat → Prop
  | refl (a : Nat) : NR a a
  | step {a z b : Nat} : z ∈ nxtX X out a → NR z b → NR a b

theorem acc_fold (es acc : List FEdge) (e : FEdge) :
    e ∈ es.foldl (fun a e => if FL.inXS X e.2.1 then a else e :: a) acc ↔
      e ∈ acc ∨ (e ∈ es ∧ FL.inXS X e.2.1 = false) := by
  induction es generalizing acc with
  | nil => simp
  | cons e' es ih =>
    rw [List.foldl_cons, ih]
    split
    · rename_i h
      constructor
      · rintro (h' | ⟨h1, h2⟩)
        · exact .inl h'
        · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro (h' | ⟨h1, h2⟩)
        · exact .inl h'
        · rcases List.mem_cons.1 h1 with rfl | h1
          · rw [h] at h2; cases h2
          · exact .inr ⟨h1, h2⟩
    · rename_i h
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | h') | ⟨h1, h2⟩)
        · exact .inr ⟨.inl rfl, by simpa using h⟩
        · exact .inl h'
        · exact .inr ⟨.inr h1, h2⟩
      · rintro (h' | ⟨h1 | h1, h2⟩)
        · exact .inl (.inr h')
        · exact .inl (.inl h1)
        · exact .inr ⟨h1, h2⟩

theorem exitsFrom_succ_seen {f : Nat} {x : Nat} {todo : List Nat} {seen : Std.HashSet Nat} {acc : List FEdge}
    (h : seen.contains x = true) :
    FL.exitsFrom X out (f + 1) (x :: todo) seen acc = FL.exitsFrom X out f todo seen acc := by
  rw [FL.exitsFrom.eq_3, h]; rfl

theorem exitsFrom_succ_new {f : Nat} {x : Nat} {todo : List Nat} {seen : Std.HashSet Nat} {acc : List FEdge}
    (h : seen.contains x = false) :
    FL.exitsFrom X out (f + 1) (x :: todo) seen acc =
      FL.exitsFrom X out f (nxtX X out x ++ todo) (seen.insert x)
        ((out.getD x []).foldl (fun a e => if FL.inXS X e.2.1 then a else e :: a) acc) := by
  rw [FL.exitsFrom.eq_3, h]; rfl

theorem nxtX_in {y z : Nat} (h : z ∈ nxtX X out y) : X.contains z = true := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 h
  split at he
  · split at he
    · cases he; assumption
    · cases he
  · cases he

end Search

theorem countP_split {α} {p p' q : α → Bool} (hp : ∀ a, p a = (p' a || q a)) (hd : ∀ a, ¬ (p' a = true ∧ q a = true)) :
    ∀ l : List α, l.countP p = l.countP p' + l.countP q
  | [] => rfl
  | a :: l => by
    simp only [List.countP_cons, countP_split hp hd l, hp a]
    cases h1 : p' a <;> cases h2 : q a
    · simp
    · simp; omega
    · simp; omega
    · exact absurd ⟨h1, h2⟩ (hd a)

/-- Edges leaving lines of `X` not yet seen. -/
def pot (X : Std.HashSet Nat) (s : FL) (seen : Std.HashSet Nat) : Nat :=
  s.edgesRev.countP fun e => match e.1 with
    | .atom y => X.contains y && !seen.contains y
    | _ => false

theorem pot_insert (X : Std.HashSet Nat) (s : FL) {seen : Std.HashSet Nat} {x : Nat} (hx : X.contains x = true)
    (hs : seen.contains x = false) :
    pot X s seen = pot X s (seen.insert x) + (s.edgesRev.filter (srcIn X x)).length := by
  unfold pot
  rw [← List.countP_eq_length_filter]
  apply countP_split
  · intro e
    rcases e with ⟨a, b, c, d⟩
    cases a with
    | atom y =>
      simp only [srcIn, Std.HashSet.contains_insert, beq_iff_eq, Anchor.atom.injEq]
      by_cases hxy : x = y
      · subst hxy; simp [hx, hs]
      · have e1 : (x == y) = false := by rw [beq_eq_false_iff_ne]; exact hxy
        have e2 : (Anchor.atom y == Anchor.atom x) = false := by
          rw [beq_eq_false_iff_ne]; intro h; cases h; exact hxy rfl
        simp [e1, e2]
    | start => simp [srcIn]
    | stop => simp [srcIn]
  · intro e ⟨h1, h2⟩
    rcases e with ⟨a, b, c, d⟩
    simp only [srcIn, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨rfl, -⟩ := h2
    simp [Std.HashSet.contains_insert] at h1

/-- What the search returns, from work list `todo`, seen set `seen` and
accumulator `acc`. -/
structure DFSOK (X : Std.HashSet Nat) (out : NMap (List FEdge)) (todo : List Nat) (seen : Std.HashSet Nat)
    (acc : List FEdge) (r : Std.HashSet Nat × List FEdge) : Prop where
  hacc : ∀ e, e ∈ r.2 ↔ e ∈ acc ∨ ∃ y, r.1.contains y = true ∧ seen.contains y = false ∧ e ∈ exX X out y
  hseen : ∀ y, seen.contains y = true → r.1.contains y = true
  htodo : ∀ y ∈ todo, r.1.contains y = true
  hclosed : ∀ y, r.1.contains y = true → seen.contains y = false → ∀ z ∈ nxtX X out y, r.1.contains z = true
  hsound : ∀ y, r.1.contains y = true → seen.contains y = true ∨ ∃ t ∈ todo, NR X out t y

theorem dfsOK_done (X : Std.HashSet Nat) (out : NMap (List FEdge)) (seen : Std.HashSet Nat) (acc : List FEdge) :
    DFSOK X out [] seen acc (seen, acc) where
  hacc e := ⟨Or.inl, fun h => h.elim id fun ⟨_, h1, h2, _⟩ => by simp only at h1; rw [h1] at h2; cases h2⟩
  hseen _ h := h
  htodo _ h := absurd h List.not_mem_nil
  hclosed _ h1 h2 := by simp only at h1; rw [h1] at h2; cases h2
  hsound _ h := Or.inl h

theorem exitsFrom_spec (X : Std.HashSet Nat) (s : FL) : ∀ (f : Nat) (todo : List Nat) (seen : Std.HashSet Nat)
    (acc : List FEdge), (∀ y ∈ todo, X.contains y = true) → todo.length + pot X s seen ≤ f →
    DFSOK X (FL.outX X s) todo seen acc (FL.exitsFrom X (FL.outX X s) f todo seen acc)
  | 0, todo, seen, acc, _, hf => by
    have : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact dfsOK_done X _ seen acc
  | f + 1, [], seen, acc, _, _ => dfsOK_done X _ seen acc
  | f + 1, x :: todo, seen, acc, hX, hf => by
    have hxX := hX x (List.mem_cons_self ..)
    cases hsx : seen.contains x with
    | true =>
      rw [exitsFrom_succ_seen X _ hsx]
      have D := exitsFrom_spec X s f todo seen acc (fun y hy => hX y (List.mem_cons_of_mem _ hy))
        (by simp only [List.length_cons] at hf; omega)
      refine ⟨D.hacc, D.hseen, fun y hy => ?_, D.hclosed, fun y hy => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact D.hseen _ hsx
        · exact D.htodo y hy
      · rcases D.hsound y hy with h | ⟨t, ht, hr⟩
        · exact .inl h
        · exact .inr ⟨t, List.mem_cons_of_mem _ ht, hr⟩
    | false =>
      rw [exitsFrom_succ_new X _ hsx]
      have hp := pot_insert X s hxX hsx
      have hn : (nxtX X (FL.outX X s) x).length ≤ (s.edgesRev.filter (srcIn X x)).length := by
        unfold nxtX
        rw [outX_get, ← List.length_reverse (as := List.filter _ _)]
        exact List.length_filterMap_le _ _
      have D := exitsFrom_spec X s f (nxtX X (FL.outX X s) x ++ todo) (seen.insert x)
        (((FL.outX X s).getD x []).foldl (fun a e => if FL.inXS X e.2.1 then a else e :: a) acc) (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · exact nxtX_in X _ hy
          · exact hX y (List.mem_cons_of_mem _ hy))
        (by simp only [List.length_cons, List.length_append] at hf ⊢; omega)
      have hins : ∀ y, (seen.insert x).contains y = true ↔ x = y ∨ seen.contains y = true := by
        intro y; simp [Std.HashSet.contains_insert]
      have hrx : (FL.exitsFrom X (FL.outX X s) f (nxtX X (FL.outX X s) x ++ todo) (seen.insert x)
          ((((FL.outX X s)).getD x []).foldl (fun a e => if FL.inXS X e.2.1 then a else e :: a) acc)).1.contains x
          = true := D.hseen x ((hins x).2 (.inl rfl))
      refine ⟨fun e => ?_, fun y hy => D.hseen y ((hins y).2 (.inr hy)), fun y hy => ?_, fun y hy hs => ?_, fun y hy => ?_⟩
      · rw [D.hacc, acc_fold]
        constructor
        · rintro ((h | ⟨h1, h2⟩) | ⟨y, h1, h2, h3⟩)
          · exact .inl h
          · exact .inr ⟨x, hrx, hsx, List.mem_filter.2 ⟨h1, by simp [h2]⟩⟩
          · refine .inr ⟨y, h1, ?_, h3⟩
            cases h : seen.contains y
            · rfl
            · exact absurd ((hins y).2 (.inr h)) (by rw [h2]; simp)
        · rintro (h | ⟨y, h1, h2, h3⟩)
          · exact .inl (.inl h)
          · by_cases hxy : x = y
            · subst hxy
              obtain ⟨h3, h4⟩ := List.mem_filter.1 h3
              exact .inl (.inr ⟨h3, by simpa using h4⟩)
            · refine .inr ⟨y, h1, ?_, h3⟩
              cases h : (seen.insert x).contains y
              · rfl
              · rcases (hins y).1 h with h' | h'
                · exact absurd h' hxy
                · rw [h2] at h'; cases h'
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hrx
        · exact D.htodo y (List.mem_append_right _ hy)
      · by_cases hxy : x = y
        · subst hxy
          intro z hz
          exact D.htodo z (List.mem_append_left _ hz)
        · refine D.hclosed y hy ?_
          cases h : (seen.insert x).contains y
          · rfl
          · rcases (hins y).1 h with h' | h'
            · exact absurd h' hxy
            · rw [hs] at h'; cases h'
      · rcases D.hsound y hy with h | ⟨t, ht, hr⟩
        · rcases (hins y).1 h with heq | h
          · subst heq; exact .inr ⟨_, List.mem_cons_self .., .refl _⟩
          · exact .inl h
        · rcases List.mem_append.1 ht with ht | ht
          · exact .inr ⟨x, List.mem_cons_self .., .step ht hr⟩
          · exact .inr ⟨t, List.mem_cons_of_mem _ ht, hr⟩

/-! ## Alive and zombie from vertices and triples -/

theorem all_inc_iff {s : FL} (hinc : ∀ y fe, fe ∈ s.inc.getD y [] ↔ fe ∈ s.edgesRev ∧ fe.2.1 = .atom y)
    (x : Nat) (b : Bool) :
    (s.incoming x).all (fun e => s.deadE e != b) = true ↔ ∀ t ∈ triF s, t.2.1 = .atom x → t.2.2 ≠ b := by
  simp only [List.all_eq_true, FL.incoming, hinc, bne_iff_ne, ne_eq, triF, List.mem_map]
  constructor
  · rintro h t ⟨fe, hfe, rfl⟩ hd
    exact h fe ⟨hfe, hd⟩
  · rintro h fe ⟨hfe, hd⟩
    exact h _ ⟨fe, hfe, rfl⟩ hd

theorem all_incG_iff (g : G) (x : Nat) (b : Bool) :
    (g.incoming x).all (fun e => g.dead e != b) = true ↔ ∀ t ∈ triG g, t.2.1 = .atom x → t.2.2 ≠ b := by
  simp only [List.all_eq_true, G.incoming, List.mem_filter, beq_iff_eq, bne_iff_ne, ne_eq, triG, List.mem_map]
  constructor
  · rintro h t ⟨e, he, rfl⟩ hd
    exact h e ⟨he, hd⟩
  · rintro h e ⟨he, hd⟩
    exact h _ ⟨e, he, rfl⟩ hd

theorem inc_all_eq {s : FL} {g : G} (hinc : ∀ y fe, fe ∈ s.inc.getD y [] ↔ fe ∈ s.edgesRev ∧ fe.2.1 = .atom y)
    (ht : ∀ t, t ∈ triF s ↔ t ∈ triG g) (x : Nat) (b : Bool) :
    (s.incoming x).all (fun e => s.deadE e != b) = (g.incoming x).all (fun e => g.dead e != b) := by
  apply Bool.eq_iff_iff.2
  rw [all_inc_iff hinc, all_incG_iff]
  simp only [ht]

theorem alive_zombie_of {s : FL} {g : G} (hinc : ∀ y fe, fe ∈ s.inc.getD y [] ↔ fe ∈ s.edgesRev ∧ fe.2.1 = .atom y)
    (hv : ∀ x, s.verts.contains x = true ↔ x ∈ g.verts) (ht : ∀ t, t ∈ triF s ↔ t ∈ triG g) :
    (∀ x, s.alive x = g.alive x) ∧ s.zombie = g.zombie := by
  have hall := inc_all_eq hinc ht
  have hany : ∀ x b, (s.incoming x).any (fun e => s.deadE e == b) = (g.incoming x).any (fun e => g.dead e == b) := by
    intro x b
    have h1 := hall x b
    have h2 : ∀ (l : List FEdge) (f : FEdge → Bool), l.any (fun e => f e == b) = !(l.all fun e => f e != b) := by
      intro l f; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.any_cons, List.all_cons, ih]; cases f a <;> cases b <;> simp
    have h3 : ∀ (l : List Edge) (f : Edge → Bool), l.any (fun e => f e == b) = !(l.all fun e => f e != b) := by
      intro l f; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.any_cons, List.all_cons, ih]; cases f a <;> cases b <;> simp
    rw [h2, h3, h1]
  have hvc : ∀ x, s.verts.contains x = g.verts.contains x := fun x =>
    Bool.eq_iff_iff.2 (by rw [hv, List.contains_iff_mem])
  refine ⟨fun x => ?_, ?_⟩
  · unfold FL.alive G.alive
    rw [hvc]
    congr 1
    have := hall x true
    have e1 : ∀ c : Bool, (c != true) = !c := by decide
    simp only [e1] at this
    exact this
  · unfold FL.zombie G.zombie
    refine Mochi.Impl.LinesS.LSnap.any_congr_mem (fun x => ?_) (fun x _ => ?_)
    · rw [Std.TreeSet.mem_toList, ← Std.TreeSet.contains_iff_mem, hv]
    · have a1 := hany x true
      have a2 := hany x false
      simp only [beq_true, beq_false] at a1 a2
      rw [a1, a2]

/-! ## The spec's merge keeps one pseudo-edge per triple -/

/-- A pseudo-edge's triple. -/
def triP (g : G) (q : Edge × Edge) : Anchor × Anchor × Bool := (q.1.src, q.1.dst, g.dead q.2)

theorem merge_nodup (g : G) : ∀ (ps acc : List (Edge × Edge)), (acc.map (triP g)).Nodup →
    ((ps.foldl (mF g) acc).map (triP g)).Nodup
  | [], _, h => h
  | p :: ps, acc, h => by
    rw [List.foldl_cons]
    refine merge_nodup g ps _ ?_
    unfold mF
    split
    · exact h
    · rename_i hc
      rw [List.map_append, List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb hab
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 ha
      apply hc
      refine List.any_eq_true.2 ⟨q, hq, ?_⟩
      simp only [triP, Prod.mk.injEq] at hqe
      simp [hqe.1, hqe.2.1, hqe.2.2]

theorem merge_tri (g : G) (ps : List (Edge × Edge)) (t : Anchor × Anchor × Bool) :
    t ∈ (mergePseudo g ps).map (triP g) ↔ t ∈ ps.map (triP g) := by
  constructor
  · rintro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (mem_merge hq)
  · rintro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨q, hq, h1, h2, h3⟩ := merge_cover g ps [] p hp
    refine List.mem_map.2 ⟨q, by rw [mergePseudo_eq]; exact hq, ?_⟩
    simp [triP, h1, h2, h3]

/-! ## The parts of `FL.compact` -/

namespace CA
variable (Xl : List Nat) (s : FL)

def cX : Std.HashSet Nat := Xl.foldl (fun t x => t.insert x) {}

def cEntries : List FEdge := s.edgesRev.filter fun e => !FL.inXS (cX Xl) e.1 && FL.inXS (cX Xl) e.2.1

def cR (x : Nat) : List FEdge :=
  (FL.exitsFrom (cX Xl) (FL.outX (cX Xl) s) (s.edgesRev.length + 1) [x] {} []).2

def memoStep (m : Std.HashMap Nat (List FEdge)) (e : FEdge) : Std.HashMap Nat (List FEdge) :=
  match e.2.1 with
  | .atom x => if m.contains x then m else m.insert x (cR Xl s x)
  | _ => m

def cMemo : Std.HashMap Nat (List FEdge) := (cEntries Xl s).foldl (memoStep Xl s) {}

def innerStep (e : FEdge) : Std.HashSet (Nat × Nat × Bool) × List FEdge → FEdge →
    Std.HashSet (Nat × Nat × Bool) × List FEdge := fun (seen, ps) h =>
  let k := (aKey e.1, aKey h.2.1, s.deadE h)
  if seen.contains k then (seen, ps)
  else (seen.insert k, ((e.1, h.2.1, h.2.2.1, h.2.2.2) : FEdge) :: ps)

def psStep (memo : Std.HashMap Nat (List FEdge)) : Std.HashSet (Nat × Nat × Bool) × List FEdge → FEdge →
    Std.HashSet (Nat × Nat × Bool) × List FEdge := fun (seen, ps) e => match e.2.1 with
  | .atom x => (memo.getD x []).foldl (innerStep s e) (seen, ps)
  | _ => (seen, ps)

def cPsSt : Std.HashSet (Nat × Nat × Bool) × List FEdge :=
  (cEntries Xl s).foldl (psStep s (cMemo Xl s)) (({} : Std.HashSet (Nat × Nat × Bool)), ([] : List FEdge))

def cPs : List FEdge := (cPsSt Xl s).2

def cKeep : List FEdge := s.edgesRev.filter fun e => !FL.inXS (cX Xl) e.1 && !FL.inXS (cX Xl) e.2.1

def cIncM : NMap (List FEdge) := (cPs Xl s ++ cKeep Xl s).foldl (fun m e => match e.2.1 with
    | .atom y => m.insert y (e :: m.getD y [])
    | _ => m) {}

def cKeys : NSet := (cPs Xl s ++ cKeep Xl s).foldl (fun t e => t.insert (eKey e)) {}

theorem edgesRev_eq : (s.compact Xl).edgesRev = cPs Xl s ++ cKeep Xl s := rfl
theorem verts_eq : (s.compact Xl).verts = s.verts.filter fun x => !(cX Xl).contains x := rfl
theorem inc_eq : (s.compact Xl).inc = (cIncM Xl s).filter fun y _ => !(cX Xl).contains y := rfl
theorem dead_eq' : (s.compact Xl).dead = s.dead.filter fun k => (cKeys Xl s).contains k := rfl

theorem cX_fold : ∀ (l : List Nat) (t : Std.HashSet Nat) (y : Nat),
    (l.foldl (fun t x => t.insert x) t).contains y = true ↔ t.contains y = true ∨ y ∈ l
  | [], t, y => by simp
  | x :: l, t, y => by
    rw [List.foldl_cons, cX_fold l _ y, Std.HashSet.contains_insert]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

theorem cX_mem (y : Nat) : (cX Xl).contains y = true ↔ y ∈ Xl := by
  unfold cX; rw [cX_fold]; simp

theorem inXS_eq (a : Anchor) : FL.inXS (cX Xl) a = inX Xl a := by
  cases a with
  | atom y =>
    apply Bool.eq_iff_iff.2
    rw [inX_atom]; exact cX_mem Xl y
  | start => rfl
  | stop => rfl

theorem memo_fold : ∀ (l : List FEdge) (m : Std.HashMap Nat (List FEdge)),
    (∀ x, m.contains x = true → m.getD x [] = cR Xl s x) →
    (∀ x, (l.foldl (memoStep Xl s) m).contains x = true → (l.foldl (memoStep Xl s) m).getD x [] = cR Xl s x) ∧
    (∀ x, m.contains x = true → (l.foldl (memoStep Xl s) m).contains x = true) ∧
    (∀ e ∈ l, ∀ x, e.2.1 = .atom x → (l.foldl (memoStep Xl s) m).contains x = true)
  | [], m, h => ⟨h, fun _ h => h, fun _ he => absurd he List.not_mem_nil⟩
  | e :: l, m, h => by
    rw [List.foldl_cons]
    have hstep : (∀ x, (memoStep Xl s m e).contains x = true → (memoStep Xl s m e).getD x [] = cR Xl s x) ∧
        (∀ x, m.contains x = true → (memoStep Xl s m e).contains x = true) ∧
        (∀ x, e.2.1 = .atom x → (memoStep Xl s m e).contains x = true) := by
      unfold memoStep
      split
      · rename_i x hx
        split
        · rename_i hc
          refine ⟨h, fun _ h => h, fun y hy => ?_⟩
          rw [hx] at hy; cases hy; exact hc
        · refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
          · rw [Std.HashMap.getD_insert]
            rw [Std.HashMap.contains_insert] at hy
            by_cases hxy : x = y
            · subst hxy; simp
            · rw [if_neg (by simpa using hxy)]
              exact h y (by simpa [hxy] using hy)
          · rw [Std.HashMap.contains_insert]; simp [hy]
          · rw [hx] at hy; cases hy; simp [Std.HashMap.contains_insert]
      · rename_i hx
        refine ⟨h, fun _ h => h, fun y hy => absurd hy (hx y)⟩
    obtain ⟨h1, h2, h3⟩ := memo_fold l _ hstep.1
    refine ⟨h1, fun x hx => h2 x (hstep.2.1 x hx), fun e' he' x hx => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h2 x (hstep.2.2 x hx)
    · exact h3 e' he' x hx

theorem memo_get {e : FEdge} (he : e ∈ cEntries Xl s) {x : Nat} (hx : e.2.1 = .atom x) :
    (cMemo Xl s).getD x [] = cR Xl s x := by
  have := memo_fold Xl s (cEntries Xl s) {} (fun x hx => by simp at hx)
  exact this.1 x (this.2.2 e he x hx)

theorem cR_iff {x : Nat} (hx : x ∈ Xl) (h : FEdge) :
    h ∈ cR Xl s x ↔ ∃ y, NR (cX Xl) (FL.outX (cX Xl) s) x y ∧ h ∈ exX (cX Xl) (FL.outX (cX Xl) s) y := by
  have D := exitsFrom_spec (cX Xl) s (s.edgesRev.length + 1) [x] {} []
    (fun y hy => by rw [List.mem_singleton.1 hy]; exact (cX_mem Xl x).2 hx)
    (by simp only [List.length_singleton]; unfold pot; have := List.countP_le_length (l := s.edgesRev)
          (p := fun e => match e.1 with
            | .atom y => (cX Xl).contains y && !(({} : Std.HashSet Nat)).contains y
            | _ => false); omega)
  have hemp : ∀ y, (({} : Std.HashSet Nat)).contains y = false := fun y => Std.HashSet.contains_empty
  have hr : ∀ y, (FL.exitsFrom (cX Xl) (FL.outX (cX Xl) s) (s.edgesRev.length + 1) [x] {} []).1.contains y = true ↔
      NR (cX Xl) (FL.outX (cX Xl) s) x y := by
    intro y
    constructor
    · intro hy
      rcases D.hsound y hy with h | ⟨t, ht, hr⟩
      · rw [hemp] at h; cases h
      · rw [List.mem_singleton.1 ht] at hr; exact hr
    · intro hn
      have key : ∀ a b, NR (cX Xl) (FL.outX (cX Xl) s) a b →
          (FL.exitsFrom (cX Xl) (FL.outX (cX Xl) s) (s.edgesRev.length + 1) [x] {} []).1.contains a = true →
          (FL.exitsFrom (cX Xl) (FL.outX (cX Xl) s) (s.edgesRev.length + 1) [x] {} []).1.contains b = true := by
        intro a b hab
        induction hab with
        | refl _ => exact id
        | step hz _ ih => exact fun ha => ih (D.hclosed _ ha (hemp _) _ hz)
      exact key x y hn (D.htodo x (List.mem_singleton_self _))
  unfold cR
  rw [D.hacc]
  simp only [List.not_mem_nil, false_or, hemp, true_and, hr]

def keyF (p : FEdge) : Nat × Nat × Bool := (aKey p.1, aKey p.2.1, s.deadE p)

def triFE (p : FEdge) : Anchor × Anchor × Bool := (p.1, p.2.1, s.deadE p)

/-- A candidate pseudo-edge: an entry and an exit reachable from it. -/
def Cand (p : FEdge) : Prop :=
  ∃ e ∈ cEntries Xl s, ∃ x, e.2.1 = .atom x ∧ ∃ h ∈ cR Xl s x, p = (e.1, h.2.1, h.2.2.1, h.2.2.2)

/-- The invariant of the merge. -/
def J (st : Std.HashSet (Nat × Nat × Bool) × List FEdge) : Prop :=
  (∀ k, st.1.contains k = true ↔ ∃ p ∈ st.2, keyF s p = k) ∧ (st.2.map (keyF s)).Nodup ∧ ∀ p ∈ st.2, Cand Xl s p

theorem inner_fold {e : FEdge} (he : e ∈ cEntries Xl s) {x : Nat} (hx : e.2.1 = .atom x) :
    ∀ (hs : List FEdge) (st : Std.HashSet (Nat × Nat × Bool) × List FEdge), J Xl s st → (∀ h ∈ hs, h ∈ cR Xl s x) →
    J Xl s (hs.foldl (innerStep s e) st) ∧
    (∀ k, st.1.contains k = true → (hs.foldl (innerStep s e) st).1.contains k = true) ∧
    ∀ h ∈ hs, (hs.foldl (innerStep s e) st).1.contains (aKey e.1, aKey h.2.1, s.deadE h) = true
  | [], st, hJ, _ => ⟨hJ, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | h :: hs, ⟨seen, ps⟩, hJ, hh => by
    rw [List.foldl_cons]
    have hstep : J Xl s (innerStep s e (seen, ps) h) ∧
        (∀ k, seen.contains k = true → (innerStep s e (seen, ps) h).1.contains k = true) ∧
        (innerStep s e (seen, ps) h).1.contains (aKey e.1, aKey h.2.1, s.deadE h) = true := by
      unfold innerStep
      simp only
      split
      · rename_i hc
        exact ⟨hJ, fun _ h => h, hc⟩
      · rename_i hc
        obtain ⟨j1, j2, j3⟩ := hJ
        refine ⟨⟨fun k => ?_, ?_, fun p hp => ?_⟩, fun k hk => ?_, ?_⟩
        · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons, j1]
          constructor
          · rintro (rfl | ⟨p, hp, rfl⟩)
            · exact ⟨_, .inl rfl, rfl⟩
            · exact ⟨p, .inr hp, rfl⟩
          · rintro ⟨p, rfl | hp, rfl⟩
            · exact .inl rfl
            · exact .inr ⟨p, hp, rfl⟩
        · simp only [List.map_cons]
          refine List.nodup_cons.2 ⟨fun hm => hc ?_, j2⟩
          obtain ⟨p, hp, hpk⟩ := List.mem_map.1 hm
          exact (j1 _).2 ⟨p, hp, hpk⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨e, he, x, hx, h, hh h (List.mem_cons_self ..), rfl⟩
          · exact j3 p hp
        · simp [Std.HashSet.contains_insert, hk]
        · simp [Std.HashSet.contains_insert]
    obtain ⟨r1, r2, r3⟩ := inner_fold he hx hs _ hstep.1 (fun h' hh' => hh h' (List.mem_cons_of_mem _ hh'))
    refine ⟨r1, fun k hk => r2 k (hstep.2.1 k hk), fun h' hh' => ?_⟩
    rcases List.mem_cons.1 hh' with rfl | hh'
    · exact r2 _ hstep.2.2
    · exact r3 h' hh'

theorem ps_fold : ∀ (l : List FEdge) (st : Std.HashSet (Nat × Nat × Bool) × List FEdge),
    (∀ e ∈ l, e ∈ cEntries Xl s) → J Xl s st →
    J Xl s (l.foldl (psStep s (cMemo Xl s)) st) ∧
    (∀ k, st.1.contains k = true → (l.foldl (psStep s (cMemo Xl s)) st).1.contains k = true) ∧
    ∀ e ∈ l, ∀ x, e.2.1 = .atom x → ∀ h ∈ cR Xl s x,
      (l.foldl (psStep s (cMemo Xl s)) st).1.contains (aKey e.1, aKey h.2.1, s.deadE h) = true
  | [], st, _, hJ => ⟨hJ, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | e :: l, ⟨seen, ps⟩, hl, hJ => by
    rw [List.foldl_cons]
    have he := hl e (List.mem_cons_self ..)
    have hstep : J Xl s (psStep s (cMemo Xl s) (seen, ps) e) ∧
        (∀ k, seen.contains k = true → (psStep s (cMemo Xl s) (seen, ps) e).1.contains k = true) ∧
        ∀ x, e.2.1 = .atom x → ∀ h ∈ cR Xl s x,
          (psStep s (cMemo Xl s) (seen, ps) e).1.contains (aKey e.1, aKey h.2.1, s.deadE h) = true := by
      unfold psStep
      simp only
      split
      · rename_i x hx
        rw [memo_get Xl s he hx]
        obtain ⟨i1, i2, i3⟩ := inner_fold Xl s he hx (cR Xl s x) (seen, ps) hJ (fun _ h => h)
        refine ⟨i1, i2, fun x' hx' h hh => ?_⟩
        rw [hx] at hx'; cases hx'
        exact i3 h hh
      · rename_i hx
        exact ⟨hJ, fun _ h => h, fun x hx' => absurd hx' (hx x)⟩
    obtain ⟨r1, r2, r3⟩ := ps_fold l _ (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) hstep.1
    refine ⟨r1, fun k hk => r2 k (hstep.2.1 k hk), fun e' he' x hx h hh => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact r2 _ (hstep.2.2 x hx h hh)
    · exact r3 e' he' x hx h hh

theorem cPs_facts :
    ((cPs Xl s).map (triFE s)).Nodup ∧ (∀ p ∈ cPs Xl s, Cand Xl s p) ∧
    ∀ e ∈ cEntries Xl s, ∀ x, e.2.1 = .atom x → ∀ h ∈ cR Xl s x,
      ∃ p ∈ cPs Xl s, triFE s p = (e.1, h.2.1, s.deadE h) := by
  have hJ0 : J Xl s (({} : Std.HashSet (Nat × Nat × Bool)), ([] : List FEdge)) :=
    ⟨fun k => by simp [Std.HashSet.contains_empty], List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨⟨j1, j2, j3⟩, -, r3⟩ := ps_fold Xl s (cEntries Xl s) _ (fun _ h => h) hJ0
  refine ⟨?_, j3, fun e he x hx h hh => ?_⟩
  · have hk : (cPs Xl s).map (keyF s) = ((cPs Xl s).map (triFE s)).map fun t => (aKey t.1, aKey t.2.1, t.2.2) := by
      simp [List.map_map, keyF, triFE, Function.comp_def]
    have := hk ▸ j2
    exact (List.pairwise_map.1 this).imp fun h e => h (by rw [e])
  · obtain ⟨p, hp, hpk⟩ := (j1 _).1 (r3 e he x hx h hh)
    refine ⟨p, hp, ?_⟩
    simp only [keyF, Prod.mk.injEq] at hpk
    obtain ⟨h1, h2, h3⟩ := hpk
    simp only [triFE, aKey_inj h1, aKey_inj h2, h3]

end CA

/-! ## The canonical snapshot against `canon` -/

theorem xto_inX {g : G} {X : List OpId} {a t : Anchor} (ht : XTo g X a t) : inX X a = true → inX X t = true := by
  induction ht with
  | refl _ => exact id
  | step _ hx _ ih => exact fun _ => ih hx

section Canon
open CA
variable {E : Env} {ex : COp → Op} {ops : List Op} (Xl : List Nat) (hh : Hist ops) (hm : Models E ex ops)
include hh hm

theorem cedge_iff (e : Edge) : e ∈ (canon ops).edges ↔ ∃ fe ∈ (canonF E ops).edgesRev, toE E ex fe = e := by
  show e ∈ edges ops ↔ _
  rw [← List.mem_reverse, ← canonF_edges hh hm, List.mem_map]

theorem cdead {fe : FEdge} (hfe : fe ∈ (canonF E ops).edgesRev) :
    (canon ops).dead (toE E ex fe) = (canonF E ops).deadE fe := by
  have C := ctx_canonF hh hm
  have he : toE E ex fe ∈ edges ops := (cedge_iff hh hm _).2 ⟨fe, hfe, rfl⟩
  rw [dead_canon he, dead_eq C hfe, canonF_xop hh hm]

theorem cverts (x : Nat) : (canonF E ops).verts.contains x = true ↔ x ∈ (canon ops).verts := by
  have C := ctx_canonF hh hm
  rw [← vert_iff C, (refS_same C).1, canonF_xop hh hm]

theorem nr_xto {x y : Nat} (h : NR (cX Xl) (FL.outX (cX Xl) (canonF E ops)) x y) :
    XTo (canon ops) Xl (.atom x) (.atom y) := by
  induction h with
  | refl _ => exact .refl _
  | @step a z b hz _ ih =>
    obtain ⟨fe, hfe, hfz⟩ := List.mem_filterMap.1 hz
    rw [outX_get, List.mem_reverse, List.mem_filter] at hfe
    obtain ⟨hfe, hsrc⟩ := hfe
    simp only [srcIn, Bool.and_eq_true, beq_iff_eq] at hsrc
    have hdst : fe.2.1 = .atom z ∧ (cX Xl).contains z = true := by
      rcases fe with ⟨u, v, c, d⟩
      cases v with
      | atom w =>
        simp only at hfz
        split at hfz
        · rename_i hw; cases hfz; exact ⟨rfl, hw⟩
        · cases hfz
      | start => simp at hfz
      | stop => simp at hfz
    have he := (cedge_iff hh hm _).2 ⟨fe, hfe, rfl⟩
    have := XTo.step (g := canon ops) (X := Xl) he (by show inX Xl fe.2.1 = true; rw [hdst.1, inX_atom]; exact (cX_mem Xl z).1 hdst.2)
      (show XTo (canon ops) Xl (toE E ex fe).dst (.atom b) by show XTo _ _ fe.2.1 _; rw [hdst.1]; exact ih)
    simpa [toE, hsrc.1] using this

theorem xto_nr : ∀ {a t : Anchor}, XTo (canon ops) Xl a t → ∀ x, a = .atom x → x ∈ Xl → ∀ y, t = .atom y →
    NR (cX Xl) (FL.outX (cX Xl) (canonF E ops)) x y := by
  intro a t ht
  induction ht with
  | refl _ =>
    intro x hx _ y hy
    rw [hx] at hy; cases hy; exact .refl _
  | @step e t he hx _ ih =>
    intro x hsx hxl y hy
    obtain ⟨z, hz, hzl⟩ := inX_true hx
    obtain ⟨fe, hfe, rfl⟩ := (cedge_iff hh hm _).1 he
    have h1 : fe.1 = .atom x := hsx
    have h2 : fe.2.1 = .atom z := hz
    refine .step ?_ (ih z hz hzl y hy)
    refine List.mem_filterMap.2 ⟨fe, ?_, ?_⟩
    · rw [outX_get, List.mem_reverse, List.mem_filter]
      exact ⟨hfe, by simp [srcIn, h1, (cX_mem Xl x).2 hxl]⟩
    · rw [h2]; simp [(cX_mem Xl z).2 hzl]

/-- The pseudo-edge triples agree. -/
theorem ps_tri (t : Anchor × Anchor × Bool) :
    t ∈ (cPs Xl (canonF E ops)).map (triFE (canonF E ops)) ↔
      t ∈ (pseudoAll (canon ops) Xl).map (triP (canon ops)) := by
  have hfacts := cPs_facts Xl (canonF E ops)
  constructor
  · intro ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨e, he, x, hx, h, hhx, rfl⟩ := hfacts.2.1 p hp
    obtain ⟨he, hc⟩ := List.mem_filter.1 he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rw [inXS_eq, inXS_eq] at hc
    have hxl : x ∈ Xl := by rw [hx, inX_atom] at hc; exact hc.2
    obtain ⟨y, hny, hy⟩ := (cR_iff Xl _ hxl h).1 hhx
    obtain ⟨hy, hnx⟩ := List.mem_filter.1 hy
    rw [outX_get, List.mem_reverse, List.mem_filter] at hy
    obtain ⟨hy, hsrc⟩ := hy
    simp only [srcIn, Bool.and_eq_true, beq_iff_eq] at hsrc
    simp only [Bool.not_eq_true'] at hnx
    rw [inXS_eq] at hnx
    refine List.mem_map.2 ⟨(⟨(toE E ex e).src, (toE E ex h).dst, (toE E ex h).creator⟩, toE E ex h),
      mem_pseudoAll.2 ⟨toE E ex e, (cedge_iff hh hm _).2 ⟨e, he, rfl⟩, hc.1, hc.2, toE E ex h |>.src, ?_,
        toE E ex h, (cedge_iff hh hm _).2 ⟨h, hy, rfl⟩, rfl, hnx, rfl⟩, ?_⟩
    · rw [mem_closeX]
      show XTo _ _ e.2.1 h.1
      rw [hx, hsrc.1]; exact nr_xto Xl hh hm hny
    · show (e.1, h.2.1, (canon ops).dead (toE E ex h)) = _
      rw [cdead hh hm hy]; rfl
  · intro ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨e', he', h1, h2, x', hx', h', hh', hs, hd, rfl⟩ := mem_pseudoAll.1 hp
    obtain ⟨x, hx, hxl⟩ := inX_true h2
    obtain ⟨fe, hfe, rfl⟩ := (cedge_iff hh hm _).1 he'
    obtain ⟨fh, hfh, rfl⟩ := (cedge_iff hh hm _).1 hh'
    rw [mem_closeX] at hx'
    have hxt : inX Xl x' = true := xto_inX hx' h2
    obtain ⟨y, hy, hyl⟩ := inX_true hxt
    have hny := xto_nr Xl hh hm hx' x hx hxl y hy
    have hfent : fe ∈ cEntries Xl (canonF E ops) := List.mem_filter.2 ⟨hfe, by
      rw [inXS_eq, inXS_eq]; simp only [Bool.and_eq_true, Bool.not_eq_true']; exact ⟨h1, h2⟩⟩
    have hfr : fh ∈ cR Xl (canonF E ops) x := by
      refine (cR_iff Xl _ hxl fh).2 ⟨y, hny, List.mem_filter.2 ⟨?_, ?_⟩⟩
      · rw [outX_get, List.mem_reverse, List.mem_filter]
        refine ⟨hfh, ?_⟩
        have : fh.1 = .atom y := by rw [← hy, ← hs]; rfl
        simp [srcIn, this, (cX_mem Xl y).2 hyl]
      · rw [inXS_eq]; simp only [Bool.not_eq_true']; exact hd
    obtain ⟨q, hq, hqt⟩ := hfacts.2.2 fe hfent x hx fh hfr
    refine List.mem_map.2 ⟨q, hq, ?_⟩
    rw [hqt]
    show _ = (fe.1, fh.2.1, (canon ops).dead (toE E ex fh))
    rw [cdead hh hm hfh]

end Canon

/-! ## Assembly -/

theorem nmap_filter_getD (t : NMap (List FEdge)) (f : Nat → List FEdge → Bool) (k : Nat) :
    (t.filter f).getD k [] = if f k (t.getD k []) then t.getD k [] else [] := by
  rw [Std.TreeMap.getD_filter]
  simp only [Std.TreeMap.getKey_eq]
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases h : t[k]? <;> simp [Option.pfilter] <;> split <;> rfl

theorem nset_filter_contains (t : NSet) (f : Nat → Bool) (k : Nat) : (t.filter f).contains k = (t.contains k && f k) := by
  apply Bool.eq_iff_iff.2
  rw [Std.TreeSet.contains_iff_mem, Std.TreeSet.mem_filter, Bool.and_eq_true, Std.TreeSet.contains_iff_mem]
  constructor
  · rintro ⟨h, hf⟩; exact ⟨h, by simpa using hf⟩
  · rintro ⟨h, hf⟩; exact ⟨h, by simpa using hf⟩

theorem incM_fold : ∀ (l : List FEdge) (m : NMap (List FEdge)) (y : Nat) (fe : FEdge),
    fe ∈ (l.foldl (fun m e => match e.2.1 with
      | .atom y => m.insert y (e :: m.getD y [])
      | _ => m) m).getD y [] ↔ (fe ∈ l ∧ fe.2.1 = .atom y) ∨ fe ∈ m.getD y []
  | [], m, y, fe => by simp
  | e :: l, m, y, fe => by
    rw [List.foldl_cons, incM_fold l _ y fe]
    rcases e with ⟨a, b, c, d⟩
    cases b with
    | atom w =>
      simp only
      rw [nat_map_getD_insert]
      by_cases hw : w = y
      · subst hw; rw [if_pos rfl]; simp only [List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | rfl | h)
          · exact .inl ⟨.inr h1, h2⟩
          · exact .inl ⟨.inl rfl, rfl⟩
          · exact .inr h
        · rintro (⟨rfl | h1, h2⟩ | h)
          · exact .inr (.inl rfl)
          · exact .inl ⟨h1, h2⟩
          · exact .inr (.inr h)
      · rw [if_neg hw]
        simp only [List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact .inl ⟨.inr h1, h2⟩
          · exact .inr h
        · rintro (⟨rfl | h1, h2⟩ | h)
          · cases h2; exact absurd rfl hw
          · exact .inl ⟨h1, h2⟩
          · exact .inr h
    | start =>
      simp only [List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact .inl ⟨.inr h1, h2⟩
        · exact .inr h
      · rintro (⟨rfl | h1, h2⟩ | h)
        · cases h2
        · exact .inl ⟨h1, h2⟩
        · exact .inr h
    | stop =>
      simp only [List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact .inl ⟨.inr h1, h2⟩
        · exact .inr h
      · rintro (⟨rfl | h1, h2⟩ | h)
        · cases h2
        · exact .inl ⟨h1, h2⟩
        · exact .inr h

/-- The incoming index of a compacted snapshot is its edges by target. -/
theorem compact_inc (Xl : List Nat) (s : FL) :
    ∀ y fe, fe ∈ (s.compact Xl).inc.getD y [] ↔ fe ∈ (s.compact Xl).edgesRev ∧ fe.2.1 = .atom y := by
  have hfacts := CA.cPs_facts Xl s
  intro y fe
  rw [CA.inc_eq, nmap_filter_getD, CA.edgesRev_eq]
  unfold CA.cIncM
  split
  · rename_i hy
    rw [incM_fold]
    simp [nat_map_getD_empty]
  · rename_i hy
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hy
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hfe hd
    rcases List.mem_append.1 hfe with hfe | hfe
    · obtain ⟨e, he, x, hx, h, hhx, rfl⟩ := hfacts.2.1 fe hfe
      obtain ⟨-, hc⟩ := List.mem_filter.1 he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hxl : x ∈ Xl := by simp only [CA.inXS_eq] at hc; rw [hx, inX_atom] at hc; exact hc.2
      obtain ⟨y', -, hy'⟩ := (CA.cR_iff Xl s hxl h).1 hhx
      obtain ⟨-, hn⟩ := List.mem_filter.1 hy'
      simp only at hd
      rw [hd] at hn
      simp [FL.inXS, hy] at hn
    · obtain ⟨-, hc⟩ := List.mem_filter.1 hfe
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rw [hd] at hc
      simp [FL.inXS, hy] at hc

theorem compact_agree : CompactAgree := by
  intro E ex ops Xl hh hm _
  have hdead : ∀ e₁ ∈ (canon ops).edges, ∀ e₂ ∈ (canon ops).edges, e₁.dst = e₂.dst → e₁.creator = e₂.creator →
      (canon ops).dead e₁ = (canon ops).dead e₂ := fun _ h1 _ h2 hd hc => canon_dead_same h1 h2 hd hc
  have hk : ∀ k ∈ (canon ops).kills, k.1 ∈ (canon ops).edges := canon_kills
  -- abbreviations
  have L_edges := canonF_edges (E := E) (ex := ex) hh hm
  have L_dead : ∀ fe ∈ (canonF E ops).edgesRev, (canon ops).dead (toE E ex fe) = (canonF E ops).deadE fe :=
    fun fe h => cdead hh hm h
  have L_verts := cverts (E := E) (ex := ex) hh hm
  have L_ps := ps_tri (E := E) (ex := ex) Xl hh hm
  generalize hs : canonF E ops = s at L_edges L_dead L_verts L_ps ⊢
  have hfacts := CA.cPs_facts Xl s
  -- dead flags of the compacted snapshot
  have hdE : ∀ fe ∈ CA.cPs Xl s ++ CA.cKeep Xl s, (s.compact Xl).deadE fe = s.deadE fe := by
    intro fe hfe
    unfold FL.deadE
    rw [CA.dead_eq', nset_filter_contains]
    have : (CA.cKeys Xl s).contains (eKey fe) = true := foldl_insert_contains.2 (.inr ⟨fe, hfe, rfl⟩)
    rw [this, Bool.and_true]
  have htriF : triF (s.compact Xl) = (CA.cPs Xl s ++ CA.cKeep Xl s).map (CA.triFE s) := by
    unfold triF
    rw [CA.edgesRev_eq]
    refine List.map_congr_left fun fe hfe => ?_
    simp only [CA.triFE, hdE fe hfe]
  -- the kept edges
  let P : Edge → Bool := fun e => !inX Xl e.src && !inX Xl e.dst
  have hkeepF : CA.cKeep Xl s = s.edgesRev.filter (P ∘ toE E ex) := by
    unfold CA.cKeep
    congr 1
    funext fe
    simp only [Function.comp, P, toE, CA.inXS_eq]
  have hkeepMap : (CA.cKeep Xl s).map (toE E ex) = ((canon ops).edges.filter P).reverse := by
    rw [hkeepF, ← List.filter_map]
    rw [L_edges, List.filter_reverse]
    rfl
  have hkeepTri : (CA.cKeep Xl s).map (CA.triFE s) =
      (((canon ops).edges.filter P).reverse).map fun e => (e.src, e.dst, (canon ops).dead e) := by
    rw [← hkeepMap, List.map_map]
    refine List.map_congr_left fun fe hfe => ?_
    have hfe' : fe ∈ s.edgesRev := by rw [hkeepF] at hfe; exact (List.mem_filter.1 hfe).1
    show _ = (fe.1, fe.2.1, (canon ops).dead (toE E ex fe))
    rw [L_dead fe hfe']
    rfl
  -- the compacted graph's triples
  have htriG : triG (G.compact Xl (canon ops)) =
      ((canon ops).edges.filter P).map (fun e => (e.src, e.dst, (canon ops).dead e)) ++
        (mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).map (triP (canon ops)) := by
    unfold triG
    show (((canon ops).edges.filter P) ++ (mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).map (·.1)).map _ = _
    rw [List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun e he => ?_
      obtain ⟨he, hp⟩ := List.mem_filter.1 he
      simp only [P, Bool.and_eq_true, Bool.not_eq_true'] at hp
      simp only [compact_dead_keep hdead hk he hp.1 hp.2]
    · refine List.map_congr_left fun p hp => ?_
      simp only [Function.comp, triP, compact_dead_pseudo hdead hk hp]
  -- pseudo triples
  have hps : ∀ t, t ∈ (CA.cPs Xl s).map (CA.triFE s) ↔
      t ∈ (mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).map (triP (canon ops)) := by
    intro t
    rw [merge_tri]
    exact L_ps t
  have hmn : ((mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).map (triP (canon ops))).Nodup := by
    rw [mergePseudo_eq]; exact merge_nodup _ _ [] List.nodup_nil
  have hlenP : (CA.cPs Xl s).length = (mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).length := by
    have a := hfacts.1.length_le_of_subset (fun t ht => (hps t).1 ht)
    have b := hmn.length_le_of_subset (fun t ht => (hps t).2 ht)
    simp only [List.length_map] at a b
    omega
  have hlenK : (CA.cKeep Xl s).length = ((canon ops).edges.filter P).length := by
    have := congrArg List.length hkeepMap
    simpa using this
  -- triples agree
  have ht : ∀ t, t ∈ triF (s.compact Xl) ↔ t ∈ triG (G.compact Xl (canon ops)) := by
    intro t
    rw [htriF, htriG, List.map_append, List.mem_append, List.mem_append, hkeepTri, hps, List.map_reverse,
      List.mem_reverse]
    exact or_comm
  -- vertices
  have hv : ∀ x, (s.compact Xl).verts.contains x = true ↔ x ∈ (G.compact Xl (canon ops)).verts := by
    intro x
    rw [CA.verts_eq, nset_filter_contains]
    show _ ↔ x ∈ (canon ops).verts.filter _
    rw [List.mem_filter, Bool.and_eq_true, L_verts x]
    have e : (CA.cX Xl).contains x = Xl.contains x := Bool.eq_iff_iff.2 (by rw [CA.cX_mem, List.contains_iff_mem])
    rw [e]
  have hinc := compact_inc Xl s
  obtain ⟨halive, hzombie⟩ := alive_zombie_of hinc hv ht
  refine ⟨hv, ht, ?_, halive, hzombie⟩
  rw [CA.edgesRev_eq, List.length_append, hlenP, hlenK]
  show _ = ((canon ops).edges.filter P ++ (mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).map (·.1)).length
  simp [Nat.add_comm]

end Mochi.Impl.Fast.LP
