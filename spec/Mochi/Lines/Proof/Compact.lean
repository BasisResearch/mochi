import Mochi.Lines.Compact
import Mochi.Lines.Main

/-!
# Tombstone compaction: proofs (C11)

The proofs of the statements in `Lines/Compact.lean`.

**The simulation.** `Sim X g g'` relates a graph state `g` to a state `g'`
that stands for `g` with the lines `X` contracted away: the same vertices but
`X`; every edge of `g'` joins lines outside `X`, is a reachability of `g`, and
carries the dead flag of an edge of `g` into the same line with the same
creator; every edge of `g` outside `X` is kept; every path through `X` has a
pseudo-edge with the dead flag of its last hop; and every line of `X` that
leads out of `X` is entered from outside `X`. `sim_denotes_iff`: related
states denote the same documents. `compact_sim`: `G.compact` is related to
the set-defined state of a history. `sim_apply`: applying an op that is past
the horizon to both sides keeps them related (inserts never name a line of
`X`; a delete saw every creator of an edge out of `X`, so the merged
pseudo-edges die together).
-/

namespace Mochi.Lines

namespace Incr

open Proof

/-! ## Small facts -/

theorem inX_atom {X : List OpId} {x : OpId} : inX X (.atom x) = true ↔ x ∈ X := by
  simp [inX]

theorem inX_true {X : List OpId} {a : Anchor} (h : inX X a = true) : ∃ x, a = .atom x ∧ x ∈ X := by
  cases a with
  | atom x => exact ⟨x, rfl, inX_atom.1 h⟩
  | start => simp [inX] at h
  | stop => simp [inX] at h

theorem inX_false_of {X : List OpId} {x : OpId} (h : x ∉ X) : inX X (.atom x) = false := by
  cases hc : inX X (.atom x)
  · rfl
  · exact absurd (inX_atom.1 hc) h

theorem dead_iff_mem {g : G} {e : Edge} : g.dead e = true ↔ ∃ k ∈ g.kills, k.1 = e := by
  simp [G.dead, List.any_eq_true, beq_iff_eq]

/-! ## The closure `closeX` -/

theorem closeX_sound (g : G) (X : List OpId) (P : Anchor → Prop)
    (hP : ∀ e ∈ g.edges, P e.src → inX X e.dst = true → P e.dst) :
    ∀ n seen, (∀ y ∈ seen, P y) → ∀ y ∈ closeX g X n seen, P y := by
  intro n
  induction n with
  | zero => intro seen h y hy; exact h y hy
  | succ n ih =>
    intro seen h y hy
    simp only [closeX] at hy
    split at hy
    · exact h y hy
    · refine ih _ (fun z hz => ?_) y hy
      rcases List.mem_append.1 hz with hz | hz
      · exact h z hz
      · rw [List.mem_eraseDups] at hz
        obtain ⟨e, he, hfe⟩ := List.mem_filterMap.1 hz
        split at hfe
        · rename_i hc
          cases hfe
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
          exact hP e he (h _ hc.1.1) hc.1.2
        · cases hfe

theorem closeX_sup (g : G) (X : List OpId) :
    ∀ n seen, ∀ y ∈ seen, y ∈ closeX g X n seen := by
  intro n
  induction n with
  | zero => intro seen y hy; exact hy
  | succ n ih =>
    intro seen y hy
    simp only [closeX]
    split
    · exact hy
    · exact ih _ y (List.mem_append_left _ hy)

theorem length_lt_of_sublist {α} {l₁ l₂ : List α} {a : α} (hs : l₁.Sublist l₂) (h₂ : a ∈ l₂)
    (h₁ : a ∉ l₁) : l₁.length < l₂.length := by
  rcases Nat.lt_or_eq_of_le hs.length_le with h | h
  · exact h
  · exact absurd ((hs.eq_of_length h) ▸ h₂) h₁

theorem filter_sublist_of_imp {α} {p q : α → Bool} (h : ∀ y, p y = true → q y = true) :
    ∀ {l : List α}, (l.filter p).Sublist (l.filter q)
  | [] => .refl _
  | a :: l => by
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · rw [if_pos hp, if_pos (h a hp)]; exact filter_sublist_of_imp h |>.cons_cons a
    · rw [if_neg hp]
      split
      · exact (filter_sublist_of_imp h).cons a
      · exact filter_sublist_of_imp h

theorem closeX_closed (g : G) (X : List OpId) (L : List Anchor) (hL : ∀ e ∈ g.edges, e.dst ∈ L) :
    ∀ n seen, (L.filter (fun y => !seen.contains y)).length < n →
      ∀ e ∈ g.edges, e.src ∈ closeX g X n seen → inX X e.dst = true → e.dst ∈ closeX g X n seen := by
  intro n
  induction n with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro seen hlt e he hs hx
    simp only [closeX] at hs ⊢
    split at hs
    · rename_i hemp
      rw [if_pos hemp]
      refine Classical.byContradiction fun hn => ?_
      have hmem : e.dst ∈ g.edges.filterMap fun e =>
          if seen.contains e.src && inX X e.dst && !seen.contains e.dst then some e.dst else none := by
        refine List.mem_filterMap.2 ⟨e, he, ?_⟩
        rw [if_pos]
        simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true']
        refine ⟨⟨hs, hx⟩, ?_⟩
        cases hc : seen.contains e.dst
        · rfl
        · exact absurd (List.contains_iff_mem.1 hc) hn
      rw [List.isEmpty_iff] at hemp
      rw [hemp] at hmem
      cases hmem
    · rename_i hne
      rw [if_neg hne]
      refine ih _ ?_ e he hs hx
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (fun h => hne (List.isEmpty_iff.2 h))
      obtain ⟨e₀, he₀, hfe⟩ := List.mem_filterMap.1 hy
      split at hfe
      · rename_i hc
        cases hfe
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        refine Nat.lt_of_lt_of_le (length_lt_of_sublist (a := e₀.dst) ?_ ?_ ?_) (Nat.le_of_lt_succ hlt)
        · refine filter_sublist_of_imp fun y hy => ?_
          simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff] at hy ⊢
          exact hy.1
        · exact List.mem_filter.2 ⟨hL _ he₀, by rw [hc.2]; rfl⟩
        · intro hm
          have := (List.mem_filter.1 hm).2
          simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff] at this
          have h2 : (List.eraseDups _).contains e₀.dst = true :=
            List.contains_iff_mem.2 (List.mem_eraseDups.2 hy)
          rw [h2] at this
          exact absurd this.2 (by simp)
      · cases hfe

/-! ## Paths through `X` -/

/-- A path from `a` whose inner vertices are all in `X`, with last edge `h`. -/
inductive XTail (g : G) (X : List OpId) : Anchor → Edge → Prop
  | last {h : Edge} : h ∈ g.edges → XTail g X h.src h
  | step {e h : Edge} : e ∈ g.edges → inX X e.dst = true → XTail g X e.dst h → XTail g X e.src h

/-- A path from `a` to `t` whose vertices after `a` are all in `X`. -/
inductive XTo (g : G) (X : List OpId) : Anchor → Anchor → Prop
  | refl (a : Anchor) : XTo g X a a
  | step {e : Edge} {t : Anchor} : e ∈ g.edges → inX X e.dst = true → XTo g X e.dst t → XTo g X e.src t

theorem XTail.mem {g : G} {X : List OpId} {a : Anchor} {h : Edge} (ht : XTail g X a h) : h ∈ g.edges := by
  induction ht with
  | last hh => exact hh
  | step _ _ _ ih => exact ih

theorem XTail.src_in {g : G} {X : List OpId} {a : Anchor} {h : Edge} (ht : XTail g X a h) :
    inX X a = true → inX X h.src = true := by
  induction ht with
  | last _ => exact id
  | step _ hx _ ih => exact fun _ => ih hx

theorem XTail.reach {g : G} {X : List OpId} {a : Anchor} {h : Edge} (ht : XTail g X a h) :
    g.Reach a h.dst := by
  induction ht with
  | last hh => exact .edge hh
  | step he _ _ ih => exact .trans (.edge he) ih

theorem XTail.closure {g : G} {X : List OpId} (R : List Anchor)
    (hc : ∀ e ∈ g.edges, e.src ∈ R → inX X e.dst = true → e.dst ∈ R) {a : Anchor} {h : Edge}
    (ht : XTail g X a h) : a ∈ R → h.src ∈ R := by
  induction ht with
  | last _ => exact id
  | step he hx _ ih => exact fun ha => ih (hc _ he ha hx)

theorem XTail.mono {g g₁ : G} {X : List OpId} (hm : ∀ e ∈ g.edges, e ∈ g₁.edges) {a : Anchor} {h : Edge}
    (ht : XTail g X a h) : XTail g₁ X a h := by
  induction ht with
  | last hh => exact .last (hm _ hh)
  | step he hx _ ih => exact .step (hm _ he) hx ih

theorem XTail.restrict {g g₁ : G} {X : List OpId} (hm : ∀ e ∈ g₁.edges, inX X e.dst = true → e ∈ g.edges)
    {a : Anchor} {h : Edge} (ht : XTail g₁ X a h) (hh : h ∈ g.edges) : XTail g X a h := by
  induction ht with
  | last _ => exact .last hh
  | step he hx _ ih => exact .step (hm _ he hx) hx (ih hh)

theorem XTo.snoc {g : G} {X : List OpId} {a t : Anchor} (ht : XTo g X a t) {e : Edge} (he : e ∈ g.edges)
    (hs : e.src = t) (hx : inX X e.dst = true) : XTo g X a e.dst := by
  induction ht with
  | refl _ => rw [← hs]; exact .step he hx (.refl _)
  | step he' hx' _ ih => exact .step he' hx' (ih hs)

theorem XTo.mono {g g₁ : G} {X : List OpId} (hm : ∀ e ∈ g.edges, e ∈ g₁.edges) {a t : Anchor}
    (ht : XTo g X a t) : XTo g₁ X a t := by
  induction ht with
  | refl _ => exact .refl _
  | step he hx _ ih => exact .step (hm _ he) hx ih

theorem XTo.tail {g : G} {X : List OpId} {a t : Anchor} (ht : XTo g X a t) {h : Edge} (hh : h ∈ g.edges)
    (hs : h.src = t) : XTail g X a h := by
  induction ht with
  | refl _ => rw [← hs]; exact .last hh
  | step he hx _ ih => exact .step he hx (ih hs)

/-! ## Pseudo-edges -/

theorem mem_pseudoAll {g : G} {X : List OpId} {p : Edge × Edge} :
    p ∈ pseudoAll g X ↔ ∃ e ∈ g.edges, inX X e.src = false ∧ inX X e.dst = true ∧
      ∃ x ∈ closeX g X (g.edges.length + 1) [e.dst], ∃ h ∈ g.edges, h.src = x ∧ inX X h.dst = false ∧
        p = (⟨e.src, h.dst, h.creator⟩, h) := by
  unfold pseudoAll
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hh, hc'⟩ := List.mem_filter.1 hh
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc'
      exact ⟨e, he, hc.1, hc.2, x, hx, h, hh, hc'.1, hc'.2, rfl⟩
    · cases hp
  · rintro ⟨e, he, h1, h2, x, hx, h, hh, hs, hd, rfl⟩
    refine ⟨e, he, ?_⟩
    rw [if_pos (by simp [h1, h2])]
    refine List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨h, List.mem_filter.2 ⟨hh, ?_⟩, rfl⟩⟩
    simp [hs, hd]

theorem pseudo_facts {g : G} {X : List OpId} {p : Edge × Edge} (hp : p ∈ pseudoAll g X) :
    p.2 ∈ g.edges ∧ p.1.dst = p.2.dst ∧ p.1.creator = p.2.creator ∧ inX X p.1.src = false ∧
      inX X p.2.src = true ∧ inX X p.2.dst = false ∧ g.Reach p.1.src p.1.dst := by
  obtain ⟨e, he, h1, h2, x, hx, h, hh, hs, hd, rfl⟩ := mem_pseudoAll.1 hp
  have hP := closeX_sound g X (fun y => inX X y = true ∧ (y = e.dst ∨ g.Reach e.dst y))
    (fun e' he' ⟨_, hr⟩ hx' => ⟨hx', .inr (hr.elim (fun h => h ▸ .edge he') (fun r => .trans r (.edge he')))⟩)
    _ [e.dst] (fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨h2, .inl rfl⟩) x hx
  refine ⟨hh, rfl, rfl, h1, hs ▸ hP.1, hd, ?_⟩
  show g.Reach e.src h.dst
  have hr : g.Reach e.src x := hP.2.elim (fun h => h ▸ .edge he) (fun r => .trans (.edge he) r)
  exact .trans hr (hs ▸ .edge hh)

/-! ## Merging pseudo-edges -/

/-- The step of `mergePseudo`. -/
def mF (g : G) (acc : List (Edge × Edge)) (p : Edge × Edge) : List (Edge × Edge) :=
  if acc.any fun q => q.1.src == p.1.src && q.1.dst == p.1.dst && g.dead q.2 == g.dead p.2 then acc
  else acc ++ [p]

theorem mergePseudo_eq (g : G) (ps : List (Edge × Edge)) : mergePseudo g ps = ps.foldl (mF g) [] := rfl

theorem merge_acc (g : G) : ∀ (ps acc : List (Edge × Edge)), ∀ q ∈ acc, q ∈ ps.foldl (mF g) acc
  | [], _, _, hq => hq
  | p :: ps, acc, q, hq => by
    refine merge_acc g ps _ q ?_
    unfold mF; split
    · exact hq
    · exact List.mem_append_left _ hq

theorem merge_sub (g : G) : ∀ (ps acc : List (Edge × Edge)), ∀ q ∈ ps.foldl (mF g) acc, q ∈ acc ∨ q ∈ ps
  | [], _, _, hq => .inl hq
  | p :: ps, acc, q, hq => by
    rcases merge_sub g ps _ q hq with h | h
    · unfold mF at h; split at h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (List.mem_singleton.1 h ▸ List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem merge_cover (g : G) : ∀ (ps acc : List (Edge × Edge)), ∀ p ∈ ps,
    ∃ q ∈ ps.foldl (mF g) acc, q.1.src = p.1.src ∧ q.1.dst = p.1.dst ∧ g.dead q.2 = g.dead p.2
  | [], _, _, hp => absurd hp List.not_mem_nil
  | p' :: ps, acc, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · show ∃ q ∈ ps.foldl (mF g) (mF g acc p), _
      unfold mF; split
      · rename_i hc
        obtain ⟨q, hq, hc⟩ := List.any_eq_true.1 hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨q, merge_acc g ps _ q hq, hc.1.1, hc.1.2, hc.2⟩
      · exact ⟨p, merge_acc g ps _ p (List.mem_append_right _ (List.mem_singleton_self _)), rfl, rfl, rfl⟩
    · exact merge_cover g ps _ p hp

theorem mem_merge {g : G} {ps : List (Edge × Edge)} {q : Edge × Edge} (hq : q ∈ mergePseudo g ps) : q ∈ ps := by
  rw [mergePseudo_eq] at hq
  exact (merge_sub g ps [] q hq).resolve_left List.not_mem_nil

/-! ## Dead flags after compaction -/

section CompactDead

variable {g : G} {X : List OpId}
  (hdead : ∀ e₁ ∈ g.edges, ∀ e₂ ∈ g.edges, e₁.dst = e₂.dst → e₁.creator = e₂.creator → g.dead e₁ = g.dead e₂)
  (hk : ∀ k ∈ g.kills, k.1 ∈ g.edges)

include hdead hk in
theorem compact_dead_keep {e : Edge} (he : e ∈ g.edges) (h1 : inX X e.src = false) (h2 : inX X e.dst = false) :
    (G.compact X g).dead e = g.dead e := by
  apply Bool.eq_iff_iff.2
  rw [dead_iff_mem, dead_iff_mem]
  simp only [G.compact, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨k, hk' | ⟨q, hq, k', hk', rfl⟩, rfl⟩
    · exact ⟨k, hk'.1, rfl⟩
    · obtain ⟨hk'', hkq⟩ := hk'
      have hkq : k'.1 = q.2 := beq_iff_eq.1 hkq
      obtain ⟨hq2, hd, hc, -⟩ := pseudo_facts (mem_merge hq)
      have h' : g.dead q.2 = true := dead_iff_mem.2 ⟨k', hk'', hkq⟩
      rw [← dead_iff_mem, hdead _ he _ hq2 hd hc]
      exact h'
  · rintro ⟨k, hk', rfl⟩
    refine ⟨k, .inl ⟨hk', ?_⟩, rfl⟩
    exact List.contains_iff_mem.2 (List.mem_filter.2 ⟨he, by simp [h1, h2]⟩)

include hdead hk in
theorem compact_dead_pseudo {p : Edge × Edge} (hp : p ∈ mergePseudo g (pseudoAll g X)) :
    (G.compact X g).dead p.1 = g.dead p.2 := by
  obtain ⟨hp2, hd, hc, -, -, -, -⟩ := pseudo_facts (mem_merge hp)
  apply Bool.eq_iff_iff.2
  rw [dead_iff_mem, dead_iff_mem]
  simp only [G.compact, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨k, ⟨hk', hkeep⟩ | ⟨q, hq, k', hk', rfl⟩, hkp⟩
    · have hke : k.1 ∈ g.edges := hk _ hk'
      rw [← dead_iff_mem, ← hdead _ hke _ hp2 (by rw [hkp, hd]) (by rw [hkp, hc])]
      exact dead_iff_mem.2 ⟨k, hk', rfl⟩
    · obtain ⟨hk'', hkq⟩ := hk'
      have hkq : k'.1 = q.2 := beq_iff_eq.1 hkq
      obtain ⟨hq2, hd', hc', -⟩ := pseudo_facts (mem_merge hq)
      have hkp : q.1 = p.1 := hkp
      rw [← dead_iff_mem, ← hdead _ hq2 _ hp2 (by rw [← hd', hkp, hd]) (by rw [← hc', hkp, hc])]
      exact dead_iff_mem.2 ⟨k', hk'', hkq⟩
  · rintro ⟨k, hk', hkp⟩
    exact ⟨(p.1, k.2), .inr ⟨p, hp, k, ⟨hk', beq_iff_eq.2 hkp⟩, rfl⟩, rfl⟩

end CompactDead

/-! ## The simulation -/

/-- `g'` stands for `g` with the lines `X` contracted away. -/
structure Sim (X : List OpId) (g g' : G) : Prop where
  verts : ∀ x, x ∈ g'.verts ↔ x ∈ g.verts ∧ x ∉ X
  xdead : ∀ x ∈ X, ∀ e ∈ g.edges, e.dst = .atom x → g.dead e = true
  xin : ∀ x ∈ X, x ∈ g.verts → ∃ e ∈ g.edges, e.dst = .atom x
  sound : ∀ e' ∈ g'.edges, inX X e'.src = false ∧ inX X e'.dst = false ∧ g.Reach e'.src e'.dst ∧
    ∃ h ∈ g.edges, h.dst = e'.dst ∧ h.creator = e'.creator ∧ g'.dead e' = g.dead h
  keep : ∀ h ∈ g.edges, inX X h.src = false → inX X h.dst = false → h ∈ g'.edges ∧ g'.dead h = g.dead h
  pseudo : ∀ a h, XTail g X a h → inX X a = false → inX X h.src = true → inX X h.dst = false →
    ∃ e' ∈ g'.edges, e'.src = a ∧ e'.dst = h.dst ∧ g'.dead e' = g.dead h ∧
      ∃ h' ∈ g.edges, inX X h'.src = true ∧ h'.dst = h.dst ∧ h'.creator = e'.creator
  back : ∀ h ∈ g.edges, inX X h.src = true → inX X h.dst = false → ∃ a, inX X a = false ∧ XTail g X a h
  kE : ∀ k ∈ g.kills, k.1 ∈ g.edges
  kE' : ∀ k ∈ g'.kills, k.1 ∈ g'.edges
  eV : ∀ e ∈ g.edges, g.has e.src = true ∧ g.has e.dst = true

section SimFacts

variable {X : List OpId} {g g' : G}

theorem Sim.flags (S : Sim X g g') {x : OpId} (hx : x ∉ X) (b : Bool) :
    (∃ e' ∈ g'.edges, e'.dst = .atom x ∧ g'.dead e' = b) ↔ (∃ h ∈ g.edges, h.dst = .atom x ∧ g.dead h = b) := by
  constructor
  · rintro ⟨e', he', hd, rfl⟩
    obtain ⟨-, -, -, h, hh, hhd, -, hdd⟩ := S.sound e' he'
    exact ⟨h, hh, hhd.trans hd, hdd.symm⟩
  · rintro ⟨h, hh, hd, rfl⟩
    have hdx : inX X h.dst = false := by rw [hd]; exact inX_false_of hx
    cases hs : inX X h.src
    · obtain ⟨hk, hkd⟩ := S.keep h hh hs hdx
      exact ⟨h, hk, hd, hkd⟩
    · obtain ⟨a, ha, ht⟩ := S.back h hh hs hdx
      obtain ⟨e', he', -, hed, hdd, -⟩ := S.pseudo a h ht ha hs hdx
      exact ⟨e', he', hed.trans hd, hdd⟩

theorem alive_iff' {g : G} {x : OpId} :
    g.alive x = true ↔ x ∈ g.verts ∧ ∀ e ∈ g.edges, e.dst = .atom x → g.dead e = false := by
  simp only [G.alive, G.incoming, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    List.mem_filter, beq_iff_eq, Bool.not_eq_true', and_imp]

theorem zombie_iff' {g : G} :
    g.zombie = true ↔ ∃ x ∈ g.verts, (∃ e ∈ g.edges, e.dst = .atom x ∧ g.dead e = true) ∧
      (∃ e ∈ g.edges, e.dst = .atom x ∧ g.dead e = false) := by
  simp only [G.zombie, G.incoming, List.any_eq_true, Bool.and_eq_true, List.mem_filter, beq_iff_eq,
    Bool.not_eq_true', and_assoc]

theorem Sim.not_alive (S : Sim X g g') {x : OpId} (hx : x ∈ X) : g.alive x = false := by
  cases ha : g.alive x
  · rfl
  · obtain ⟨hv, hall⟩ := alive_iff'.1 ha
    obtain ⟨e, he, hd⟩ := S.xin x hx hv
    have := S.xdead x hx e he hd
    rw [hall e he hd] at this; cases this

theorem Sim.alive_eq (S : Sim X g g') (x : OpId) : g'.alive x = g.alive x := by
  by_cases hx : x ∈ X
  · rw [S.not_alive hx]
    cases ha : g'.alive x
    · rfl
    · exact absurd ((S.verts x).1 (alive_iff'.1 ha).1).2 (fun h => h hx)
  · apply Bool.eq_iff_iff.2
    rw [alive_iff', alive_iff', S.verts x]
    have hf := S.flags hx true
    constructor
    · rintro ⟨⟨hv, -⟩, hall⟩
      refine ⟨hv, fun e he hd => ?_⟩
      cases hde : g.dead e
      · rfl
      · obtain ⟨e', he', hd', hdd⟩ := hf.2 ⟨e, he, hd, hde⟩
        rw [hall e' he' hd'] at hdd; cases hdd
    · rintro ⟨hv, hall⟩
      refine ⟨⟨hv, hx⟩, fun e' he' hd' => ?_⟩
      cases hde : g'.dead e'
      · rfl
      · obtain ⟨e, he, hd, hdd⟩ := hf.1 ⟨e', he', hd', hde⟩
        rw [hall e he hd] at hdd; cases hdd

theorem Sim.zombie_eq (S : Sim X g g') : g'.zombie = g.zombie := by
  apply Bool.eq_iff_iff.2
  rw [zombie_iff', zombie_iff']
  constructor
  · rintro ⟨x, hv, h1, h2⟩
    obtain ⟨hv, hx⟩ := (S.verts x).1 hv
    exact ⟨x, hv, (S.flags hx true).1 h1, (S.flags hx false).1 h2⟩
  · rintro ⟨x, hv, h1, h2⟩
    have hx : x ∉ X := fun hx => by
      obtain ⟨e, he, hd, hdd⟩ := h2
      rw [S.xdead x hx e he hd] at hdd; cases hdd
    exact ⟨x, (S.verts x).2 ⟨hv, hx⟩, (S.flags hx true).2 h1, (S.flags hx false).2 h2⟩

theorem Sim.reach_of (S : Sim X g g') {a b : Anchor} (r : g'.Reach a b) : g.Reach a b := by
  induction r with
  | edge he => exact (S.sound _ he).2.2.1
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Reachability as a chain of edges from the left. -/
inductive LP (g : G) : Anchor → Anchor → Prop
  | one {e : Edge} : e ∈ g.edges → LP g e.src e.dst
  | cons {e : Edge} {b : Anchor} : e ∈ g.edges → LP g e.dst b → LP g e.src b

theorem LP.trans {g : G} {a b c : Anchor} (h₁ : LP g a b) (h₂ : LP g b c) : LP g a c := by
  induction h₁ with
  | one he => exact .cons he h₂
  | cons he _ ih => exact .cons he (ih h₂)

theorem LP.of_reach {g : G} {a b : Anchor} (r : g.Reach a b) : LP g a b := by
  induction r with
  | edge he => exact .one he
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Sim.reach_to (S : Sim X g g') {y b : Anchor} (r : LP g y b) (hb : inX X b = false) :
    (inX X y = false → g'.Reach y b) ∧
    (inX X y = true → ∃ h, XTail g X y h ∧ inX X h.dst = false ∧ (h.dst = b ∨ g'.Reach h.dst b)) := by
  induction r with
  | @one e he =>
    refine ⟨fun hy => .edge (S.keep e he hy hb).1, fun hy => ⟨e, .last he, hb, .inl rfl⟩⟩
  | @cons e b he _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih hb
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · cases hd : inX X e.dst
      · exact .trans (.edge (S.keep e he hy hd).1) (ih₁ hd)
      · obtain ⟨h, ht, hhd, hr⟩ := ih₂ hd
        have ht' : XTail g X e.src h := .step he hd ht
        obtain ⟨e', he', hes, hed, -⟩ := S.pseudo _ h ht' hy (ht.src_in hd) hhd
        have r1 : g'.Reach e.src h.dst := hes ▸ hed ▸ .edge he'
        rcases hr with hr | hr
        · exact hr ▸ r1
        · exact .trans r1 hr
    · cases hd : inX X e.dst
      · exact ⟨e, .last he, hd, .inr (ih₁ hd)⟩
      · obtain ⟨h, ht, hhd, hr⟩ := ih₂ hd
        exact ⟨h, .step he hd ht, hhd, hr⟩

theorem Sim.reach_iff (S : Sim X g g') {a b : Anchor} (ha : inX X a = false) (hb : inX X b = false) :
    g'.Reach a b ↔ g.Reach a b :=
  ⟨S.reach_of, fun r => (S.reach_to (LP.of_reach r) hb).1 ha⟩

/-- **Related states denote the same documents.** -/
theorem sim_denotes_iff (S : Sim X g g') (d : Doc) : g'.Denotes d ↔ g.Denotes d := by
  have hal : g'.alive = g.alive := funext S.alive_eq
  have hlive : ∀ x, g.alive x = true → inX X (.atom x) = false := fun x ha => by
    cases hc : inX X (.atom x)
    · rfl
    · rw [S.not_alive (inX_atom.1 hc)] at ha; cases ha
  unfold G.Denotes
  rw [S.zombie_eq, hal]
  constructor
  · rintro ⟨hz, hm, hn, hp, ha⟩
    refine ⟨hz, hm, hn, hp.imp_of_mem fun hx hy r => ?_, fun x hx r => ha x hx ((S.reach_iff (hlive x hx) (hlive x hx)).2 r)⟩
    exact (S.reach_iff (hlive _ ((hm _).1 hx)) (hlive _ ((hm _).1 hy))).1 r
  · rintro ⟨hz, hm, hn, hp, ha⟩
    refine ⟨hz, hm, hn, hp.imp_of_mem fun hx hy r => ?_, fun x hx r => ha x hx ((S.reach_iff (hlive x hx) (hlive x hx)).1 r)⟩
    exact (S.reach_iff (hlive _ ((hm _).1 hx)) (hlive _ ((hm _).1 hy))).2 r

end SimFacts

/-! ## Compaction of a history's state -/

theorem mem_edges' {ops : List Op} {e : Edge} (he : e ∈ edges ops) :
    e.creator ∈ ops ∧ ∃ u v, e.creator.raw = .ins u v ∧
      (e = ⟨u, .atom e.creator.id, e.creator⟩ ∨ e = ⟨.atom e.creator.id, v, e.creator⟩) := by
  unfold edges at he
  obtain ⟨o, ho, he⟩ := List.mem_flatMap.1 he
  cases hr : o.raw with
  | ins u v =>
    rw [hr] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨ho, u, v, hr, .inl rfl⟩
    · exact ⟨ho, u, v, hr, .inr rfl⟩
  | del _ => rw [hr] at he; cases he

theorem edges_mono {A B : List Op} (h : ∀ o ∈ A, o ∈ B) {e : Edge} (he : e ∈ edges A) : e ∈ edges B := by
  unfold edges at he ⊢
  obtain ⟨o, ho, he⟩ := List.mem_flatMap.1 he
  exact List.mem_flatMap.2 ⟨o, h o ho, he⟩

theorem canon_dead_same {ops : List Op} {e₁ e₂ : Edge} (h₁ : e₁ ∈ edges ops) (h₂ : e₂ ∈ edges ops)
    (hd : e₁.dst = e₂.dst) (hc : e₁.creator = e₂.creator) : (canon ops).dead e₁ = (canon ops).dead e₂ := by
  rw [dead_canon h₁, dead_canon h₂]
  unfold Edge.dead
  rw [hd, hc]

theorem canon_kills {ops : List Op} : ∀ k ∈ (canon ops).kills, k.1 ∈ (canon ops).edges := by
  intro k hk
  obtain ⟨q, -, hk⟩ := List.mem_flatMap.1 hk
  exact (mem_killsBy.1 hk).1

theorem canon_has {ops : List Op} {y : OpId} : (canon ops).has (.atom y) = true ↔ y ∈ inserted ops := by
  simp [G.has, canon, List.contains_iff_mem]

theorem canon_eV {ops : List Op} (h : Hist ops) :
    ∀ e ∈ (canon ops).edges, (canon ops).has e.src = true ∧ (canon ops).has e.dst = true := by
  intro e he
  obtain ⟨hc, u, v, hr, he'⟩ := mem_edges' he
  have hins : e.creator.id ∈ inserted ops := mem_inserted.2 ⟨e.creator, hc, rfl, u, v, hr⟩
  have hctx : ∀ a, (a = u ∨ a = v) → (canon ops).has a = true := by
    intro a ha
    cases a with
    | atom y =>
      exact canon_has.2 (ins_saw_ctx h _ hc u v hr y (ha.imp (fun h => h.symm) (fun h => h.symm))).2
    | _ => rfl
  rcases he' with he' | he' <;> rw [he'] <;> exact ⟨by first | exact hctx _ (.inl rfl) | exact canon_has.2 hins,
    by first | exact canon_has.2 hins | exact hctx _ (.inr rfl)⟩

/-- Every dead line is entered from outside `X` by a path through `X`. -/
theorem reachX {X : List OpId} : ∀ {ops : List Op}, Hist ops → ∀ y ∈ inserted ops, y ∈ X →
    ∃ a, inX X a = false ∧ XTo (canon ops) X a (.atom y) := by
  intro ops h
  induction h with
  | nil => intro y hy; cases hy
  | @snoc ops o d h₀ hfresh hpast hcl hs hv ih =>
    have hH : Hist (ops ++ [o]) := .snoc h₀ hfresh hpast hcl hs hv
    have hmono : ∀ e ∈ (canon ops).edges, e ∈ (canon (ops ++ [o])).edges :=
      fun e he => edges_mono (fun o ho => List.mem_append_left _ ho) he
    intro y hy hyX
    rw [inserted_append] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨a, ha, ht⟩ := ih y hy hyX
      exact ⟨a, ha, ht.mono hmono⟩
    · cases hr : o.raw with
      | del x => rw [inserted_del hr] at hy; cases hy
      | ins u v =>
        rw [inserted_ins hr, List.mem_singleton] at hy
        subst hy
        have he₀ : (⟨u, .atom o.id, o⟩ : Edge) ∈ (canon (ops ++ [o])).edges :=
          own_edge_mem (List.mem_append_right _ (List.mem_singleton_self _)) hr
        have hx : inX X (Anchor.atom o.id) = true := inX_atom.2 hyX
        cases hu : inX X u
        · exact ⟨u, hu, .step he₀ hx (.refl _)⟩
        · obtain ⟨y', rfl, hy'X⟩ := inX_true hu
          obtain ⟨hp, hi⟩ := ins_saw_ctx hH o (List.mem_append_right _ (List.mem_singleton_self _)) _ v hr y' (.inl rfl)
          have hi' : y' ∈ inserted ops := by
            rw [inserted_append, inserted_ins hr] at hi
            rcases List.mem_append.1 hi with hi | hi
            · exact hi
            · rw [List.mem_singleton.1 hi] at hp
              exact absurd hp ((hist_basic hH).2.2.2 o (List.mem_append_right _ (List.mem_singleton_self _)))
          obtain ⟨a, ha, ht⟩ := ih y' hi' hy'X
          exact ⟨a, ha, (ht.mono hmono).snoc he₀ rfl hx⟩

/-- `G.compact` is related to any state with the vertices, edges and kills of
a history's set-defined state. -/
theorem compact_sim_of {ops : List Op} {X : List OpId} (h : Hist ops) (hX : ∀ x ∈ X, Dead ops x) {g : G}
    (hgv : ∀ x, x ∈ g.verts ↔ x ∈ inserted ops) (hge : ∀ e, e ∈ g.edges ↔ e ∈ edges ops)
    (hgk : ∀ k, k ∈ g.kills ↔ k ∈ killsOf ops) :
    Sim X g (G.compact X g) := by
  have gdead : ∀ e, g.dead e = (canon ops).dead e := fun e =>
    Bool.eq_iff_iff.2 (by rw [dead_iff_mem, dead_iff_mem]; simp only [hgk]; rfl)
  have hdead : ∀ e₁ ∈ g.edges, ∀ e₂ ∈ g.edges, e₁.dst = e₂.dst →
      e₁.creator = e₂.creator → g.dead e₁ = g.dead e₂ := fun _ h₁ _ h₂ hd hc => by
    rw [gdead, gdead]; exact canon_dead_same ((hge _).1 h₁) ((hge _).1 h₂) hd hc
  have hk : ∀ k ∈ g.kills, k.1 ∈ g.edges := fun k hk' => (hge _).2 (canon_kills k ((hgk k).1 hk'))
  have ghas : ∀ a, g.has a = (canon ops).has a := by
    intro a
    cases a with
    | atom y =>
      apply Bool.eq_iff_iff.2
      simp only [G.has, List.contains_iff_mem, canon, hgv]
    | _ => rfl
  have hkeep : ∀ e, e ∈ g.edges.filter (fun e => !inX X e.src && !inX X e.dst) ↔
      e ∈ g.edges ∧ inX X e.src = false ∧ inX X e.dst = false := by
    intro e; simp [List.mem_filter]
  have hedges : ∀ e', e' ∈ (G.compact X g).edges ↔
      e' ∈ g.edges.filter (fun e => !inX X e.src && !inX X e.dst) ∨
        ∃ p ∈ mergePseudo g (pseudoAll g X), p.1 = e' := by
    intro e'; simp [G.compact, List.mem_append, List.mem_map]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hk, ?_, fun e he' => by rw [ghas, ghas]; exact canon_eV h e ((hge e).1 he')⟩
  · intro x; simp [G.compact, List.mem_filter, List.contains_iff_mem]
  · intro x hx e he hd
    rw [gdead, dead_canon ((hge e).1 he)]
    exact (hX x hx).2 e (List.mem_filter.2 ⟨(hge e).1 he, by rw [hd]; exact beq_self_eq_true _⟩)
  · intro x hx _
    obtain ⟨i, hi, hid, u, v, hir⟩ := mem_inserted.1 (hX x hx).1
    exact ⟨_, (hge _).2 (own_edge_mem hi hir), by rw [hid]⟩
  · intro e' he'
    rcases (hedges e').1 he' with hk' | ⟨p, hp, rfl⟩
    · obtain ⟨he, h1, h2⟩ := (hkeep e').1 hk'
      exact ⟨h1, h2, .edge he, e', he, rfl, rfl, compact_dead_keep hdead hk he h1 h2⟩
    · obtain ⟨hp2, hd, hc, h1, -, h3, hr⟩ := pseudo_facts (mem_merge hp)
      exact ⟨h1, hd ▸ h3, hr, p.2, hp2, hd.symm, hc.symm, compact_dead_pseudo hdead hk hp⟩
  · intro h' hh h1 h2
    exact ⟨(hedges h').2 (.inl ((hkeep h').2 ⟨hh, h1, h2⟩)), compact_dead_keep hdead hk hh h1 h2⟩
  · intro a hh ht ha hs hd
    cases ht with
    | last _ => rw [ha] at hs; cases hs
    | @step e _ he hx ht' =>
      let R := closeX g X (g.edges.length + 1) [e.dst]
      have hcl : ∀ e ∈ g.edges, e.src ∈ R → inX X e.dst = true → e.dst ∈ R := by
        refine closeX_closed _ X (e.dst :: g.edges.map (·.dst))
          (fun e he => List.mem_cons_of_mem _ (List.mem_map_of_mem he)) _ _ ?_
        simp only [List.filter_cons, List.contains_cons, List.contains_nil, beq_self_eq_true,
          Bool.true_or, Bool.not_true]
        exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_map ..)))
      have hsrc : hh.src ∈ R := ht'.closure R hcl (closeX_sup _ X _ _ _ (List.mem_singleton_self _))
      have hpa : (⟨e.src, hh.dst, hh.creator⟩, hh) ∈ pseudoAll g X :=
        mem_pseudoAll.2 ⟨e, he, ha, hx, hh.src, hsrc, hh, ht'.mem, rfl, hd, rfl⟩
      obtain ⟨q, hq, hqs, hqd, hqdd⟩ := merge_cover g _ [] _ hpa
      rw [← mergePseudo_eq] at hq
      obtain ⟨hq2, hd', hc', -, hq2s, -, -⟩ := pseudo_facts (mem_merge hq)
      exact ⟨q.1, (hedges _).2 (.inr ⟨q, hq, rfl⟩), hqs, hqd, (compact_dead_pseudo hdead hk hq).trans hqdd,
        q.2, hq2, hq2s, hd'.symm.trans hqd, hc'.symm⟩
  · intro hh he hs hd
    obtain ⟨y, hy, hyX⟩ := inX_true hs
    obtain ⟨a, ha, ht⟩ := reachX h y (hX y hyX).1 hyX
    exact ⟨a, ha, (ht.mono fun e h => (hge e).2 h).tail he hy⟩
  · intro k hk'
    simp only [G.compact, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hk'
    rcases hk' with ⟨-, hc⟩ | ⟨p, hp, k', -, rfl⟩
    · exact (hedges _).2 (.inl (List.contains_iff_mem.1 hc))
    · exact (hedges _).2 (.inr ⟨p, hp, rfl⟩)


theorem compact_sim {ops : List Op} {X : List OpId} (h : Hist ops) (hX : ∀ x ∈ X, Dead ops x) :
    Sim X (canon ops) (G.compact X (canon ops)) :=
  compact_sim_of h hX (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
end Incr

open Incr

/-- Compacting dead lines leaves the denotation unchanged. -/
theorem compact_denotes_iff : CompactDenotesIff := fun _ _ d h hX =>
  sim_denotes_iff (compact_sim h hX) d

/-- `graggle_iff_spec` for a compacted head. -/
theorem compact_iff_spec : CompactIffSpec := fun _ _ d h hX =>
  (compact_denotes_iff _ _ d h hX).trans
    ((denotes_iff (G.Equiv.refl _) d).trans (graggle_iff_spec h d))

namespace Incr

/-! ## Histories -/

open Proof

theorem hist_snoc_inv : ∀ {l : List Op}, Hist l → ∀ {A : List Op} {o : Op}, l = A ++ [o] →
    Hist A ∧ o.id ∉ A.map (·.id) ∧ (∀ i ∈ o.past, i ∈ A.map (·.id)) ∧
    (∀ p ∈ A, p.id ∈ o.past → ∀ i ∈ p.past, i ∈ o.past) ∧
    ∃ d, SpecDenotes (A.filter (fun p => o.past.contains p.id)) d ∧ ValidOn o d := by
  intro l h
  induction h with
  | nil => intro A o he; exact absurd he.symm (by simp)
  | @snoc ops o' d h₀ hfresh hpast hcl hs hv _ =>
    intro A o he
    obtain ⟨rfl, ho⟩ := List.append_inj' he rfl
    obtain rfl : o' = o := List.singleton_inj.1 ho
    exact ⟨h₀, hfresh, hpast, hcl, d, hs, hv⟩

theorem hist_prefix {A : List Op} : ∀ {B : List Op}, Hist (A ++ B) → Hist A := by
  intro B
  obtain ⟨r, rfl⟩ : ∃ r, B = r.reverse := ⟨B.reverse, by simp⟩
  induction r with
  | nil => simp
  | cons b r ih =>
    intro h
    exact ih (hist_snoc_inv (o := b) h (by simp)).1

/-- An op never names a line deleted by an op it saw. -/
theorem names_not {A : List Op} {o q : Op} {y : OpId} (h : Hist (A ++ [o])) (hq : q ∈ A)
    (hqr : q.raw = .del y) (hqp : q.id ∈ o.past) :
    (∀ u v, o.raw = .ins u v → u ≠ .atom y ∧ v ≠ .atom y) ∧ (∀ z, o.raw = .del z → z ≠ y) := by
  obtain ⟨-, -, -, -, d, hs, hv⟩ := hist_snoc_inv h rfl
  have hyd : y ∉ d := fun hy => by
    have := (((Sound.exec_sound_parts hs.2.1).2.1 y).1 hy).2 q
      (List.mem_filter.2 ⟨hq, List.contains_iff_mem.2 hqp⟩)
    exact this hqr
  unfold ValidOn at hv
  refine ⟨fun u v hr => ?_, fun z hr => ?_⟩
  · rw [hr] at hv
    obtain ⟨i, hu, hv'⟩ := hv
    exact ⟨fun he => hyd (mem_of_full (he ▸ List.mem_of_getElem? hu)),
      fun he => hyd (mem_of_full (he ▸ List.mem_of_getElem? hv'))⟩
  · rw [hr] at hv
    exact fun he => hyd (he ▸ hv)

theorem mem_split_op {l : List Op} {o : Op} (h : o ∈ l) : ∃ pre post, l = pre ++ o :: post :=
  List.append_of_mem h

theorem dead_append_left {A B : List Op} {e : Edge} (h : e.dead A = true) : e.dead (A ++ B) = true := by
  unfold Edge.dead at h ⊢
  split
  · rename_i x hx
    rw [hx] at h
    simp only [List.any_append, h, Bool.true_or]
  · rename_i hx
    split at h
    · rename_i y hy; exact absurd hy (hx y)
    · exact h

end Incr

open Incr Proof

/-- Lines behind the horizon stay dead. -/
theorem compact_still_dead : CompactStillDead := by
  intro ops more X h hX x hx
  obtain ⟨⟨hins, hdead⟩, q, hq, hqr, hqp⟩ := hX x hx
  have hnd := (hist_basic h).1
  refine ⟨by rw [inserted_append]; exact List.mem_append_left _ hins, fun e he => ?_⟩
  obtain ⟨he, hd⟩ := List.mem_filter.1 he
  have hd : e.dst = .atom x := beq_iff_eq.1 hd
  obtain ⟨hc, u, v, hr, hshape⟩ := mem_edges' he
  rcases List.mem_append.1 hc with hc | hc
  · have he' : e ∈ edges ops := by
      rcases hshape with hs | hs
      · rw [hs]; exact own_edge_mem hc hr
      · have hv : v = .atom x := by rw [hs] at hd; exact hd
        rw [hs, hv]; exact down_edge_mem hc (hv ▸ hr)
    exact dead_append_left (hdead e (List.mem_filter.2 ⟨he', beq_iff_eq.2 hd⟩))
  · exfalso
    obtain ⟨pre, post, hsplit⟩ := mem_split_op hc
    have hH : Hist ((ops ++ pre) ++ [e.creator]) := by
      apply hist_prefix (B := post)
      rw [hsplit] at h; simpa using h
    have hnn := names_not hH (List.mem_append_left _ hq) hqr (hqp _ hc)
    rcases hshape with hs | hs
    · -- `e.creator` inserts `x`, but `x` was inserted in `ops`
      have hid : e.creator.id = x := by rw [hs] at hd; exact Anchor.atom.inj hd
      obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 hins
      rw [List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hc) (hpid.trans hid.symm)
    · have hv : v = .atom x := by rw [hs] at hd; exact hd
      exact (hnn.1 u v hr).2 hv

namespace Incr

/-! ## Applying later ops to both sides -/

theorem reach_mono {g g₁ : G} (hm : ∀ e ∈ g.edges, e ∈ g₁.edges) {a b : Anchor} (r : g.Reach a b) :
    g₁.Reach a b := by
  induction r with
  | edge he => exact .edge (hm _ he)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem reach_src {g : G} {a b : Anchor} (r : g.Reach a b) : ∃ e ∈ g.edges, e.src = a := by
  induction r with
  | edge he => exact ⟨_, he, rfl⟩
  | trans _ _ ih₁ _ => exact ih₁

theorem has_mono {g g₁ : G} (hm : ∀ x ∈ g.verts, x ∈ g₁.verts) {a : Anchor} (h : g.has a = true) :
    g₁.has a = true := by
  cases a with
  | atom y => exact List.contains_iff_mem.2 (hm _ (List.contains_iff_mem.1 h))
  | _ => rfl

section Step

variable {X : List OpId} {g g' : G}

/-- The ends of `g'`'s edges are vertices of `g`. -/
theorem Sim.eV' (S : Sim X g g') : ∀ e ∈ g'.edges, g.has e.src = true ∧ g.has e.dst = true := by
  intro e he
  obtain ⟨-, -, r, h, hh, hd, -⟩ := S.sound e he
  obtain ⟨e₀, he₀, hs⟩ := reach_src r
  exact ⟨hs ▸ (S.eV e₀ he₀).1, hd ▸ (S.eV h hh).2⟩

theorem not_edge_of_fresh {g : G} {es : List Edge} (hv : ∀ e ∈ es, g.has e.src = true ∧ g.has e.dst = true)
    {i : OpId} (hi : g.verts.contains i = false) {e : Edge} (he : e.src = .atom i ∨ e.dst = .atom i) : e ∉ es := by
  intro hm
  have := hv e hm
  rcases he with he | he
  · rw [he] at this
    have h2 : g.verts.contains i = true := this.1
    rw [h2] at hi; cases hi
  · rw [he] at this
    have h2 : g.verts.contains i = true := this.2
    rw [h2] at hi; cases hi

theorem apply_ins_inv {o : Op} {g g₁ : G} {u v : Anchor} (hr : o.raw = .ins u v) (h : apply o g = some g₁) :
    g.verts.contains o.id = false ∧ g.has u = true ∧ g.has v = true ∧
      g₁ = ⟨g.verts ++ [o.id], g.edges ++ [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩], g.kills⟩ := by
  unfold apply at h; rw [hr] at h; dsimp only at h
  by_cases hc : (!g.verts.contains o.id && g.has u && g.has v) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2, (Option.some.inj h).symm⟩
  · rw [if_neg hc] at h; cases h

theorem apply_del_inv {o : Op} {g g₁ : G} {x : OpId} (hr : o.raw = .del x) (h : apply o g = some g₁) :
    g.verts.contains x = true ∧
      g₁ = ⟨g.verts, g.edges, g.kills ++ (g.edges.filter fun e => e.dst == .atom x && hb e.creator o).map (·, o.id)⟩ := by
  unfold apply at h; rw [hr] at h; dsimp only at h
  by_cases hc : g.verts.contains x = true
  · rw [if_pos hc] at h
    exact ⟨hc, (Option.some.inj h).symm⟩
  · rw [if_neg hc] at h; cases h

theorem sim_ins (S : Sim X g g') {o : Op} {u v : Anchor} (hr : o.raw = .ins u v) (hu : inX X u = false)
    (hv : inX X v = false) (hid : o.id ∉ X) {g₁ : G} (ha : apply o g = some g₁) :
    ∃ g₁', apply o g' = some g₁' ∧ Sim X g₁ g₁' := by
  obtain ⟨hfresh, hgu, hgv, rfl⟩ := apply_ins_inv hr ha
  · 
    have hni : o.id ∉ g.verts := fun h => by rw [List.contains_iff_mem.2 h] at hfresh; cases hfresh
    have hfresh' : g'.verts.contains o.id = false := by
      cases hc : g'.verts.contains o.id
      · rfl
      · exact absurd ((S.verts _).1 (List.contains_iff_mem.1 hc)).1 hni
    have has' : ∀ a, inX X a = false → g.has a = true → g'.has a = true := by
      intro a hx hg
      cases a with
      | atom y =>
        refine List.contains_iff_mem.2 ((S.verts y).2 ⟨List.contains_iff_mem.1 hg, fun hy => ?_⟩)
        rw [inX_atom.2 hy] at hx; cases hx
      | _ => rfl
    refine ⟨⟨g'.verts ++ [o.id], g'.edges ++ [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩], g'.kills⟩, ?_, ?_⟩
    · unfold apply; rw [hr]; dsimp only
      rw [if_pos (by rw [hfresh', has' u hu hgu, has' v hv hgv]; rfl)]
    let e₁ : Edge := ⟨u, .atom o.id, o⟩
    let e₂ : Edge := ⟨.atom o.id, v, o⟩
    have hidx : inX X (.atom o.id) = false := inX_false_of hid
    have hnew : ∀ e, e = e₁ ∨ e = e₂ → e ∉ g.edges ∧ e ∉ g'.edges := by
      intro e he
      have hh : e.src = .atom o.id ∨ e.dst = .atom o.id := by rcases he with rfl | rfl <;> simp [e₁, e₂]
      exact ⟨not_edge_of_fresh S.eV hfresh hh, not_edge_of_fresh S.eV' hfresh hh⟩
    have hdn : ∀ e, e = e₁ ∨ e = e₂ → g.dead e = false ∧ g'.dead e = false := by
      intro e he
      obtain ⟨h1, h2⟩ := hnew e he
      constructor
      · cases hd : g.dead e
        · rfl
        · obtain ⟨k, hk, rfl⟩ := dead_iff_mem.1 hd; exact absurd (S.kE k hk) h1
      · cases hd : g'.dead e
        · rfl
        · obtain ⟨k, hk, rfl⟩ := dead_iff_mem.1 hd; exact absurd (S.kE' k hk) h2
    have hm : ∀ e ∈ g.edges, e ∈ g.edges ++ [e₁, e₂] := fun e he => List.mem_append_left _ he
    have hmem : ∀ {es : List Edge} {e : Edge}, e ∈ es ++ [e₁, e₂] ↔ e ∈ es ∨ e = e₁ ∨ e = e₂ := by
      intro es e; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [List.mem_append, List.mem_singleton]
      rw [S.verts x]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨.inl h1, h2⟩
        · exact ⟨.inr rfl, hid⟩
      · rintro ⟨h1 | rfl, h2⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr rfl
    · intro x hx e he hd
      rcases hmem.1 he with he | rfl | rfl
      · exact S.xdead x hx e he hd
      · exact absurd (Anchor.atom.inj hd ▸ hx) hid
      · rw [show v = .atom x from hd, inX_atom.2 hx] at hv; cases hv
    · intro x hx hv'
      rcases List.mem_append.1 hv' with hv' | hv'
      · obtain ⟨e, he, hd⟩ := S.xin x hx hv'
        exact ⟨e, hm e he, hd⟩
      · exact absurd (List.mem_singleton.1 hv' ▸ hx) hid
    · intro e' he'
      rcases hmem.1 he' with he' | rfl | rfl
      · obtain ⟨h1, h2, r, h, hh, hd, hc, hdd⟩ := S.sound e' he'
        exact ⟨h1, h2, reach_mono hm r, h, hm h hh, hd, hc, hdd⟩
      · exact ⟨hu, hidx, .edge (hmem.2 (.inr (.inl rfl))), _, hmem.2 (.inr (.inl rfl)), rfl, rfl,
          (hdn _ (.inl rfl)).2.trans (hdn _ (.inl rfl)).1.symm⟩
      · exact ⟨hidx, hv, .edge (hmem.2 (.inr (.inr rfl))), _, hmem.2 (.inr (.inr rfl)), rfl, rfl,
          (hdn _ (.inr rfl)).2.trans (hdn _ (.inr rfl)).1.symm⟩
    · intro h hh h1 h2
      rcases hmem.1 hh with hh | rfl | rfl
      · obtain ⟨hk, hkd⟩ := S.keep h hh h1 h2
        exact ⟨hmem.2 (.inl hk), hkd⟩
      · exact ⟨hmem.2 (.inr (.inl rfl)), (hdn _ (.inl rfl)).2.trans (hdn _ (.inl rfl)).1.symm⟩
      · exact ⟨hmem.2 (.inr (.inr rfl)), (hdn _ (.inr rfl)).2.trans (hdn _ (.inr rfl)).1.symm⟩
    · intro a h ht ha hs hd
      have hold : ∀ e ∈ g.edges ++ [e₁, e₂], inX X e.src = true → e ∈ g.edges := by
        intro e he hx
        rcases hmem.1 he with he | rfl | rfl
        · exact he
        · rw [hu] at hx; cases hx
        · rw [hidx] at hx; cases hx
      have ht' : XTail g X a h := ht.restrict (fun e he hx => by
          rcases hmem.1 he with he | rfl | rfl
          · exact he
          · rw [hidx] at hx; cases hx
          · rw [hv] at hx; cases hx) (hold h ht.mem hs)
      obtain ⟨e', he', hes, hed, hdd, h', hh', hs', hd', hc'⟩ := S.pseudo a h ht' ha hs hd
      exact ⟨e', hmem.2 (.inl he'), hes, hed, hdd, h', hm _ hh', hs', hd', hc'⟩
    · intro h hh hs hd
      have hh' : h ∈ g.edges := by
        rcases hmem.1 hh with hh | rfl | rfl
        · exact hh
        · rw [hu] at hs; cases hs
        · rw [hidx] at hs; cases hs
      obtain ⟨a, ha, ht⟩ := S.back h hh' hs hd
      exact ⟨a, ha, ht.mono hm⟩
    · exact fun k hk => hm _ (S.kE k hk)
    · exact fun k hk => hmem.2 (.inl (S.kE' k hk))
    · have hvm : ∀ x ∈ g.verts, x ∈ g.verts ++ [o.id] := fun x hx => List.mem_append_left _ hx
      have hoid : (⟨g.verts ++ [o.id], g.edges ++ [e₁, e₂], g.kills⟩ : G).has (.atom o.id) = true :=
        List.contains_iff_mem.2 (List.mem_append_right _ (List.mem_singleton_self _))
      intro e he
      rcases hmem.1 he with he | rfl | rfl
      · exact ⟨has_mono hvm (S.eV e he).1, has_mono hvm (S.eV e he).2⟩
      · exact ⟨has_mono hvm hgu, hoid⟩
      · exact ⟨hoid, has_mono hvm hgv⟩

theorem dead_kills_append {V : List OpId} {E : List Edge} {K : List (Edge × OpId)} {P : Edge → Bool} {i : OpId}
    {e : Edge} : (⟨V, E, K ++ (E.filter P).map (·, i)⟩ : G).dead e = true ↔
      (⟨V, E, K⟩ : G).dead e = true ∨ (e ∈ E ∧ P e = true) := by
  rw [dead_iff_mem, dead_iff_mem]
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨k, hk | ⟨e', ⟨he', hp⟩, rfl⟩, hke⟩
    · exact .inl ⟨k, hk, hke⟩
    · exact .inr ⟨hke ▸ he', hke ▸ hp⟩
  · rintro (⟨k, hk, hke⟩ | ⟨he, hp⟩)
    · exact ⟨k, .inl hk, hke⟩
    · exact ⟨(e, i), .inr ⟨e, ⟨he, hp⟩, rfl⟩, rfl⟩

theorem XTail.withKills {X : List OpId} {g : G} {K : List (Edge × OpId)} {a : Anchor} {h : Edge}
    (ht : XTail g X a h) : XTail ⟨g.verts, g.edges, K⟩ X a h :=
  XTail.mono (g := g) (g₁ := ⟨g.verts, g.edges, K⟩) (fun _ h => h) ht

theorem XTail.ofKills {X : List OpId} {g : G} {K : List (Edge × OpId)} {a : Anchor} {h : Edge}
    (ht : XTail ⟨g.verts, g.edges, K⟩ X a h) : XTail g X a h :=
  XTail.mono (g := ⟨g.verts, g.edges, K⟩) (g₁ := g) (fun _ h => h) ht

theorem reach_withKills {g : G} {K : List (Edge × OpId)} {a b : Anchor} (r : g.Reach a b) :
    G.Reach ⟨g.verts, g.edges, K⟩ a b :=
  reach_mono (g := g) (g₁ := ⟨g.verts, g.edges, K⟩) (fun _ h => h) r

theorem sim_del (S : Sim X g g') {o : Op} {x : OpId} (hr : o.raw = .del x) (hx : x ∉ X)
    (hsaw : ∀ h ∈ g.edges, h.dst = .atom x → inX X h.src = true → hb h.creator o = true)
    {g₁ : G} (ha : apply o g = some g₁) : ∃ g₁', apply o g' = some g₁' ∧ Sim X g₁ g₁' := by
  obtain ⟨hc, rfl⟩ := apply_del_inv hr ha
  · have hc' : g'.verts.contains x = true :=
      List.contains_iff_mem.2 ((S.verts x).2 ⟨List.contains_iff_mem.1 hc, hx⟩)
    refine ⟨⟨g'.verts, g'.edges, g'.kills ++ (g'.edges.filter fun e => e.dst == .atom x && hb e.creator o).map (·, o.id)⟩,
      by unfold apply; rw [hr]; dsimp only; rw [if_pos hc'], ?_⟩
    let P : Edge → Bool := fun e => e.dst == .atom x && hb e.creator o
    have hd₁ : ∀ e, (⟨g.verts, g.edges, g.kills ++ (g.edges.filter P).map (·, o.id)⟩ : G).dead e = true ↔
        g.dead e = true ∨ (e ∈ g.edges ∧ P e = true) := fun e => dead_kills_append
    have hd₂ : ∀ e, (⟨g'.verts, g'.edges, g'.kills ++ (g'.edges.filter P).map (·, o.id)⟩ : G).dead e = true ↔
        g'.dead e = true ∨ (e ∈ g'.edges ∧ P e = true) := fun e => dead_kills_append
    refine ⟨S.verts, ?_, S.xin, ?_, ?_, ?_,
      fun h hh hs hd => (S.back h hh hs hd).imp fun a ⟨ha, ht⟩ => ⟨ha, ht.withKills⟩, ?_, ?_, S.eV⟩
    · intro y hy e he hd
      exact (hd₁ e).2 (.inl (S.xdead y hy e he hd))
    · intro e' he'
      obtain ⟨h1, h2, r, h, hh, hd, hc, hdd⟩ := S.sound e' he'
      refine ⟨h1, h2, reach_withKills r, h, hh, hd, hc, Bool.eq_iff_iff.2 ?_⟩
      rw [hd₁, hd₂, hdd]
      have : P e' = P h := by simp only [P, hd, hc]
      rw [this]
      exact or_congr_right ⟨fun ⟨_, hp⟩ => ⟨hh, hp⟩, fun ⟨_, hp⟩ => ⟨he', hp⟩⟩
    · intro h hh h1 h2
      obtain ⟨hk, hkd⟩ := S.keep h hh h1 h2
      refine ⟨hk, Bool.eq_iff_iff.2 ?_⟩
      rw [hd₁, hd₂, hkd]
      exact or_congr_right ⟨fun ⟨_, hp⟩ => ⟨hh, hp⟩, fun ⟨_, hp⟩ => ⟨hk, hp⟩⟩
    · intro a h ht ha' hs hd
      have ht : XTail g X a h := ht.ofKills
      obtain ⟨e', he', hes, hed, hdd, h', hh', hs', hd', hc'⟩ := S.pseudo a h ht ha' hs hd
      refine ⟨e', he', hes, hed, Bool.eq_iff_iff.2 ?_, h', hh', hs', hd', hc'⟩
      rw [hd₁, hd₂, hdd]
      by_cases hdx : h.dst = .atom x
      · have p1 : P h = true := by simp [P, hdx, hsaw h ht.mem hdx hs]
        have p2 : P e' = true := by
          have := hsaw h' hh' (hd'.trans hdx) hs'
          rw [hc'] at this
          simp [P, hed, hdx, this]
        exact ⟨fun _ => .inr ⟨ht.mem, p1⟩, fun _ => .inr ⟨he', p2⟩⟩
      · have p1 : P h = false := by simp [P, hdx]
        have p2 : P e' = false := by simp [P, hed, hdx]
        simp [p1, p2]
    · intro k hk
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hk
      rcases hk with hk | ⟨e, ⟨he, -⟩, rfl⟩
      · exact S.kE k hk
      · exact he
    · intro k hk
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hk
      rcases hk with hk | ⟨e, ⟨he, -⟩, rfl⟩
      · exact S.kE' k hk
      · exact he

end Step

/-! ## Folding later ops -/

open Proof in
theorem sim_fold {ops : List Op} {X : List OpId} (hX : ∀ x ∈ X, x ∈ inserted ops) :
    ∀ (more pre : List Op) (g' : G), Hist (ops ++ pre ++ more) →
      (∀ x ∈ X, ∃ q ∈ ops, q.raw = .del x ∧ ∀ o ∈ more, q.id ∈ o.past) →
      Sim X (canon (ops ++ pre)) g' →
      ∃ g, g'.applyAll more = some g ∧ Sim X (canon (ops ++ pre ++ more)) g
  | [], pre, g', _, _, S => ⟨g', rfl, by simpa using S⟩
  | o :: more, pre, g', h, hbeh, S => by
    have hA : Hist ((ops ++ pre) ++ [o]) := hist_prefix (B := more) (by simpa using h)
    obtain ⟨hA0, hfresh, -, hcl, -⟩ := hist_snoc_inv hA rfl
    have hoo : o.id ∉ o.past := (hist_basic hA).2.2.2 o (List.mem_append_right _ (List.mem_singleton_self _))
    have ho : o ∈ (ops ++ pre) ++ [o] := List.mem_append_right _ (List.mem_singleton_self _)
    have happ : apply o (canon (ops ++ pre)) = some (canon (ops ++ pre ++ [o])) := by
      refine apply_canon hfresh (fun q hq hq' => hfresh ((hist_basic hA0).2.1 q hq _ hq')) ?_ ?_
      · intro u v hr y hy
        obtain ⟨hp, hi⟩ := ins_saw_ctx hA o ho u v hr y hy
        rw [inserted_append, inserted_ins hr] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact hi
        · rw [List.mem_singleton.1 hi] at hp; exact absurd hp hoo
      · intro x hr
        obtain ⟨-, hi⟩ := del_saw_ins hA o ho x hr
        rw [inserted_append, inserted_del hr, List.append_nil] at hi
        exact hi
    have hbo : ∀ x ∈ X, ∃ q ∈ ops ++ pre, q.raw = .del x ∧ q.id ∈ o.past := fun x hx => by
      obtain ⟨q, hq, hqr, hqp⟩ := hbeh x hx
      exact ⟨q, List.mem_append_left _ hq, hqr, hqp o (List.mem_cons_self ..)⟩
    obtain ⟨g₁', ha', S'⟩ : ∃ g₁', apply o g' = some g₁' ∧ Sim X (canon (ops ++ pre ++ [o])) g₁' := by
      cases hr : o.raw with
      | ins u v =>
        have hnx : ∀ a, (a = u ∨ a = v) → inX X a = false := by
          intro a ha
          cases hc : inX X a
          · rfl
          · obtain ⟨y, rfl, hy⟩ := inX_true hc
            obtain ⟨q, hq, hqr, hqp⟩ := hbo y hy
            have := (names_not hA hq hqr hqp).1 u v hr
            rcases ha with ha | ha
            · exact absurd ha.symm this.1
            · exact absurd ha.symm this.2
        have hid : o.id ∉ X := fun hx => by
          obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 (hX o.id hx)
          exact hfresh (hpid ▸ List.mem_map_of_mem (List.mem_append_left _ hp))
        exact sim_ins S hr (hnx u (.inl rfl)) (hnx v (.inr rfl)) hid happ
      | del z =>
        have hz : z ∉ X := fun hzX => by
          obtain ⟨q, hq, hqr, hqp⟩ := hbo z hzX
          exact (names_not hA hq hqr hqp).2 z hr rfl
        refine sim_del S hr hz ?_ happ
        intro h hh hd hs
        obtain ⟨-, u, v, -, hshape⟩ := mem_edges' hh
        simp only [hb, List.contains_iff_mem]
        rcases hshape with he | he
        · have : h.creator.id = z := by rw [he] at hd; exact Anchor.atom.inj hd
          rw [this]; exact (del_saw_ins hA o ho z hr).1
        · have hsrc : h.src = .atom h.creator.id := by rw [he]
          obtain ⟨y, hy, hyX⟩ := inX_true hs
          rw [hsrc] at hy
          have hy : h.creator.id = y := Anchor.atom.inj hy
          obtain ⟨q, hq, hqr, hqp⟩ := hbo y hyX
          have hyq : y ∈ q.past := (del_saw_ins hA q (List.mem_append_left _ hq) y hqr).1
          rw [hy]; exact hcl q hq hqp y hyq
    obtain ⟨g, hg, Sg⟩ := sim_fold hX more (pre ++ [o]) g₁' (by simpa using h)
      (fun x hx => (hbeh x hx).imp fun q ⟨hq, hqr, hqp⟩ => ⟨hq, hqr, fun o' ho' => hqp o' (List.mem_cons_of_mem _ ho')⟩)
      (by simpa using S')
    refine ⟨g, ?_, by simpa using Sg⟩
    show (o :: more).foldlM _ g' = _
    rw [List.foldlM_cons, ha']
    exact hg

end Incr

open Incr

/-- `graggle_iff_spec` for a compacted head that keeps evolving. -/
theorem compact_fold_iff : CompactFoldIff := by
  intro ops more X d h hX
  have h0 : Hist ops := hist_prefix h
  have S0 := compact_sim h0 (fun x hx => (hX x hx).1)
  obtain ⟨g, hg, Sg⟩ := sim_fold (ops := ops) (X := X) (fun x hx => (hX x hx).1.1) more [] _
    (by simpa using h) (fun x hx => (hX x hx).2) (by simpa using S0)
  refine ⟨g, hg, ?_⟩
  have Sg' : Sim X (canon (ops ++ more)) g := by simpa using Sg
  exact (sim_denotes_iff Sg' d).trans ((denotes_iff (G.Equiv.refl _) d).trans (graggle_iff_spec h d))

namespace Incr

/-! ## Without a history, compaction can change the denotation

`cexOps` is not a history: lines 10 and 11 are each inserted after the other
(a cycle of tombstones that nothing outside it enters), 12 is inserted after
10 and 13 before 12, and 14 deletes 12 having seen 13 but not 12's insert. The
uncompacted graph has a zombie (12); compacting the tombstones 10 and 11 drops
12's only live incoming edge, and the compacted graph denotes `[13]`. So the
`Hist` hypothesis of `CompactDenotesIff` is needed (`back` of `Sim` fails). -/

section Cex

open Anchor

def cexOps : List Op :=
  [⟨10, .ins (atom 11) stop, []⟩, ⟨11, .ins (atom 10) stop, []⟩,
   ⟨12, .ins (atom 10) stop, []⟩, ⟨13, .ins start (atom 12), []⟩,
   ⟨14, .del 12, [13]⟩, ⟨15, .del 10, [10]⟩, ⟨16, .del 11, [11]⟩]

private def cexOp13 : Op := ⟨13, .ins start (atom 12), []⟩
private def cexOp12 : Op := ⟨12, .ins (atom 10) stop, []⟩

private def cexC : G :=
  ⟨[12, 13], [⟨atom 12, stop, cexOp12⟩, ⟨start, atom 13, cexOp13⟩, ⟨atom 13, atom 12, cexOp13⟩],
   [(⟨atom 13, atom 12, cexOp13⟩, 14)]⟩

private theorem cex_compact : G.compact [10, 11] (canon cexOps) = cexC := by decide

private theorem cexC_no_start {a b : Anchor} (r : cexC.Reach a b) : b ≠ .start := by
  induction r with
  | @edge e he =>
    simp only [cexC, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp
  | trans _ _ _ ih₂ => exact ih₂

private theorem cexC_to13 {a b : Anchor} (r : cexC.Reach a b) : b = .atom 13 → a = .start := by
  induction r with
  | @edge e he =>
    simp only [cexC, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp
  | trans r₁ _ _ ih₂ => intro hb; exact absurd (ih₂ hb) (cexC_no_start r₁)

private theorem cexC_alive (x : OpId) : cexC.alive x = true ↔ x = 13 := by
  by_cases h12 : x = 12
  · subst h12; decide
  · by_cases h13 : x = 13
    · subst h13; decide
    · have : cexC.verts.contains x = false := by
        simp only [cexC, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
          beq_eq_false_iff_ne, ne_eq]
        exact ⟨h12, h13⟩
      simp only [G.alive, this, Bool.false_and, h13]
      decide

/-- **`Hist` is needed**: tombstones with no entry from outside compact to a
graph that denotes a document, while the uncompacted graph has a zombie. -/
theorem compact_needs_hist :
    (∀ x ∈ [10, 11], Dead cexOps x) ∧ (G.compact [10, 11] (canon cexOps)).Denotes [13] ∧
      ∀ d, ¬ (canon cexOps).Denotes d := by
  refine ⟨?_, ?_, fun d hd => ?_⟩
  · intro x hx
    have h : ∀ x ∈ [10, 11], x ∈ inserted cexOps ∧ (incoming cexOps x).all (·.dead cexOps) = true := by
      decide
    obtain ⟨h1, h2⟩ := h x hx
    exact ⟨h1, fun e he => List.all_eq_true.1 h2 e he⟩
  · rw [cex_compact]
    refine ⟨by decide, fun x => ?_, by decide, by simp, fun x hx r => ?_⟩
    · rw [cexC_alive]; simp
    · rw [(cexC_alive x).1 hx] at r
      exact absurd (cexC_to13 r rfl) (by simp)
  · have : (canon cexOps).zombie = true := by decide
    rw [hd.1] at this; cases this

end Cex

end Incr

end Mochi.Lines
