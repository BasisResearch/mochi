import Mochi.Impl.LinesSnap

/-!
# Flattening a line snapshot, verified

`flatten` computes the document a snapshot denotes, or `none` on a conflict.
It is a checker around an untrusted candidate:

1. reject zombies (deletion conflicts);
2. compute a candidate order of all lines: run the ops in the snapshot's own
   order on the tombstone state, placing each insert right after its
   up-context (`placeRun`, the serial semantics with one fixed placement);
3. check the order is a *ranking*: every edge goes forward in it, so
   reachability goes forward too and no live line reaches itself;
4. the document is the live lines in that order; check each consecutive
   pair is connected, by a search through the lines strictly between them
   (`segReach`), which gives the whole order by transitivity.

`flatten_sound` needs nothing: whatever `flatten` returns is what the
snapshot's `G` denotes. `flatten_complete` needs the ops to form a
well-formed history (as `lines_head` does), where the serial run is a
ranking. With `LSnap.denotes_iff` and `denotes_iff_spec`, `flatten` returns
exactly the serial specification's document (`flatten_spec`).

Cost: quadratic in the snapshot (lists, no hashing).
-/

namespace Mochi.Impl.LinesS

open Mochi.Lines Mochi.Lines.Incr

/-- One serial step with a fixed placement: right after the up-context. -/
def place (o : Op) (s : State) : Option State :=
  match o.raw with
  | .ins u v =>
    if s.ids.contains o.id then none else
    match s.full.idxOf? u, s.full.idxOf? v with
    | some i, some j => if i < j then some (insertAt (o.id, true) i s) else none
    | _, _ => none
  | .del x => if s.ids.contains x then some (s.map fun p => (p.1, p.2 && p.1 != x)) else none

def placeRun (l : List Op) (s : State) : Option State := l.foldlM (fun s o => place o s) s

/-- `b` is reachable from `a` through vertices strictly between them in `full`. -/
def segReach (g : G) (full : List Anchor) (a b : Anchor) : Bool :=
  let seg := ((full.dropWhile (· != a)).drop 1).takeWhile (· != b)
  let into (v : Anchor) (R : List Anchor) := (g.edges.filter (·.dst == v)).any fun e => R.contains e.src
  let R := seg.foldl (fun R v => if into v R then R ++ [v] else R) [a]
  into b R

/-- Every consecutive pair is related. -/
def chainOK {α} (r : α → α → Bool) : List α → Bool
  | a :: b :: l => r a b && chainOK r (b :: l)
  | _ => true

/-- The ranking check: every edge goes forward in `full`. -/
def ranked (g : G) (full : List Anchor) : Bool :=
  full.Nodup && g.edges.all fun e =>
    full.contains e.src && full.contains e.dst && full.idxOf e.src < full.idxOf e.dst

def flatten (s : LSnap) : Option Doc :=
  if s.g.zombie then none else
  match placeRun s.ops [] with
  | none => none
  | some st =>
    let d := st.ids.filter s.g.alive
    if ranked s.g st.full && s.g.verts.all (st.ids.contains ·) &&
        chainOK (fun a b => segReach s.g st.full (.atom a) (.atom b)) d
    then some d else none

/-! ## The fixed placement -/

section Place
open Mochi.Lines.Proof

theorem placeRun_cons (o : Op) (l : List Op) (s : State) :
    placeRun (o :: l) s = (place o s).bind (placeRun l) := by
  unfold placeRun
  rw [List.foldlM_cons]
  rfl

theorem placeRun_snoc (l : List Op) (o : Op) (s : State) :
    placeRun (l ++ [o]) s = (placeRun l s).bind (place o) := by
  unfold placeRun
  rw [List.foldlM_append]
  cases l.foldlM (fun s o => place o s) s <;> simp

theorem place_step {o : Op} {s t : State} (h : place o s = some t) : t ∈ step o s := by
  unfold place at h
  unfold step
  cases hr : o.raw with
  | ins u v =>
    rw [hr] at h
    simp only at h ⊢
    by_cases hc : s.ids.contains o.id = true
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h ⊢
      cases hi : s.full.idxOf? u with
      | none => simp only [hi] at h; cases h
      | some i =>
        cases hj : s.full.idxOf? v with
        | none => simp only [hi, hj] at h; cases h
        | some j =>
          simp only [hi, hj] at h ⊢
          by_cases hlt : i < j
          · rw [if_pos hlt] at h ⊢
            cases h
            exact List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩
          · rw [if_neg hlt] at h; cases h
  | del x =>
    rw [hr] at h
    simp only at h ⊢
    by_cases hc : s.ids.contains x = true
    · rw [if_pos hc] at h ⊢; cases h; exact List.mem_singleton_self _
    · rw [if_neg hc] at h; cases h

/-- The fixed placement is one of the serial semantics' runs. -/
theorem placeRun_runs {l : List Op} {s st : State} (h : placeRun l s = some st) : st ∈ runs l s := by
  induction l generalizing s with
  | nil =>
    simp only [placeRun, List.foldlM_nil] at h
    cases h
    simp [runs]
  | cons o l ih =>
    rw [placeRun_cons] at h
    cases ho : place o s with
    | none => rw [ho] at h; cases h
    | some t =>
      rw [ho] at h
      simp only [runs, List.mem_flatMap]
      exact ⟨t, place_step ho, ih h⟩

theorem place_ins {o : Op} {u v : Anchor} (hr : o.raw = .ins u v) {s : State} (hc : o.id ∉ s.ids)
    {i j : Nat} (hi : s.full.idxOf? u = some i) (hj : s.full.idxOf? v = some j) (hlt : i < j) :
    place o s = some (insertAt (o.id, true) i s) := by
  have hcf : s.ids.contains o.id = false := by
    cases h : s.ids.contains o.id
    · rfl
    · exact absurd (List.contains_iff_mem.1 h) hc
  unfold place
  rw [hr]
  simp only [hcf, Bool.false_eq_true, ite_false, hi, hj, if_pos hlt]

theorem place_del {o : Op} {x : OpId} (hr : o.raw = .del x) {s : State} (hx : x ∈ s.ids) :
    place o s = some (s.map fun p => (p.1, p.2 && p.1 != x)) := by
  have hc : s.ids.contains x = true := List.contains_iff_mem.2 hx
  unfold place
  rw [hr]
  simp only [hc, ite_true]

theorem idxOf?_mid {α} [DecidableEq α] {x : α} {Q : List α} : ∀ {P : List α}, x ∉ P →
    (P ++ x :: Q).idxOf? x = some P.length
  | [], _ => by simp [List.idxOf?_cons]
  | y :: P, h => by
    have hy : y ≠ x := fun e => h (e ▸ List.mem_cons_self ..)
    rw [List.cons_append, List.idxOf?_cons]
    simp [hy, idxOf?_mid (fun hx => h (List.mem_cons_of_mem _ hx))]

theorem place_mid {o : Op} {u v : Anchor} (hr : o.raw = .ins u v) {a b : State}
    (hc : o.id ∉ (a ++ b).ids) (hnd : (a ++ b).ids.Nodup)
    (hu : (a ++ b).full.idxOf? u = some a.length) (hv : v ∈ b.ids.map .atom ++ [.stop]) :
    place o (a ++ b) = some (a ++ (o.id, true) :: b) := by
  have hvn : v ∉ .start :: a.ids.map .atom := by
    intro h
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      rcases List.mem_cons.1 h with h | h
      · cases h
      · obtain ⟨z, hz, hzy⟩ := List.mem_map.1 h
        cases hzy
        rw [State.ids_append, List.nodup_append] at hnd
        exact hnd.2.2 _ hz _ hy rfl
    · rw [List.mem_singleton.1 hv] at h
      simp at h
  obtain ⟨j, hj, hej⟩ := idx_right hvn hv
  rw [← full_split] at hej
  have hlen : (Anchor.start :: a.ids.map .atom).length = a.length + 1 := by simp [State.ids]
  rw [place_ins hr hc hu hej (by omega), insertAt_length]

/-- `hist_run` with the deterministic placement. -/
theorem place_hist {ops : List Op} (h : Hist ops) : ∃ s, placeRun ops [] = some s ∧ s.ids.Nodup ∧
    (∀ y, y ∈ s.ids ↔ y ∈ inserted ops) ∧
    (∀ c ∈ ops, ∀ u v, c.raw = .ins u v →
      [u, .atom c.id].Sublist s.full ∧ [.atom c.id, v].Sublist s.full) := by
  induction h with
  | nil => exact ⟨[], rfl, List.nodup_nil, by simp [State.ids, inserted], by simp⟩
  | @snoc ops o d h' hfresh _ hclos hs hv ih =>
    obtain ⟨s, hrun, hnd, hids, hedge⟩ := ih
    obtain ⟨hn1, -, hord, hirr⟩ := hist_basic h'
    have hos : o.id ∉ s.ids := by
      intro hc
      obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 ((hids _).1 hc)
      exact hfresh (hpid ▸ List.mem_map_of_mem hp)
    cases hr : o.raw with
    | del x =>
      have hx : x ∈ s.ids := by
        unfold ValidOn at hv; rw [hr] at hv
        obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 (mem_exec hs.2.1 hv)
        exact (hids x).2 (mem_inserted.2 ⟨p, (List.mem_filter.1 hp).1, hid, hins⟩)
      have hid : State.ids (s.map fun p => (p.1, p.2 && p.1 != x)) = s.ids := by
        simp [State.ids, List.map_map, Function.comp_def]
      have hfull : State.full (s.map fun p => (p.1, p.2 && p.1 != x)) = s.full := by
        simp only [State.full, hid]
      refine ⟨_, by rw [placeRun_snoc, hrun]; exact place_del hr hx, ?_, ?_, ?_⟩
      · rw [hid]; exact hnd
      · intro y; rw [hid, hids, inserted_append, inserted_del hr, List.append_nil]
      · intro c hc u v hcr
        rw [hfull]
        rcases List.mem_append.1 hc with hc | hc
        · exact hedge c hc u v hcr
        · rw [List.mem_singleton.1 hc, hr] at hcr; cases hcr
    | ins u v =>
      have hVsub : (ops.filter fun p => o.past.contains p.id).Sublist ops := List.filter_sublist
      generalize hVdef : ops.filter (fun p => o.past.contains p.id) = V at hVsub hs
      have hVord := hord.sublist hVsub
      have hVnd : (V.map (·.id)).Nodup := (hVsub.map _).nodup hn1
      have hcV : ∀ c ∈ V, c ∈ ops ∧ c.id ∈ o.past := by
        intro c hc
        rw [← hVdef] at hc
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
        exact ⟨h1, List.contains_iff_mem.1 h2⟩
      have hseen : ∀ L₁ c L₂, V = L₁ ++ c :: L₂ → ∀ y, y ∈ c.past → y ∈ inserted ops →
          y ∈ inserted L₁ := by
        intro L₁ c L₂ hV y hyc hy
        obtain ⟨p, hp, rfl, hins⟩ := mem_inserted.1 hy
        have hc := hcV c (by rw [hV]; simp)
        have hpV : p ∈ V := by
          rw [← hVdef]
          exact List.mem_filter.2 ⟨hp, List.contains_iff_mem.2 (hclos c hc.1 hc.2 _ hyc)⟩
        exact mem_inserted.2 ⟨p, earlier hV hVord (hirr c hc.1) hpV hyc, rfl, hins⟩
      have hrest : restrict V s ∈ runs V [] := by
        apply restrict_runs_all hnd
        · intro L₁ c L₂ u' v' hV hcr
          have hc := hcV c (by rw [hV]; simp)
          refine ⟨?_, (hids _).2 (mem_inserted.2 ⟨c, hc.1, rfl, u', v', hcr⟩), ?_, ?_,
            (hedge c hc.1 u' v' hcr).1, (hedge c hc.1 u' v' hcr).2⟩
          · intro hm
            obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 hm
            have hnd2 : (L₁.map (·.id) ++ (c :: L₂).map (·.id)).Nodup := by
              rw [← List.map_append, ← hV]; exact hVnd
            exact (List.nodup_append.1 hnd2).2.2 _ (List.mem_map_of_mem hp) _
              (List.mem_cons_self ..) hpid
          · intro y hy
            have := ins_saw_ctx h' c hc.1 u' v' hcr y (.inl hy)
            exact hseen L₁ c L₂ hV y this.1 this.2
          · intro y hy
            have := ins_saw_ctx h' c hc.1 u' v' hcr y (.inr hy)
            exact hseen L₁ c L₂ hV y this.1 this.2
        · intro L₁ c L₂ x hV hcr
          have hc := hcV c (by rw [hV]; simp)
          have := del_saw_ins h' c hc.1 x hcr
          exact hseen L₁ c L₂ hV x this.1 this.2
      have hd : (restrict V s).live = d :=
        hs.2.2 _ ⟨V, List.Perm.refl _, respects_of_pairwise hVord, _, hrest, rfl⟩
      have hsub : (full d).Sublist s.full := by
        rw [← hd, restrict_live]
        exact ((List.filter_sublist.map _).append_right _).cons_cons _
      unfold ValidOn at hv
      rw [hr] at hv
      obtain ⟨i, hu, hv⟩ := hv
      have huv := (pair_sublist hu hv).trans hsub
      have hsplit : ∃ a b : State, s = a ++ b ∧ s.full.idxOf? u = some a.length ∧
          u ∈ .start :: a.ids.map .atom ∧ v ∈ b.ids.map .atom ++ [.stop] := by
        cases u with
        | stop =>
          have := right_of_pair (P := Anchor.start :: s.ids.map Anchor.atom) (Q := []) (by simp) huv (by simp)
          cases this
        | start =>
          refine ⟨[], s, rfl, by simp [State.full, List.idxOf?_cons], List.mem_cons_self .., ?_⟩
          exact right_of_pair (P := []) (by simp) huv (by simp)
        | atom y =>
          have hy : y ∈ s.ids := by
            have := huv.subset (List.mem_cons_self ..)
            simpa [State.full] using this
          obtain ⟨f, hf⟩ := mem_ids.1 hy
          obtain ⟨A, B, rfl⟩ : ∃ A B : State, s = A ++ (y, f) :: B := List.append_of_mem hf
          have hnd' := hnd
          rw [ids_mid, List.nodup_append] at hnd'
          have hyA : y ∉ A.ids := fun h => hnd'.2.2 _ h _ (List.mem_cons_self ..) rfl
          have hyB : y ∉ B.ids := (List.nodup_cons.1 hnd'.2.1).1
          have hyP : Anchor.atom y ∉ Anchor.start :: A.ids.map Anchor.atom := by
            intro h
            rcases List.mem_cons.1 h with h | h
            · cases h
            · obtain ⟨z, hz, he⟩ := List.mem_map.1 h
              cases he; exact hyA hz
          rw [full_mid] at huv
          refine ⟨A ++ [(y, f)], B, by simp, ?_, ?_, ?_⟩
          · rw [full_mid, idxOf?_mid hyP]; simp [State.ids]
          · simp [State.ids]
          · refine right_of_pair ?_ huv hyP
            intro h
            rcases List.mem_append.1 h with h | h
            · obtain ⟨z, hz, he⟩ := List.mem_map.1 h
              cases he; exact hyB hz
            · cases List.mem_singleton.1 h
      obtain ⟨a, b, rfl, hia, hua, hvb⟩ := hsplit
      refine ⟨a ++ (o.id, true) :: b, by rw [placeRun_snoc, hrun]; exact place_mid hr hos hnd hia hvb,
        ?_, ?_, ?_⟩
      · rw [ids_mid]
        refine List.perm_middle.nodup_iff.2 (List.nodup_cons.2 ⟨?_, ?_⟩)
        · rw [← State.ids_append]; exact hos
        · rw [← State.ids_append]; exact hnd
      · intro y
        have hy := hids y
        rw [State.ids_append] at hy
        rw [ids_mid, inserted_append, inserted_ins hr]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rw [← hy, List.mem_append]
        constructor
        · rintro (h | h | h)
          · exact .inl (.inl h)
          · exact .inr h
          · exact .inl (.inr h)
        · rintro ((h | h) | h)
          · exact .inl h
          · exact .inr (.inr h)
          · exact .inr (.inl h)
      · intro c hc u' v' hcr
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨h1, h2⟩ := hedge c hc u' v' hcr
          exact ⟨h1.trans (full_sublist_mid a b _ _), h2.trans (full_sublist_mid a b _ _)⟩
        · rw [List.mem_singleton.1 hc] at hcr ⊢
          rw [hr] at hcr
          cases hcr
          rw [full_mid]
          exact ⟨pair_of_left hua, pair_of_right hvb⟩

/-- On a well-formed history the fixed-placement run succeeds and every
graggle edge goes forward in it. -/
theorem placeRun_hist {ops : List Op} (h : Hist ops) :
    ∃ st, placeRun ops [] = some st ∧ st.full.Nodup ∧ (∀ y, y ∈ st.ids ↔ y ∈ inserted ops) ∧
      ∀ e ∈ edges ops, [e.src, e.dst].Sublist st.full := by
  obtain ⟨st, h1, h2, h3, h4⟩ := place_hist h
  refine ⟨st, h1, Sound.full_nodup h2, h3, ?_⟩
  intro e he
  unfold edges at he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
  cases hr : c.raw with
  | ins u v =>
    rw [hr] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact (h4 c hc u v hr).1
    · exact (h4 c hc u v hr).2
  | del _ => rw [hr] at he; cases he

end Place

/-! ## The segment search -/

section Seg

def into (g : G) (v : Anchor) (R : List Anchor) : Bool :=
  (g.edges.filter (·.dst == v)).any fun e => R.contains e.src

def growR (g : G) (R : List Anchor) (v : Anchor) : List Anchor := if into g v R then R ++ [v] else R

theorem segReach_def (g : G) (full : List Anchor) (a b : Anchor) :
    segReach g full a b =
      into g b ((((full.dropWhile (· != a)).drop 1).takeWhile (· != b)).foldl (growR g) [a]) := rfl

theorem into_iff {g : G} {v : Anchor} {R : List Anchor} :
    into g v R = true ↔ ∃ e ∈ g.edges, e.dst = v ∧ e.src ∈ R := by
  simp [into, List.any_eq_true]

theorem into_reach {g : G} {a b : Anchor} {R : List Anchor} (hR : ∀ r ∈ R, r = a ∨ g.Reach a r)
    (h : into g b R = true) : g.Reach a b := by
  obtain ⟨e, he, rfl, hs⟩ := into_iff.1 h
  rcases hR _ hs with h1 | h1
  · rw [← h1]; exact .edge he
  · exact .trans h1 (.edge he)

theorem fold_sound {g : G} {a : Anchor} : ∀ (S R : List Anchor),
    (∀ r ∈ R, r = a ∨ g.Reach a r) → ∀ r ∈ S.foldl (growR g) R, r = a ∨ g.Reach a r
  | [], _, h => h
  | v :: S, R, h => by
    apply fold_sound S
    intro r hr
    unfold growR at hr
    split at hr
    · rename_i hi
      rcases List.mem_append.1 hr with hr | hr
      · exact h r hr
      · rw [List.mem_singleton.1 hr]
        exact .inr (into_reach h hi)
    · exact h r hr

theorem segReach_sound {g : G} {full : List Anchor} {a b : Anchor} (h : segReach g full a b = true) :
    g.Reach a b := by
  rw [segReach_def] at h
  exact into_reach (fold_sound _ _ (by simp)) h

theorem last_edge {g : G} {x y : Anchor} (h : g.Reach x y) :
    ∃ e ∈ g.edges, e.dst = y ∧ (e.src = x ∨ g.Reach x e.src) := by
  induction h with
  | edge he => exact ⟨_, he, rfl, .inl rfl⟩
  | trans r₁ _ _ ih₂ =>
    obtain ⟨e, he, hd, hs⟩ := ih₂
    refine ⟨e, he, hd, .inr ?_⟩
    rcases hs with hs | hs
    · rw [hs]; exact r₁
    · exact .trans r₁ hs

theorem ranked_iff {g : G} {full : List Anchor} : ranked g full = true ↔
    full.Nodup ∧ ∀ e ∈ g.edges, e.src ∈ full ∧ e.dst ∈ full ∧ full.idxOf e.src < full.idxOf e.dst := by
  simp [ranked, List.all_eq_true, and_assoc]

theorem reach_ranked {g : G} {full : List Anchor} (hr : ranked g full = true) {x y : Anchor}
    (h : g.Reach x y) : x ∈ full ∧ y ∈ full ∧ full.idxOf x < full.idxOf y := by
  have hr := (ranked_iff.1 hr).2
  induction h with
  | edge he => exact hr _ he
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, Nat.lt_trans ih₁.2.2 ih₂.2.2⟩

theorem fold_complete {g : G} {a : Anchor} : ∀ (S R : List Anchor),
    (∀ S₁ v S₂, S = S₁ ++ v :: S₂ → g.Reach a v →
      ∃ e ∈ g.edges, e.dst = v ∧ (e.src ∈ R ∨ (e.src ∈ S₁ ∧ g.Reach a e.src))) →
    (∀ r ∈ R, r ∈ S.foldl (growR g) R) ∧ (∀ v ∈ S, g.Reach a v → v ∈ S.foldl (growR g) R)
  | [], _, _ => ⟨fun _ h => h, by simp⟩
  | v :: S, R, h => by
    have hR1 : ∀ r ∈ R, r ∈ growR g R v := by
      intro r hr; unfold growR; split
      · exact List.mem_append_left _ hr
      · exact hr
    have hv : g.Reach a v → v ∈ growR g R v := by
      intro hav
      obtain ⟨e, he, hd, hs⟩ := h [] v S rfl hav
      rcases hs with hs | ⟨hs, -⟩
      · have : into g v R = true := into_iff.2 ⟨e, he, hd, hs⟩
        unfold growR; rw [if_pos this]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · cases hs
    have ih := fold_complete S (growR g R v) (by
      intro S₁ w S₂ hS haw
      obtain ⟨e, he, hd, hs⟩ := h (v :: S₁) w S₂ (by rw [hS]; rfl) haw
      refine ⟨e, he, hd, ?_⟩
      rcases hs with hs | ⟨hs, hae⟩
      · exact .inl (hR1 _ hs)
      · rcases List.mem_cons.1 hs with hs | hs
        · left; rw [hs]; exact hv (hs ▸ hae)
        · exact .inr ⟨hs, hae⟩)
    refine ⟨fun r hr => ih.1 _ (hR1 r hr), ?_⟩
    intro w hw haw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ih.1 _ (hv haw)
    · exact ih.2 w hw haw

theorem mem_of_idx {α} [DecidableEq α] {U V : List α} {z : α} :
    z ∈ U ↔ (U ++ V).idxOf z < U.length := by
  rw [List.idxOf_append]
  by_cases h : z ∈ U
  · rw [if_pos h]; exact ⟨fun _ => List.idxOf_lt_length_of_mem h, fun _ => h⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' h, fun h' => by omega⟩

theorem idx_head {α} [DecidableEq α] {U W : List α} {x : α} (hx : x ∉ U) :
    (U ++ x :: W).idxOf x = U.length := by
  rw [List.idxOf_append, if_neg hx]; simp

theorem idx_le {α} [DecidableEq α] {U W : List α} {y : α} : (U ++ y :: W).idxOf y ≤ U.length := by
  rw [List.idxOf_append]
  split
  · exact Nat.le_of_lt (List.idxOf_lt_length_of_mem ‹_›)
  · simp

/-- In `A ++ x :: C ++ y :: D`, an element strictly between `x` and `y` (by
first occurrence) is in `C`. -/
theorem between {α} [DecidableEq α] {A C D : List α} {x y z : α} (hx : x ∉ A)
    (hz : z ∈ A ++ x :: (C ++ y :: D))
    (h₁ : (A ++ x :: (C ++ y :: D)).idxOf x < (A ++ x :: (C ++ y :: D)).idxOf z)
    (h₂ : (A ++ x :: (C ++ y :: D)).idxOf z < (A ++ x :: (C ++ y :: D)).idxOf y) : z ∈ C := by
  have e : A ++ x :: (C ++ y :: D) = (A ++ x :: C) ++ y :: D := by simp
  have hy : (A ++ x :: (C ++ y :: D)).idxOf y ≤ (A ++ x :: C).length := by rw [e]; exact idx_le
  have hzU : z ∈ A ++ x :: C := (mem_of_idx (V := y :: D)).2 (by rw [← e]; omega)
  have hxi := idx_head (W := C ++ y :: D) hx
  rcases List.mem_append.1 hzU with h | h
  · have := (mem_of_idx (V := x :: (C ++ y :: D))).1 h
    omega
  · rcases List.mem_cons.1 h with rfl | h
    · omega
    · exact h

theorem seg_eq {a b : Anchor} {P M Q : List Anchor} (ha : a ∉ P) (hb : b ∉ M) :
    (((P ++ a :: (M ++ b :: Q)).dropWhile (· != a)).drop 1).takeWhile (· != b) = M := by
  rw [List.dropWhile_append_of_pos (fun x hx => by
    simp only [bne_iff_ne, ne_eq]; exact fun e => ha (e ▸ hx))]
  rw [List.dropWhile_cons_of_neg (by simp)]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [List.takeWhile_append_of_pos (fun x hx => by
    simp only [bne_iff_ne, ne_eq]; exact fun e => hb (e ▸ hx))]
  rw [List.takeWhile_cons_of_neg (by simp), List.append_nil]

theorem segReach_complete {g : G} {full : List Anchor} (hr : ranked g full = true) {a b : Anchor}
    (hab : g.Reach a b) : segReach g full a b = true := by
  have hnd := (ranked_iff.1 hr).1
  obtain ⟨ha, hb, hlt⟩ := reach_ranked hr hab
  obtain ⟨P, R₁, rfl⟩ := List.append_of_mem ha
  have haP : a ∉ P := fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_cons_self ..) rfl
  have hia := idx_head (W := R₁) haP
  have hbR : b ∈ R₁ := by
    rcases List.mem_append.1 hb with h | h
    · have := (mem_of_idx (V := a :: R₁)).1 h; omega
    · rcases List.mem_cons.1 h with h | h
      · subst h; omega
      · exact h
  obtain ⟨M, Q, rfl⟩ := List.append_of_mem hbR
  have hbM : b ∉ M := by
    have h1 := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2
    exact fun h => (List.nodup_append.1 h1).2.2 _ h _ (List.mem_cons_self ..) rfl
  rw [segReach_def, seg_eq haP hbM]
  have hfc := fold_complete (g := g) (a := a) M [a] (by
    intro S₁ v S₂ hS hav
    obtain ⟨e, he, hd, hs⟩ := last_edge hav
    refine ⟨e, he, hd, ?_⟩
    rcases hs with hs | hs
    · exact .inl (by simp [hs])
    · refine .inr ⟨?_, hs⟩
      have h₁ := reach_ranked hr hs
      have h₂ := reach_ranked hr (.edge he)
      rw [hd] at h₂
      subst hS
      have e' : P ++ a :: (S₁ ++ v :: S₂ ++ b :: Q) = P ++ a :: (S₁ ++ v :: (S₂ ++ b :: Q)) := by simp
      rw [e'] at h₁ h₂
      exact between haP h₁.2.1 h₁.2.2 h₂.2.2)
  obtain ⟨e, he, hd, hs⟩ := last_edge hab
  refine into_iff.2 ⟨e, he, hd, ?_⟩
  rcases hs with hs | hs
  · exact hfc.1 _ (by simp [hs])
  · have h₁ := reach_ranked hr hs
    have h₂ := reach_ranked hr (.edge he)
    rw [hd] at h₂
    exact hfc.2 _ (between haP h₁.2.1 h₁.2.2 h₂.2.2) hs

end Seg

/-! ## Flattening -/

theorem chainOK_pairwise {α} {r : α → α → Bool} {R : α → α → Prop} (hr : ∀ a b, r a b = true → R a b)
    (ht : ∀ a b c, R a b → R b c → R a c) : ∀ {l : List α}, chainOK r l = true → l.Pairwise R
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [chainOK, Bool.and_eq_true] at h
    have ih := chainOK_pairwise hr ht h.2
    refine List.pairwise_cons.2 ⟨?_, ih⟩
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hr _ _ h.1
    · exact ht _ _ _ (hr _ _ h.1) ((List.pairwise_cons.1 ih).1 c hc)

theorem chainOK_of {α} {r : α → α → Bool} : ∀ {l : List α},
    l.Pairwise (fun a b => r a b = true) → chainOK r l = true
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: _, h => by
    simp only [chainOK, Bool.and_eq_true]
    exact ⟨(List.pairwise_cons.1 h).1 b (List.mem_cons_self ..), chainOK_of (List.pairwise_cons.1 h).2⟩

theorem ids_nodup_of_full {st : State} (h : st.full.Nodup) : st.ids.Nodup := by
  unfold State.full at h
  have h2 := (List.nodup_cons.1 h).2
  exact List.Pairwise.of_map Anchor.atom (fun _ _ h e => h (e ▸ rfl)) (List.nodup_append.1 h2).1

theorem flatten_sound {s : LSnap} {d : Doc} (h : flatten s = some d) : s.g.Denotes d := by
  unfold flatten at h
  split at h
  · cases h
  · rename_i hz
    simp only at h
    split at h
    · cases h
    · rename_i st _
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hrk, hv⟩, hch⟩ := hc
        have hnd := ids_nodup_of_full (ranked_iff.1 hrk).1
        refine ⟨by simpa using hz, ?_, hnd.filter _, ?_, ?_⟩
        · intro x
          rw [List.mem_filter]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          have hx : s.g.verts.contains x = true := by
            unfold G.alive at h; exact (Bool.and_eq_true _ _ ▸ h).1
          exact List.contains_iff_mem.1 (List.all_eq_true.1 hv x (List.contains_iff_mem.1 hx))
        · exact chainOK_pairwise (r := fun a b => segReach s.g st.full (.atom a) (.atom b))
            (R := fun a b => s.g.Reach (.atom a) (.atom b))
            (fun _ _ h => segReach_sound h) (fun _ _ _ h₁ h₂ => .trans h₁ h₂) hch
        · intro x _ hxx
          have := (reach_ranked hrk hxx).2.2
          omega
      · cases h

theorem flatten_complete {s : LSnap} (hi : LSnap.Inv s) (hh : Hist s.ops) {d : Doc}
    (hd : s.g.Denotes d) : flatten s = some d := by
  obtain ⟨hz, hmem, hnd, hpw, -⟩ := hd
  obtain ⟨st, hst, hfn, hids, hfwd⟩ := placeRun_hist hh
  obtain ⟨hiv, hie, -⟩ := hi
  have hrk : ranked s.g st.full = true := by
    refine ranked_iff.2 ⟨hfn, fun e he => ?_⟩
    have hs := hfwd e ((hie e).1 he)
    exact ⟨hs.subset (by simp), hs.subset (by simp), Sound.idxOf_lt_of_sublist hfn hs⟩
  have hverts : s.g.verts.all (st.ids.contains ·) = true := by
    refine List.all_eq_true.2 fun x hx => List.contains_iff_mem.2 ((hids x).2 ((hiv x).1 hx))
  have hal : ∀ x, s.g.alive x = true → x ∈ st.ids := by
    intro x h
    have hx : s.g.verts.contains x = true := by
      unfold G.alive at h; exact (Bool.and_eq_true _ _ ▸ h).1
    exact (hids x).2 ((hiv x).1 (List.contains_iff_mem.1 hx))
  have hd' : st.ids.filter s.g.alive = d := by
    refine (eq_of_pairwise (R := fun a b => s.g.Reach (.atom a) (.atom b)) hnd
      ((ids_nodup_of_full hfn).filter _) ?_ hpw ?_).symm
    · intro x
      rw [hmem, List.mem_filter]
      exact ⟨fun h => ⟨hal x h, h⟩, fun h => h.2⟩
    · refine List.pairwise_iff_forall_sublist.2 fun {a b} hab hba => ?_
      have hS : [a, b].Sublist st.ids := hab.trans List.filter_sublist
      have hF : [Anchor.atom a, .atom b].Sublist st.full := by
        unfold State.full
        exact ((hS.map Anchor.atom).trans (List.sublist_append_left _ _)).cons _
      have := Sound.idxOf_lt_of_sublist hfn hF
      have := (reach_ranked hrk hba).2.2
      omega
  unfold flatten
  rw [if_neg (by simp [hz]), hst]
  simp only
  rw [hd', if_pos]
  simp only [hrk, hverts, Bool.and_self, Bool.true_and]
  exact chainOK_of (hpw.imp fun h => segReach_complete hrk h)

/-- `flatten` computes the serial specification's document. -/
theorem flatten_spec {s : LSnap} (hi : LSnap.Inv s) (hh : Hist s.ops) (d : Doc) :
    flatten s = some d ↔ SpecDenotes s.ops d := by
  refine Iff.trans ?_ (Store.denotes_iff_spec hh d)
  refine Iff.trans ?_ (LSnap.denotes_iff hi d)
  exact ⟨flatten_sound, flatten_complete hi hh⟩

end Mochi.Impl.LinesS
