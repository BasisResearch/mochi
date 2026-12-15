import Mochi.Git.Import

/-!
# Reading an imported Mochi tree back

Lemmas for `exportDir_toSnap` (`Lens.lean`). The local half: `export_of_match`
reads a directory back whenever each directory's children, each inode's kind
and each file's data are what the node says (`MatchEs`). The global half:
the ops `toSnap` makes have ids `next, next+1, …`, are all `mk`, and each
directory's children selected from the whole op list are exactly its
entries (`globEs`).
-/

namespace Mochi.Git
open Tree

theorem lexLt_trans : ∀ {x y z : Bytes}, lexLt x y = true → lexLt y z = true → lexLt x z = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | _, [], _, h, _ => by cases ‹Bytes› <;> simp [lexLt] at h
  | _, _ :: _, [], _, h => by simp [lexLt] at h
  | a :: x, b :: y, c :: z, h₁, h₂ => by
    simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨rfl, h₂⟩
    · left; exact UInt8.lt_trans h₁ h₂
    · left; exact h₁
    · left; exact h₂
    · right; exact ⟨rfl, lexLt_trans h₁ h₂⟩

theorem lexLt_asymm : ∀ {x y : Bytes}, lexLt x y = true → lexLt y x = false
  | [], [], h => by simp [lexLt] at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp [lexLt] at h
  | a :: x, b :: y, h => by
    simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [lexLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, ne_eq]
    rcases h with h | ⟨rfl, h⟩
    · exact ⟨UInt8.lt_asymm h, Or.inl (fun e => (UInt8.lt_irrefl a) (e ▸ h))⟩
    · exact ⟨UInt8.lt_irrefl a, Or.inr (lexLt_asymm h)⟩

theorem sortedBy_head {α : Type} {key : α → Bytes} : ∀ {a : α} {l : List α},
    sortedBy key (a :: l) = true → ∀ b ∈ l, lexLt (key a) (key b) = true
  | _, [], _, _, hb => by simp at hb
  | a, c :: l, h, b, hb => by
    simp only [sortedBy, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact lexLt_trans h.1 (sortedBy_head h.2 b hb)

theorem sortedBy_pairwise {α : Type} {key : α → Bytes} : ∀ {l : List α},
    sortedBy key l = true → l.Pairwise (fun a b => lexLt (key a) (key b) = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: c :: l, h => by
    refine List.Pairwise.cons (sortedBy_head h) (sortedBy_pairwise ?_)
    simp only [sortedBy, Bool.and_eq_true] at h; exact h.2

theorem nodeLe_pairwise {es : List (String × Node)} (h : sortedBy nodeKey es = true) :
    es.Pairwise (fun a b => nodeLe a b = true) :=
  (sortedBy_pairwise h).imp fun hab => by simp [nodeLe, lexLt_asymm hab]

/-! ### Sizes and top-level entries -/

mutual
def Node.count : Node → Nat
  | .file .. => 1
  | .dir es => 1 + Entries.count es
def Entries.count : List (String × Node) → Nat
  | [] => 0
  | (_, c) :: r => c.count + Entries.count r
end

/-- The ids and names of a directory's entries whose first op is `next`. -/
def topList : Nat → List (String × Node) → List (Inode × Name)
  | _, [] => []
  | next, (n, c) :: r => (next, n) :: topList (next + c.count) r

/-- Select the entries directly in `q`. -/
def sel (q : Parent) (x : Op) : Option (Inode × Name) :=
  match x.raw with
  | .mk q' n _ => if q' = q then some (x.id, n) else none
  | _ => none

/-! ### The local picture: what each directory's children, kinds and data must be -/

section
variable (ch : Parent → List (Inode × Name)) (kind : Inode → Option Tree.Kind)
  (data : Inode → Option (Bytes × Content))

mutual
def MatchN (i : Inode) : Node → Prop
  -- C27-R-modes: git's mode decides the kind, so a 100755 blob matches an `exe` inode and a
  -- 120000 blob a `link`, with a plain file as before (`kindOfMode`)
  | .file m x => kind i = some (kindOfMode m) ∧ data i = some (m, x)
  | .dir es => kind i = some .dir ∧ ch (.inode i) = topList (i + 1) es ∧ MatchEs (i + 1) es
def MatchEs (next : Nat) : List (String × Node) → Prop
  | [] => True
  | (_, c) :: r => MatchN next c ∧ MatchEs (next + c.count) r
end


theorem export_of_match : ∀ (k : Nat) (es : List (String × Node)) (p : Parent) (next : Nat),
    ch p = topList next es → MatchEs ch kind data next es → (Node.dir es).Sorted →
    (Node.dir es).depthLt k → exportWith ch kind data k p = some es
  | 0, es, p, next, _, _, _, hd => by simp [Node.depthLt] at hd
  | k + 1, es, p, next, hc, hm, hs, hd => by
    have hmap : ∀ (es' : List (String × Node)) (next' : Nat), MatchEs ch kind data next' es' →
        Entries.Sorted es' → Entries.depthLt es' k →
        (topList next' es').mapM (fun (fn : Inode × Name) =>
          match kind fn.1 with
          | some .dir => (exportWith ch kind data k (.inode fn.1)).map fun es => (fn.2, Node.dir es)
          | some .file | some .exe | some .link => (data fn.1).map fun x => (fn.2, Node.file x.1 x.2)
          | none => none) = some es' := by
      intro es'
      induction es' with
      | nil => intro _ _ _ _; rfl
      | cons e r ih =>
        intro next' hm' hs' hd'
        obtain ⟨n, c⟩ := e
        simp only [MatchEs] at hm'
        simp only [Entries.Sorted] at hs'
        simp only [Entries.depthLt] at hd'
        simp only [topList, List.mapM_cons]
        rw [ih _ hm'.2 hs'.2 hd'.2]
        cases c with
        | file m x =>
          simp only [MatchN] at hm'
          rw [hm'.1.1]
          -- every kind a git mode can mean is a file, so each branch is the same node
          by_cases h1 : m == exeMode
          · simp [kindOfMode, h1, hm'.1.2]
          · by_cases h2 : m == symlinkMode <;> simp [kindOfMode, h1, h2, hm'.1.2]
        | dir es'' =>
          simp only [MatchN] at hm'
          simp only [Node.Sorted] at hs'
          rw [hm'.1.1]
          rw [export_of_match k es'' _ _ hm'.1.2.1 hm'.1.2.2 ⟨hs'.1.1, hs'.1.2⟩ hd'.1]
          rfl
    simp only [Node.Sorted] at hs
    simp only [Node.depthLt] at hd
    simp only [exportWith, hc]
    erw [hmap es next hm hs.2 hd]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [List.mergeSort_of_pairwise (nodeLe_pairwise hs.1)]
end

/-! ### The global picture: the ops `toSnap` makes -/

mutual
theorem opsNode_next : ∀ (p : Parent) (past : List OpId) (next : Nat) (n : String) (c : Node),
    (opsNode p past next n c).2.2 = next + c.count
  | _, _, _, _, .file .. => by simp [opsNode, Node.count]
  | p, past, next, n, .dir es => by
    simp only [opsNode, Node.count]; rw [opsEntries_next]; omega
theorem opsEntries_next : ∀ (p : Parent) (past : List OpId) (next : Nat) (es : List (String × Node)),
    (opsEntries p past next es).2.2 = next + Entries.count es
  | _, _, _, [] => by simp [opsEntries, Entries.count]
  | p, past, next, (n, c) :: r => by
    simp only [opsEntries, Entries.count]; rw [opsEntries_next, opsNode_next]; omega
end

mutual
theorem opsNode_ids : ∀ (p : Parent) (past : List OpId) (next : Nat) (n : String) (c : Node),
    (opsNode p past next n c).1.map Op.id = List.range' next c.count
  | _, _, _, _, .file .. => by simp [opsNode, Node.count]
  | p, past, next, n, .dir es => by
    simp only [opsNode, Node.count, List.map_cons]; rw [opsEntries_ids, Nat.add_comm 1, List.range'_succ]
theorem opsEntries_ids : ∀ (p : Parent) (past : List OpId) (next : Nat) (es : List (String × Node)),
    (opsEntries p past next es).1.map Op.id = List.range' next (Entries.count es)
  | _, _, _, [] => by simp [opsEntries, Entries.count]
  | p, past, next, (n, c) :: r => by
    simp only [opsEntries, Entries.count, List.map_append]
    rw [opsEntries_ids, opsNode_ids, opsNode_next, show next + c.count = next + 1 * c.count by omega,
      List.range'_append]
end

/-- Every op is a `mk`, in `p` or in a directory made inside the segment. -/
def ParentIn (p : Parent) (lo hi : Nat) (x : Op) : Prop :=
  ∃ q n kd, x.raw = .mk q n kd ∧ (q = p ∨ ∃ d : Nat, q = .inode d ∧ lo ≤ d ∧ d < hi)

mutual
theorem opsNode_parents : ∀ (p : Parent) (past : List OpId) (next : Nat) (n : String) (c : Node),
    ∀ x ∈ (opsNode p past next n c).1, ParentIn p next (next + c.count) x
  | p, past, next, n, .file m y => by
    intro x hx; simp [opsNode] at hx; subst hx; exact ⟨p, n, kindOfMode m, rfl, Or.inl rfl⟩
  | p, past, next, n, .dir es => by
    intro x hx
    simp only [opsNode, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨p, n, .dir, rfl, Or.inl rfl⟩
    · obtain ⟨q, nm, kd, hr, hq⟩ := opsEntries_parents _ _ _ es x hx
      refine ⟨q, nm, kd, hr, Or.inr ?_⟩
      simp only [Node.count]
      rcases hq with rfl | ⟨d, rfl, h1, h2⟩
      · exact ⟨next, rfl, Nat.le_refl _, by omega⟩
      · exact ⟨d, rfl, by omega, by omega⟩
theorem opsEntries_parents : ∀ (p : Parent) (past : List OpId) (next : Nat) (es : List (String × Node)),
    ∀ x ∈ (opsEntries p past next es).1, ParentIn p next (next + Entries.count es) x
  | _, _, _, [] => by intro x hx; simp [opsEntries] at hx
  | p, past, next, (n, c) :: r => by
    intro x hx
    simp only [opsEntries, List.mem_append] at hx
    simp only [Entries.count]
    rcases hx with hx | hx
    · obtain ⟨q, nm, kd, hr, hq⟩ := opsNode_parents p past next n c x hx
      refine ⟨q, nm, kd, hr, ?_⟩
      rcases hq with h | ⟨d, h, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, h, h1, by omega⟩
    · obtain ⟨q, nm, kd, hr, hq⟩ := opsEntries_parents p past _ r x hx
      refine ⟨q, nm, kd, hr, ?_⟩
      rw [opsNode_next] at hq
      rcases hq with h | ⟨d, h, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, h, by omega, by omega⟩
end

theorem sel_none_of_parentIn {p q : Parent} {lo hi : Nat} {x : Op} (h : ParentIn p lo hi x)
    (hq : q ≠ p) (hr : ∀ d : Nat, q = .inode d → d < lo ∨ hi ≤ d) : sel q x = none := by
  obtain ⟨q', n, kd, hraw, hq'⟩ := h
  simp only [sel, hraw]
  rw [ite_eq_right]
  intro e; subst e
  rcases hq' with rfl | ⟨d, rfl, h1, h2⟩
  · exact hq rfl
  · rcases hr d rfl with h | h <;> omega

theorem filterMap_sel_nil {p q : Parent} {lo hi : Nat} {l : List Op} (h : ∀ x ∈ l, ParentIn p lo hi x)
    (hq : q ≠ p) (hr : ∀ d : Nat, q = .inode d → d < lo ∨ hi ≤ d) : l.filterMap (sel q) = [] :=
  List.filterMap_eq_nil_iff.2 fun x hx => sel_none_of_parentIn (h x hx) hq hr

/-- The ops of a directory's children, selected by the directory, are its entries. -/
theorem opsEntries_top : ∀ (p : Parent) (past : List OpId) (next : Nat) (es : List (String × Node)),
    (∀ d : Nat, p = .inode d → d < next) →
    (opsEntries p past next es).1.filterMap (sel p) = topList next es
  | _, _, _, [], _ => by simp [opsEntries, topList]
  | p, past, next, (n, c) :: r, hp => by
    simp only [opsEntries, List.filterMap_append, topList]
    rw [opsEntries_top p past _ r (by intro d hd; have := hp d hd; rw [opsNode_next]; omega), opsNode_next]
    have hnode : (opsNode p past next n c).1.filterMap (sel p) = [(next, n)] := by
      cases c with
      | file m y => simp [opsNode, sel]
      | dir es =>
        simp only [opsNode, List.filterMap_cons, sel, ite_eq_left]
        simp only [ite_true, List.cons.injEq, true_and]
        refine filterMap_sel_nil (opsEntries_parents _ _ _ es) ?_ ?_
        · intro e; cases p with
          | root => cases e
          | inode d => cases e; have := hp next rfl; omega
        · intro d hd; subst hd; left; have := hp d rfl; omega
    rw [hnode]; rfl

/-! ### Reading the ops back: tree, support, kinds, data -/

/-- Every op is a `mk`. -/
def AllMk (O : List Op) : Prop := ∀ x ∈ O, ∃ q n kd, x.raw = .mk q n kd

theorem inode_eq_id {x : Op} {q : Parent} {n : Name} {kd : Tree.Kind} (h : x.raw = .mk q n kd) :
    x.inode = x.id := by simp [Op.inode, h]

theorem run_untouched {f : Inode} : ∀ (O : List Op) (s : State), (∀ x ∈ O, x.inode ≠ f) →
    run O s f = s f
  | [], _, _ => rfl
  | x :: O, s, h => by
    show run O (step x s) f = s f
    rw [run_untouched O _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp only [step]; rw [ite_eq_right (Ne.symm (h x (List.mem_cons_self ..)))]

theorem run_live_mk : ∀ (O : List Op) (s : State), (O.map Op.id).Nodup → AllMk O →
    ∀ x ∈ O, ∀ q n kd, x.raw = .mk q n kd → (run O s).live x.id = some (q, n)
  | [], _, _, _, x, hx, _, _, _, _ => by simp at hx
  | y :: O, s, hnd, hmk, x, hx, q, n, kd, hr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    show (run O (step y s)).live x.id = some (q, n)
    rcases List.mem_cons.1 hx with rfl | hx
    · have : ∀ z ∈ O, z.inode ≠ x.id := by
        intro z hz e
        obtain ⟨q', n', kd', hz'⟩ := hmk z (List.mem_cons_of_mem _ hz)
        rw [inode_eq_id hz'] at e
        exact hnd.1 (e ▸ List.mem_map_of_mem hz)
      simp only [State.live]
      rw [run_untouched O _ this]
      simp [step, inode_eq_id hr, Op.effect, hr]
    · exact run_live_mk O _ hnd.2 (fun z hz => hmk z (List.mem_cons_of_mem _ hz)) x hx _ _ _ hr

theorem eraseDups_of_nodup : ∀ {l : List Nat}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons, List.filter_eq_self.2, eraseDups_of_nodup h.2]
    intro b hb
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rintro rfl; exact h.1 hb

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem childrenIn_eq {O : List Op} (hnd : (O.map Op.id).Nodup) (hmk : AllMk O) (q : Parent) :
    childrenIn (run O State.empty).live (support O) q = O.filterMap (sel q) := by
  have hs : support O = O.map Op.id := by
    simp only [support]
    rw [show O.map Op.inode = O.map Op.id from List.map_congr_left fun x hx => by
      obtain ⟨_, _, _, h⟩ := hmk x hx; exact inode_eq_id h]
    exact eraseDups_of_nodup hnd
  rw [hs, childrenIn, List.filterMap_map]
  refine filterMap_congr' fun x hx => ?_
  obtain ⟨q', n, kd, hr⟩ := hmk x hx
  simp only [Function.comp, run_live_mk O _ hnd hmk x hx _ _ _ hr, sel, hr]

theorem kindOf_mk : ∀ {O : List Op}, (O.map Op.id).Nodup → ∀ x ∈ O, ∀ q n kd,
    x.raw = .mk q n kd → kindOf O x.id = some kd
  | [], _, x, hx, _, _, _, _ => by simp at hx
  | y :: O, hnd, x, hx, q, n, kd, hr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [kindOf, List.findSome?_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hr]
    · have hne : y.id ≠ x.id := fun e => hnd.1 (e ▸ List.mem_map_of_mem hx)
      have ih := kindOf_mk hnd.2 x hx _ _ _ hr
      simp only [kindOf] at ih
      cases hy : y.raw <;> simp [hne, ih]

theorem lookup_mem {β : Type} : ∀ {D : List (Nat × β)}, (D.map (·.1)).Nodup → ∀ {i v}, (i, v) ∈ D →
    List.lookup i D = some v
  | [], _, _, _, h => by simp at h
  | (j, w) :: D, hnd, i, v, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.lookup_cons]
    rcases List.mem_cons.1 h with e | h
    · cases e; simp
    · have hne : i ≠ j := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      have : (i == j) = false := by simpa using hne
      rw [this]; exact lookup_mem hnd.2 h

mutual
theorem opsNode_data : ∀ (p : Parent) (past : List OpId) (next : Nat) (n : String) (c : Node),
    ((opsNode p past next n c).2.1.map (·.1)).Sublist ((opsNode p past next n c).1.map Op.id)
  | _, _, _, _, .file .. => by simp [opsNode]
  | p, past, next, n, .dir es => by
    simp only [opsNode, List.map_cons]
    exact (opsEntries_data _ _ _ es).cons _
theorem opsEntries_data : ∀ (p : Parent) (past : List OpId) (next : Nat) (es : List (String × Node)),
    ((opsEntries p past next es).2.1.map (·.1)).Sublist ((opsEntries p past next es).1.map Op.id)
  | _, _, _, [] => by simp [opsEntries]
  | p, past, next, (n, c) :: r => by
    simp only [opsEntries, List.map_append]
    exact (opsNode_data p past next n c).append (opsEntries_data p past _ r)
end

/-! ### Every directory of the import matches -/

section
variable (O : List Op) (D : List (Inode × Bytes × Content)) (hnd : (O.map Op.id).Nodup)
  (hD : (D.map (·.1)).Nodup)
include hnd hD

mutual
theorem globN : ∀ (p : Parent) (past : List OpId) (next : Nat) (n : String) (c : Node),
    (∀ d : Nat, p = .inode d → d < next) →
    (∀ x ∈ (opsNode p past next n c).1, x ∈ O) → (∀ e ∈ (opsNode p past next n c).2.1, e ∈ D) →
    (∀ d : Nat, next ≤ d → d < next + c.count →
      O.filterMap (sel (.inode d)) = (opsNode p past next n c).1.filterMap (sel (.inode d))) →
    MatchN (fun q => O.filterMap (sel q)) (kindOf O) (fun f => List.lookup f D) next c
  | p, past, next, n, .file m y, hp, hO, hDs, hrel => by
    simp only [MatchN]
    refine ⟨kindOf_mk hnd ⟨next, .mk p n (kindOfMode m), past⟩ (hO _ (by simp [opsNode])) _ _ _ rfl, ?_⟩
    exact lookup_mem hD (hDs _ (by simp [opsNode]))
  | p, past, next, n, .dir es, hp, hO, hDs, hrel => by
    have hc : (Node.dir es).count = 1 + Entries.count es := by simp [Node.count]
    have hne : ∀ d : Nat, next ≤ d → sel (.inode d) ⟨next, .mk p n .dir, past⟩ = none := by
      intro d hd
      simp only [sel]; rw [ite_eq_right]; rintro rfl; have := hp d rfl; omega
    simp only [MatchN]
    refine ⟨kindOf_mk hnd ⟨next, .mk p n .dir, past⟩ (hO _ (by simp [opsNode])) _ _ _ rfl, ?_, ?_⟩
    · rw [hrel next (Nat.le_refl _) (by omega)]
      simp only [opsNode, List.filterMap_cons, hne next (Nat.le_refl _)]
      exact opsEntries_top _ _ _ es (by intro d hd; cases hd; omega)
    · refine globEs (.inode next) (past ++ [next]) (next + 1) es (by intro d hd; cases hd; omega)
        (fun x hx => hO x (by simp [opsNode, hx])) (fun e he => hDs e (by simpa [opsNode] using he)) ?_
      intro d h1 h2
      rw [hrel d (by omega) (by omega)]
      simp only [opsNode, List.filterMap_cons, hne d (by omega)]
theorem globEs : ∀ (p : Parent) (past : List OpId) (next : Nat) (es : List (String × Node)),
    (∀ d : Nat, p = .inode d → d < next) →
    (∀ x ∈ (opsEntries p past next es).1, x ∈ O) → (∀ e ∈ (opsEntries p past next es).2.1, e ∈ D) →
    (∀ d : Nat, next ≤ d → d < next + Entries.count es →
      O.filterMap (sel (.inode d)) = (opsEntries p past next es).1.filterMap (sel (.inode d))) →
    MatchEs (fun q => O.filterMap (sel q)) (kindOf O) (fun f => List.lookup f D) next es
  | _, _, _, [], _, _, _, _ => trivial
  | p, past, next, (n, c) :: r, hp, hO, hDs, hrel => by
    have hcount : Entries.count ((n, c) :: r) = c.count + Entries.count r := rfl
    simp only [MatchEs]
    refine ⟨globN p past next n c hp (fun x hx => hO x (by simp [opsEntries, hx]))
      (fun e he => hDs e (by simp [opsEntries, he])) ?_, ?_⟩
    · intro d h1 h2
      rw [hrel d h1 (by omega)]
      simp only [opsEntries, List.filterMap_append]
      rw [filterMap_sel_nil (opsEntries_parents p past _ r), List.append_nil]
      · rintro rfl; have := hp d rfl; omega
      · intro d' hd; cases hd; left; rw [opsNode_next]; omega
    · have := globEs p past (opsNode p past next n c).2.2 r
        (by intro d hd; have := hp d hd; rw [opsNode_next]; omega)
        (fun x hx => hO x (by simp [opsEntries, hx])) (fun e he => hDs e (by simp [opsEntries, he]))
        (by
          intro d h1 h2
          rw [opsNode_next] at h1 h2
          rw [hrel d (by omega) (by omega)]
          simp only [opsEntries, List.filterMap_append]
          rw [filterMap_sel_nil (opsNode_parents p past next n c), List.nil_append]
          · rintro rfl; have := hp d rfl; omega
          · intro d' hd; cases hd; right; omega)
      rwa [opsNode_next] at this
end
end

end Mochi.Git
