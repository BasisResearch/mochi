import Mochi.Impl.Fast.Proof.CompactFlat

/-!
# Later ops on a compacted snapshot (C11): `CFLApplyAgree`

Later ops behind the horizon, applied to the compacted fast snapshot and to the
compacted graph, keep the two in step. `GraphAgree` alone does not carry over a
delete: whether a delete kills an edge depends on the edge's creator, which a
triple forgets. So the simulation keeps, per edge, its *kill class*: the later
deletes of its target that saw its creator (`kap`). On a kept edge the fast and
the spec creator are the same op; on a pseudo-edge both are last hops out of
removed lines, which every later delete of the target saw (`kap_lastHop`), so
the representative a merge kept does not matter.

* `FI`: bookkeeping of the fast snapshot (index, `has`, creators, dead keys,
  one target per key, deletes).
* `JR R`: the lines agree, as many edges, and the edges as (source, target,
  dead flag, kill class over the remaining ops `R`) agree as sets.
* An insert adds the same two edges on both sides; a delete updates every
  edge by the same function of its quadruple (`qT`).
* The stored serial run stays the full run with the removed lines cut out
  (`lstep_filter`: inserting after a kept line commutes with the cut).
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines Mochi.Lines.Incr Mochi.Lines.Proof Mochi.Impl.LinesS

/-! ## Kill classes -/

/-- `o` deletes the line `b`. -/
def delOf (b : Anchor) (o : Op) : Bool := match o.raw with
  | .del x => b == .atom x
  | .ins _ _ => false

/-- The later deletes of `b` among `R` that saw the creator `c`. -/
def kap (R : List Op) (b : Anchor) (c : Nat) : List Op :=
  R.filter fun o => delOf b o && o.past.contains c

abbrev Quad := Anchor × Anchor × Bool × List Op

def quadF (R : List Op) (f : FL) : List Quad :=
  f.edgesRev.map fun fe => (fe.1, fe.2.1, f.deadE fe, kap R fe.2.1 fe.creator)

def quadG (R : List Op) (g : G) : List Quad :=
  g.edges.map fun e => (e.src, e.dst, g.dead e, kap R e.dst e.creator.id)

/-- A delete `o`, on an edge's quadruple. -/
def qT (o : Op) (q : Quad) : Quad := (q.1, q.2.1, q.2.2.1 || q.2.2.2.contains o, q.2.2.2.erase o)

theorem kap_cons_ins {o : Op} {u v : Anchor} (hr : o.raw = .ins u v) (R : List Op) (b : Anchor) (c : Nat) :
    kap (o :: R) b c = kap R b c := by
  simp [kap, List.filter_cons, delOf, hr]

theorem kap_mem {R : List Op} {b : Anchor} {c : Nat} {o' : Op} (h : o' ∈ kap R b c) : o' ∈ R :=
  (List.mem_filter.1 h).1

theorem qT_kap {o : Op} {x : OpId} (hr : o.raw = .del x) {R : List Op} (hR : o ∉ R) (a b : Anchor)
    (fl : Bool) (c : Nat) :
    qT o (a, b, fl, kap (o :: R) b c) = (a, b, fl || (b == .atom x && o.past.contains c), kap R b c) := by
  unfold qT
  by_cases hp : (b == .atom x && o.past.contains c) = true
  · have : kap (o :: R) b c = o :: kap R b c := by
      simp only [kap, List.filter_cons, delOf, hr]; rw [if_pos hp]
    rw [this, hp]; simp
  · have : kap (o :: R) b c = kap R b c := by
      simp only [kap, List.filter_cons, delOf, hr]; rw [if_neg hp]
    have hno : o ∉ kap R b c := fun h => hR (kap_mem h)
    have hc : (kap R b c).contains o = false := Bool.eq_false_iff.2 fun h => hno (List.contains_iff_mem.1 h)
    rw [this, hc, List.erase_of_not_mem hno, Bool.eq_false_iff.2 hp]

/-! ## The invariants -/

/-- Bookkeeping of a fast snapshot whose ops are `P`. -/
structure FI (E : Env) (P : List Op) (f : FL) : Prop where
  inc : IncOK f
  has : ∀ i, f.has.contains i = true ↔ i ∈ P.map (·.id)
  cr : ∀ fe ∈ f.edgesRev, fe.creator ∈ P.map (·.id)
  dk : ∀ k, f.dead.contains k = true → ∃ fe ∈ f.edgesRev, eKey fe = k
  kd : ∀ fe₁ ∈ f.edgesRev, ∀ fe₂ ∈ f.edgesRev, eKey fe₁ = eKey fe₂ → fe₁.2.1 = fe₂.2.1
  dels : ∀ y q, q ∈ f.dels.getD y [] → q ∈ P.map (·.id)

/-- The fast snapshot and the graph agree, with kill classes over `R`. -/
structure JR (R : List Op) (f : FL) (g : G) : Prop where
  verts : ∀ x, f.verts.contains x = true ↔ x ∈ g.verts
  len : f.edgesRev.length = g.edges.length
  quad : ∀ q, q ∈ quadF R f ↔ q ∈ quadG R g

/-- The stored run is the run of `P` with `Xl` cut out. -/
def OK (E : Env) (Xl : List Nat) (P : List Op) (ord : Option FL.OrdSt) : Prop :=
  ∃ st L, ord = some st ∧ (P.map (·.id)).foldlM (lstep E) [] = some L ∧
    OInv st (L.filter fun y => !Xl.contains y)

theorem eKey_creator {a b : FEdge} (h : eKey a = eKey b) : a.creator = b.creator := by
  unfold eKey at h; split at h <;> split at h <;> omega

theorem graphAgree_of {E : Env} {P : List Op} {f : FL} {g : G} (F : FI E P f) (J : JR [] f g) :
    GraphAgree f g := by
  have ht : ∀ t, t ∈ triF f ↔ t ∈ triG g := by
    rintro ⟨a, b, fl⟩
    have h := J.quad (a, b, fl, [])
    simpa [quadF, quadG, kap, triF, triG] using h
  obtain ⟨halive, hzombie⟩ := alive_zombie_of F.inc J.verts ht
  exact ⟨J.verts, ht, J.len, halive, hzombie⟩

/-! ## Facts about histories -/

/-- A last hop out of a removed line was seen by every later delete of its
target. -/
theorem lastHop_saw {ops pre : List Op} {o : Op} {Xl : List Nat} (hP : Hist (ops ++ pre ++ [o]))
    (hbo : ∀ x ∈ Xl, ∃ q ∈ ops ++ pre, q.raw = .del x ∧ q.id ∈ o.past) {h : Edge}
    (hh : h ∈ edges (ops ++ pre)) (hs : inX Xl h.src = true) {x : OpId} (hr : o.raw = .del x)
    (hd : h.dst = .atom x) : o.past.contains h.creator.id = true := by
  obtain ⟨-, -, -, hcl, -⟩ := hist_snoc_inv hP rfl
  have ho : o ∈ ops ++ pre ++ [o] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨-, u, v, -, hshape⟩ := mem_edges' hh
  rw [List.contains_iff_mem]
  rcases hshape with he | he
  · have : h.creator.id = x := by rw [he] at hd; exact Anchor.atom.inj hd
    rw [this]; exact (del_saw_ins hP o ho x hr).1
  · have hsrc : h.src = .atom h.creator.id := by rw [he]
    obtain ⟨y, hy, hyX⟩ := inX_true hs
    rw [hsrc] at hy
    have hy : h.creator.id = y := Anchor.atom.inj hy
    obtain ⟨q, hq, hqr, hqp⟩ := hbo y hyX
    have hyq : y ∈ q.past := (del_saw_ins hP q (List.mem_append_left _ hq) y hqr).1
    rw [hy]; exact hcl q hq hqp y hyq

/-- So its kill class is every later delete of its target. -/
theorem kap_lastHop {ops more : List Op} {Xl : List Nat} (hH : Hist (ops ++ more))
    (hX : ∀ x ∈ Xl, Behind ops more x) {h : Edge} (hh : h ∈ edges ops) (hs : inX Xl h.src = true) :
    kap more h.dst h.creator.id = more.filter (delOf h.dst) := by
  unfold kap
  refine List.filter_congr fun o ho => ?_
  cases hd : delOf h.dst o with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    unfold delOf at hd
    cases hr : o.raw with
    | ins _ _ => rw [hr] at hd; cases hd
    | del x =>
      rw [hr] at hd
      have hdx : h.dst = .atom x := beq_iff_eq.1 hd
      obtain ⟨pre, R', rfl⟩ := List.append_of_mem ho
      have hP : Hist (ops ++ pre ++ [o]) := hist_prefix (B := R') (by simpa using hH)
      refine lastHop_saw hP (fun y hy => ?_) (edges_mono (fun p hp => List.mem_append_left _ hp) hh) hs hr hdx
      obtain ⟨q, hq, hqr, hqp⟩ := hX y hy
      exact ⟨q, List.mem_append_left _ hq, hqr, hqp o ho⟩

/-! ## The serial run, cut -/

theorem split_first {y : Nat} : ∀ {L : List Nat}, y ∈ L → ∃ A B, L = A ++ y :: B ∧ y ∉ A
  | x :: L, h => by
    by_cases hxy : x = y
    · exact ⟨[], L, by rw [hxy]; rfl, List.not_mem_nil⟩
    · obtain ⟨A, B, hAB, hA⟩ := split_first ((List.mem_cons.1 h).resolve_left (Ne.symm hxy))
      exact ⟨x :: A, B, by rw [hAB]; rfl, fun h' => (List.mem_cons.1 h').elim (fun e => hxy e.symm) hA⟩

theorem insertAt_zero (c : Nat) (L : List Nat) : insertAt c 0 L = c :: L := by
  rw [Sound.insertAt_eq]; simp

theorem insertAt_filter {p : Nat → Bool} {c : Nat} (hc : p c = true) {u : Anchor}
    (hu : ∀ y, u = .atom y → p y = true) {L : List Nat} (huL : okU L u = true) :
    (insertAt c (posA L u) L).filter p = insertAt c (posA (L.filter p) u) (L.filter p) := by
  cases u with
  | start => simp only [posA, insertAt_zero, List.filter_cons, hc, if_true]
  | stop => cases huL
  | atom y =>
    have hy : y ∈ L := List.contains_iff_mem.1 huL
    have hpy := hu y rfl
    obtain ⟨A, B, rfl, hyA⟩ := split_first hy
    have hyA' : y ∉ A.filter p := fun h => hyA (List.mem_filter.1 h).1
    have e1 : (A ++ y :: B).filter p = A.filter p ++ y :: B.filter p := by
      rw [List.filter_append, List.filter_cons, if_pos hpy]
    simp only [posA, idx_head hyA, insertAt_succ_mid, e1, idx_head hyA']
    rw [List.filter_append, List.filter_cons, if_pos hpy, List.filter_cons, if_pos hc]

theorem lstep_filter {E : Env} {L L2 : List Nat} {i : Nat} {p : Nat → Bool} {oc : COp}
    (hoc : E.ops[i]? = some oc)
    (hins : ∀ u v, oc.raw = .ins u v →
      p oc.id = true ∧ (∀ y, u = .atom y → p y = true) ∧ (∀ y, v = .atom y → p y = true))
    (hdel : ∀ z, oc.raw = .del z → p z = true)
    (h : lstep E L i = some L2) : lstep E (L.filter p) i = some (L2.filter p) := by
  have hcF : ∀ y, p y = true → (L.filter p).contains y = L.contains y := fun y hy =>
    Bool.eq_iff_iff.2 (by rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]; simp [hy])
  unfold lstep at h ⊢
  rw [hoc] at h ⊢
  simp only at h ⊢
  cases hr : oc.raw with
  | ins u v =>
    rw [hr] at h
    simp only at h ⊢
    obtain ⟨hpc, hpu, hpv⟩ := hins u v hr
    split at h
    · cases h
    · rename_i hcL
      split at h
      · cases h
      · rename_i hok
        cases h
        have hU : okU (L.filter p) u = okU L u := by
          cases u with
          | atom y => exact hcF y (hpu y rfl)
          | _ => rfl
        have hV : okV (L.filter p) v = okV L v := by
          cases v with
          | atom y => exact hcF y (hpv y rfl)
          | _ => rfl
        rw [hcF _ hpc, if_neg hcL, hU, hV, if_neg hok]
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hok
        exact congrArg some (insertAt_filter hpc hpu hok.1).symm
  | del z =>
    rw [hr] at h
    simp only at h ⊢
    split at h
    · rename_i hz
      cases h
      rw [hcF _ (hdel z hr), if_pos hz]
    · cases h

theorem foldlM_prefix {f : List Nat → Nat → Option (List Nat)} {A B : List Nat} {b r : List Nat}
    (h : (A ++ B).foldlM f b = some r) : ∃ m, A.foldlM f b = some m ∧ B.foldlM f m = some r := by
  rw [List.foldlM_append] at h
  cases hA : A.foldlM f b with
  | none => rw [hA] at h; cases h
  | some m => rw [hA] at h; exact ⟨m, rfl, h⟩

/-! ## A step of the fast snapshot -/

section FStep
variable {E : Env} {ex : COp → Op} {P : List Op} {f : FL} (F : FI E P f) {o : Op} {oc : COp}
  (hm : Models E ex (P ++ [o])) (hoc : E.ops[o.id]? = some oc) (hexo : ex oc = o)
  (hfresh : o.id ∉ P.map (·.id)) (hhP : Hist P)

include hm hexo in
theorem oc_id : oc.id = o.id := by rw [← hm.id, hexo]

include hm hoc hexo in
theorem hb_creator {c : Nat} (hc : c ∈ P.map (·.id)) :
    (match E.ops[c]? with | some cc => E.hb cc oc | none => false) = o.past.contains c := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
  obtain ⟨cc, hcc, hccp⟩ := hm.look p (List.mem_append_left _ hp)
  rw [hcc]
  simp only
  rw [hm.hb _ _ cc oc hcc hoc (by rw [hccp]; exact List.mem_append_left _ hp)
    (by rw [hexo]; exact List.mem_append_right _ (List.mem_singleton_self _))]
  simp only [Lines.hb, hexo, hccp]

include F hm hoc hexo hfresh hhP in
/-- No delete present saw the new op. -/
theorem no_kill (e : FEdge) (t : FL) (htd : t.dels = f.dels) : ¬ killC E oc t e := by
  rintro ⟨y, -, h⟩
  rw [htd, List.any_eq_true] at h
  obtain ⟨q, hq, hh⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (F.dels y q hq)
  obtain ⟨qc, hqc, hqcp⟩ := hm.look p (List.mem_append_left _ hp)
  rw [hqc] at hh
  simp only at hh
  rw [hm.hb _ _ oc qc hoc hqc (by rw [hexo]; exact List.mem_append_right _ (List.mem_singleton_self _))
    (by rw [hqcp]; exact List.mem_append_left _ hp)] at hh
  simp only [Lines.hb, hexo, hqcp, List.contains_iff_mem] at hh
  exact hfresh ((hist_basic hhP).2.1 p hp _ hh)

section Ins
variable {u v : Anchor} (hr : oc.raw = .ins u v)

include hr in
theorem fins_eq : FL.step E oc f = FL.killIns E oc (FL.killIns E oc
    (FL.addEdge (FL.addEdge
      { f with opsRev := oc.id :: f.opsRev, has := f.has.insert oc.id, verts := f.verts.insert oc.id }
      (u, .atom oc.id, oc.id, false)) (.atom oc.id, v, oc.id, true))
    (u, .atom oc.id, oc.id, false)) (.atom oc.id, v, oc.id, true) := by
  unfold FL.step; rw [hr]

include hr in
theorem fins_edges : (FL.step E oc f).edgesRev =
    (.atom oc.id, v, oc.id, true) :: (u, .atom oc.id, oc.id, false) :: f.edgesRev := by
  rw [fins_eq hr]; simp only [killIns_edgesRev, addEdge_edgesRev]

include hr in
theorem fins_verts (y : Nat) : (FL.step E oc f).verts.contains y = (oc.id == y || f.verts.contains y) := by
  rw [fins_eq hr]; simp only [killIns_verts, addEdge_verts]; exact nat_set_contains_insert

include hr in
theorem fins_dels : (FL.step E oc f).dels = f.dels := by
  rw [fins_eq hr]; simp only [killIns_dels, addEdge_dels]

include hr in
theorem fins_dead (hnk : ∀ e t, t.dels = f.dels → ¬ killC E oc t e) (k : Nat) :
    (FL.step E oc f).dead.contains k = f.dead.contains k := by
  rw [fins_eq hr]
  apply Bool.eq_iff_iff.2
  rw [killIns_dead, killIns_dead, addEdge_dead, addEdge_dead]
  constructor
  · rintro ((h | ⟨-, h⟩) | ⟨-, h⟩)
    · exact h
    · exact absurd h (hnk _ _ (by simp only [addEdge_dels]))
    · exact absurd h (hnk _ _ (by simp only [killIns_dels, addEdge_dels]))
  · intro h; exact .inl (.inl h)

include F hr in
theorem fins_inc : IncOK (FL.step E oc f) := by
  intro y fe
  rw [fins_eq hr]
  simp only [killIns_inc, killIns_edgesRev]
  rw [addEdge_inc, addEdge_inc, addEdge_edgesRev, addEdge_edgesRev]
  show (fe ∈ f.inc.getD y [] ∨ _) ∨ _ ↔ _
  rw [F.inc y fe]
  simp only [List.mem_cons]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩)
    · exact ⟨.inr (.inr h1), h2⟩
    · exact ⟨.inr (.inl rfl), h⟩
    · exact ⟨.inl rfl, h⟩
  · rintro ⟨rfl | rfl | h1, h2⟩
    · exact .inr ⟨rfl, h2⟩
    · exact .inl (.inr ⟨rfl, h2⟩)
    · exact .inl (.inl ⟨h1, h2⟩)

include F hm hoc hexo hfresh hhP hr in
theorem fi_ins : FI E (P ++ [o]) (FL.step E oc f) := by
  have hid := oc_id hm hexo
  have hnk : ∀ e t, t.dels = f.dels → ¬ killC E oc t e := fun e t h => no_kill F hm hoc hexo hfresh hhP e t h
  have hids : ∀ i, i ∈ (P ++ [o]).map (·.id) ↔ i ∈ P.map (·.id) ∨ i = o.id := by simp
  have hnew : ∀ fe ∈ f.edgesRev, ∀ e : FEdge, e.creator = oc.id → eKey fe ≠ eKey e := by
    intro fe hfe e hc hk'
    have := eKey_creator hk'
    exact hfresh (by rw [← hid, ← hc, ← this]; exact F.cr fe hfe)
  refine ⟨fins_inc F hr, fun i => ?_, fun fe hfe => ?_, fun k hk => ?_, fun fe₁ h₁ fe₂ h₂ hk => ?_,
    fun y q hq => ?_⟩
  · rw [step_has, nat_set_contains_insert, Bool.or_eq_true, beq_iff_eq, F.has, hids, hid]
    exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
  · rw [fins_edges hr] at hfe
    rw [hids]
    rcases List.mem_cons.1 hfe with rfl | hfe
    · exact .inr hid
    · rcases List.mem_cons.1 hfe with rfl | hfe
      · exact .inr hid
      · exact .inl (F.cr fe hfe)
  · rw [fins_dead hr hnk] at hk
    obtain ⟨fe, hfe, rfl⟩ := F.dk k hk
    exact ⟨fe, by rw [fins_edges hr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfe), rfl⟩
  · rw [fins_edges hr] at h₁ h₂
    rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · rfl
    · rcases List.mem_cons.1 h₂ with rfl | h₂
      · simp [eKey, FEdge.creator] at hk
      · exact absurd hk.symm (hnew _ h₂ _ rfl)
    · rcases List.mem_cons.1 h₁ with rfl | h₁
      · simp [eKey, FEdge.creator] at hk
      · exact absurd hk (hnew _ h₁ _ rfl)
    · rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
      · rfl
      · exact absurd hk.symm (hnew _ h₂ _ rfl)
      · exact absurd hk (hnew _ h₁ _ rfl)
      · exact F.kd _ h₁ _ h₂ hk
  · rw [fins_dels hr] at hq; rw [hids]; exact .inl (F.dels y q hq)

theorem gdead_kills {g : G} (V : List OpId) (Es : List Edge) (e : Edge) :
    G.dead ⟨V, Es, g.kills⟩ e = g.dead e := rfl

include F hm hoc hexo hfresh hhP hr in
theorem jr_ins {R' : List Op} {g : G} (J : JR (o :: R') f g) (hor : o.raw = .ins u v)
    (hnot : ∀ e ∈ g.edges, e.dst ≠ .atom o.id ∧ e.src ≠ .atom o.id)
    (hk : ∀ k ∈ g.kills, k.1 ∈ g.edges) :
    JR R' (FL.step E oc f) ⟨g.verts ++ [o.id], g.edges ++ [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩], g.kills⟩ := by
  have hid := oc_id hm hexo
  have hnk : ∀ e t, t.dels = f.dels → ¬ killC E oc t e := fun e t h => no_kill F hm hoc hexo hfresh hhP e t h
  have hdF : ∀ fe, (FL.step E oc f).deadE fe = f.deadE fe := fun fe => fins_dead hr hnk (eKey fe)
  have hnewF : ∀ fe : FEdge, fe.creator = oc.id → f.deadE fe = false := by
    intro fe hc
    apply Bool.eq_false_iff.2; intro h
    obtain ⟨fe', hfe', hk'⟩ := F.dk _ h
    exact hfresh (by rw [← hid, ← hc, ← eKey_creator hk']; exact F.cr fe' hfe')
  have hnewG : ∀ e : Edge, (e.dst = .atom o.id ∨ e.src = .atom o.id) → g.dead e = false := by
    intro e he
    apply Bool.eq_false_iff.2; intro h
    obtain ⟨k, hk', hke⟩ := dead_iff_mem.1 h
    have := hnot _ (hk k hk')
    rw [hke] at this
    rcases he with he | he
    · exact this.1 he
    · exact this.2 he
  have hkapN : ∀ b c, kap (o :: R') b c = kap R' b c := kap_cons_ins hor R'
  have n1d : f.deadE (u, .atom o.id, o.id, false) = false := hnewF _ hid.symm
  have n2d : f.deadE (.atom o.id, v, o.id, true) = false := hnewF _ hid.symm
  refine ⟨fun y => ?_, ?_, fun q => ?_⟩
  · rw [fins_verts hr, Bool.or_eq_true, beq_iff_eq, J.verts, List.mem_append, List.mem_singleton, hid]
    exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
  · rw [fins_edges hr]; simp [J.len]
  · have e1 : quadF R' (FL.step E oc f) = (.atom o.id, v, false, kap R' v o.id) ::
        (u, .atom o.id, false, kap R' (.atom o.id) o.id) :: quadF (o :: R') f := by
      simp only [quadF, fins_edges hr, List.map_cons, hdF, n1d, n2d, hkapN, FEdge.creator, hid]
    have e2 : quadG R' ⟨g.verts ++ [o.id], g.edges ++ [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩], g.kills⟩ =
        quadG (o :: R') g ++ [(u, .atom o.id, false, kap R' (.atom o.id) o.id),
          (.atom o.id, v, false, kap R' v o.id)] := by
      simp only [quadG, List.map_append, List.map_cons, List.map_nil, gdead_kills, hkapN,
        hnewG ⟨u, .atom o.id, o⟩ (.inl rfl), hnewG ⟨.atom o.id, v, o⟩ (.inr rfl)]
    rw [e1, e2, List.mem_cons, List.mem_cons, J.quad, List.mem_append, List.mem_cons, List.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl h
    · rintro (h | h | h)
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl h

end Ins

section Del
variable {x : OpId} (hr : oc.raw = .del x)

include hr in
theorem fdel_eq : FL.step E oc f =
    { f with
      opsRev := oc.id :: f.opsRev
      has := f.has.insert oc.id
      dels := f.dels.insert x (oc.id :: f.dels.getD x [])
      dead := ((f.inc.getD x []).filter fun e => match E.ops[e.creator]? with
        | some c => E.hb c oc
        | none => false).foldl (fun d e => d.insert (eKey e)) f.dead } := by
  unfold FL.step; rw [hr]; rfl

include hr in
theorem fdel_edges : (FL.step E oc f).edgesRev = f.edgesRev := by rw [fdel_eq hr]
include hr in
theorem fdel_verts : (FL.step E oc f).verts = f.verts := by rw [fdel_eq hr]
include hr in
theorem fdel_inc : (FL.step E oc f).inc = f.inc := by rw [fdel_eq hr]

include hr in
theorem fdel_dels (y q : Nat) : q ∈ (FL.step E oc f).dels.getD y [] ↔ (x = y ∧ q = oc.id) ∨ q ∈ f.dels.getD y [] := by
  rw [fdel_eq hr]
  simp only
  rw [nat_map_getD_insert]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

include hr in
theorem fdel_dead (k : Nat) : (FL.step E oc f).dead.contains k = true ↔
    f.dead.contains k = true ∨ ∃ e ∈ (f.inc.getD x []).filter (fun e => match E.ops[e.creator]? with
        | some c => E.hb c oc
        | none => false), eKey e = k := by
  rw [fdel_eq hr]; exact foldl_insert_contains

include F hm hoc hexo hr in
theorem fdel_deadE {fe : FEdge} (hfe : fe ∈ f.edgesRev) :
    (FL.step E oc f).deadE fe = (f.deadE fe || (fe.2.1 == .atom x && o.past.contains fe.creator)) := by
  unfold FL.deadE
  apply Bool.eq_iff_iff.2
  rw [fdel_dead hr, Bool.or_eq_true]
  apply or_congr Iff.rfl
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hk⟩
    obtain ⟨he, hp⟩ := List.mem_filter.1 he
    obtain ⟨he, hd⟩ := (F.inc x e).1 he
    rw [hb_creator hm hoc hexo (F.cr e he)] at hp
    have hdst := F.kd e he fe hfe hk
    have hcr := eKey_creator hk
    exact ⟨hdst.symm.trans hd, by rw [← hcr]; exact hp⟩
  · intro h
    refine ⟨fe, List.mem_filter.2 ⟨(F.inc x fe).2 ⟨hfe, h.1⟩, ?_⟩, rfl⟩
    rw [hb_creator hm hoc hexo (F.cr fe hfe)]; exact h.2

include F hm hoc hexo hr in
theorem fi_del : FI E (P ++ [o]) (FL.step E oc f) := by
  have hid := oc_id hm hexo
  have hids : ∀ i, i ∈ (P ++ [o]).map (·.id) ↔ i ∈ P.map (·.id) ∨ i = o.id := by simp
  refine ⟨fun y fe => ?_, fun i => ?_, fun fe hfe => ?_, fun k hk => ?_, fun fe₁ h₁ fe₂ h₂ hk => ?_,
    fun y q hq => ?_⟩
  · rw [fdel_inc hr, fdel_edges hr]; exact F.inc y fe
  · rw [step_has, nat_set_contains_insert, Bool.or_eq_true, beq_iff_eq, F.has, hids, hid]
    exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
  · rw [fdel_edges hr] at hfe; rw [hids]; exact .inl (F.cr fe hfe)
  · rw [fdel_dead hr] at hk
    rw [fdel_edges hr]
    rcases hk with hk | ⟨e, he, rfl⟩
    · exact F.dk k hk
    · exact ⟨e, ((F.inc x e).1 (List.mem_filter.1 he).1).1, rfl⟩
  · rw [fdel_edges hr] at h₁ h₂; exact F.kd _ h₁ _ h₂ hk
  · rw [fdel_dels hr] at hq; rw [hids]
    rcases hq with ⟨-, rfl⟩ | hq
    · exact .inr hid
    · exact .inl (F.dels y q hq)

theorem gdel_dead {g : G} {o : Op} {x : OpId} {e : Edge} (he : e ∈ g.edges) :
    G.dead ⟨g.verts, g.edges, g.kills ++ (g.edges.filter fun e => e.dst == .atom x &&
        Mochi.Lines.hb e.creator o).map (·, o.id)⟩ e =
      (g.dead e || (e.dst == .atom x && o.past.contains e.creator.id)) := by
  unfold G.dead
  rw [List.any_append]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [List.any_map, List.any_eq_true, List.mem_filter, Function.comp, beq_iff_eq, Lines.hb]
  constructor
  · rintro ⟨e', ⟨-, hp⟩, rfl⟩; exact hp
  · intro h; exact ⟨e, ⟨he, h⟩, rfl⟩

include F hm hoc hexo hr in
theorem jr_del {R' : List Op} {g : G} (J : JR (o :: R') f g) (hor : o.raw = .del x) (hoR : o ∉ R') :
    JR R' (FL.step E oc f)
      ⟨g.verts, g.edges, g.kills ++ (g.edges.filter fun e => e.dst == .atom x &&
        Mochi.Lines.hb e.creator o).map (·, o.id)⟩ := by
  refine ⟨fun y => ?_, ?_, fun q => ?_⟩
  · rw [fdel_verts hr]; exact J.verts y
  · rw [fdel_edges hr]; exact J.len
  · have e1 : quadF R' (FL.step E oc f) = (quadF (o :: R') f).map (qT o) := by
      unfold quadF
      rw [fdel_edges hr, List.map_map]
      refine List.map_congr_left fun fe hfe => ?_
      simp only [Function.comp_apply, qT_kap hor hoR, fdel_deadE F hm hoc hexo hr hfe]
    have e2 : quadG R' ⟨g.verts, g.edges, g.kills ++ (g.edges.filter fun e => e.dst == .atom x &&
        Mochi.Lines.hb e.creator o).map (·, o.id)⟩ = (quadG (o :: R') g).map (qT o) := by
      unfold quadG
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp_apply, qT_kap hor hoR, gdel_dead (g := g) he]
    rw [e1, e2]
    simp only [List.mem_map]
    constructor
    · rintro ⟨q0, hq0, rfl⟩; exact ⟨q0, (J.quad q0).1 hq0, rfl⟩
    · rintro ⟨q0, hq0, rfl⟩; exact ⟨q0, (J.quad q0).2 hq0, rfl⟩

end Del

end FStep

/-! ## Flattening over the cut run -/

theorem flattenL_sim {Q : List Op} {Xl : List Nat} (hQ : Hist Q) {g : G} (S : Sim Xl (canon Q) g)
    {st : State} (hst : placeRun Q [] = some st) (d : Doc) :
    flattenL g (st.ids.filter fun y => !Xl.contains y) = some d ↔ g.Denotes d := by
  obtain ⟨st0, hst0, hfn, hids, hfwd⟩ := placeRun_hist hQ
  rw [hst] at hst0
  obtain rfl := Option.some.inj hst0
  have hnd : st.ids.Nodup := ids_nodup_of_full hfn
  have hrk0 : ranked (canon Q) st.full = true := by
    refine ranked_iff.2 ⟨hfn, fun e he => ?_⟩
    have hs := hfwd e he
    exact ⟨hs.subset (by simp), hs.subset (by simp), Sound.idxOf_lt_of_sublist hfn hs⟩
  refine ⟨flattenL_sound, fun hd => flattenL_complete hd ?_ ?_⟩
  · refine ranked_iff.2 ⟨Sound.full_nodup (hnd.filter _), fun e he => ?_⟩
    obtain ⟨hs1, hd1, hr, -⟩ := S.sound e he
    obtain ⟨-, hb, hlt⟩ := reach_ranked hrk0 hr
    have hsub : [e.src, e.dst].Sublist (full st.ids) := pair_sublist_of_idx hb hlt
    have hsub' := hsub.filter (fun a => !inX Xl a)
    rw [full_filter] at hsub'
    have hpair : [e.src, e.dst].filter (fun a => !inX Xl a) = [e.src, e.dst] := by
      simp [hs1, hd1]
    rw [hpair] at hsub'
    exact ⟨hsub'.subset (by simp), hsub'.subset (by simp),
      Sound.idxOf_lt_of_sublist (Sound.full_nodup (hnd.filter _)) hsub'⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := (S.verts x).1 hx
    refine List.mem_filter.2 ⟨(hids x).2 hx1, ?_⟩
    simpa using hx2

/-! ## The initial state -/

theorem nmap_filter_getD' {β} (t : NMap (List β)) (f : Nat → List β → Bool) (k : Nat) :
    (t.filter f).getD k [] = if f k (t.getD k []) then t.getD k [] else [] := by
  rw [Std.TreeMap.getD_filter]
  simp only [Std.TreeMap.getKey_eq]
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases h : t[k]? <;> simp [Option.pfilter] <;> split <;> rfl

section Init
variable {E : Env} {ex : COp → Op} {ops : List Op} (Xl : List Nat) (hh : Hist ops) (hm : Models E ex ops)
include hh hm

/-- A pseudo-edge stands on its last hop: an edge of the snapshot out of a
removed line, with its target, creator and key. -/
theorem cps_hop {fe : FEdge} (hfe : fe ∈ CA.cPs Xl (canonF E ops)) :
    ∃ h ∈ (canonF E ops).edgesRev, inX Xl (toE E ex h).src = true ∧ h.2.1 = fe.2.1 ∧
      h.creator = fe.creator ∧ eKey h = eKey fe := by
  have hfacts := CA.cPs_facts Xl (canonF E ops)
  obtain ⟨e, he, x, hx, h, hhx, rfl⟩ := hfacts.2.1 fe hfe
  obtain ⟨-, hc⟩ := List.mem_filter.1 he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  rw [CA.inXS_eq, CA.inXS_eq] at hc
  have hxl : x ∈ Xl := by rw [hx, inX_atom] at hc; exact hc.2
  obtain ⟨y, -, hy⟩ := (CA.cR_iff Xl _ hxl h).1 hhx
  obtain ⟨hy, -⟩ := List.mem_filter.1 hy
  rw [outX_get, List.mem_reverse, List.mem_filter] at hy
  obtain ⟨hy, hsrc⟩ := hy
  simp only [srcIn, Bool.and_eq_true, beq_iff_eq] at hsrc
  refine ⟨h, hy, ?_, rfl, rfl, rfl⟩
  show inX Xl h.1 = true
  rw [hsrc.1, inX_atom]; exact (CA.cX_mem Xl y).1 hsrc.2

theorem canonF_creators {h : FEdge} (hh' : h ∈ (canonF E ops).edgesRev) : h.creator ∈ (canonF E ops).ops := by
  obtain ⟨c, hc, o, u, v, -, -, hfe⟩ := ((ctx_canonF hh hm).cons.edges h).1 hh'
  rcases hfe with rfl | rfl <;> exact hc

theorem fi_init : FI E ops ((canonF E ops).compact Xl) := by
  have C := ctx_canonF hh hm
  have hops := canonF_ops hh hm
  have hl : IdOK E (canonF E ops).ops := hops ▸ hm.idOK
  have hsc : canonF E ops = FL.apply E (canonF E ops).ops FL.empty := by
    unfold canonF; exact apply_canon hm.idOK
  have hhas := hasOK_of_canon hl hsc
  have hkeep : ∀ fe ∈ CA.cKeep Xl (canonF E ops), fe ∈ (canonF E ops).edgesRev :=
    fun fe h => (List.mem_filter.1 h).1
  refine ⟨compact_inc Xl _, fun i => ?_, fun fe hfe => ?_, fun k hk => ?_, fun fe₁ h₁ fe₂ h₂ hk => ?_,
    fun y q hq => ?_⟩
  · show (canonF E ops).has.contains i = true ↔ _
    rw [hhas, hops]
  · rw [CA.edgesRev_eq] at hfe
    rw [← hops]
    rcases List.mem_append.1 hfe with hfe | hfe
    · obtain ⟨h, hh', -, -, hc, -⟩ := cps_hop Xl hh hm hfe
      rw [← hc]; exact canonF_creators hh hm hh'
    · exact canonF_creators hh hm (hkeep fe hfe)
  · rw [CA.dead_eq', nset_filter_contains, Bool.and_eq_true] at hk
    obtain ⟨-, hk⟩ := hk
    unfold CA.cKeys at hk
    rw [foldl_insert_contains] at hk
    rcases hk with hk | hk
    · simp at hk
    · rw [CA.edgesRev_eq]; exact hk
  · have base : ∀ fe ∈ ((canonF E ops).compact Xl).edgesRev,
        ∃ b ∈ (canonF E ops).edgesRev, eKey fe = eKey b ∧ fe.2.1 = b.2.1 := by
      intro fe hfe
      rw [CA.edgesRev_eq] at hfe
      rcases List.mem_append.1 hfe with hfe | hfe
      · obtain ⟨h, hh', -, hd, -, hk'⟩ := cps_hop Xl hh hm hfe
        exact ⟨h, hh', hk'.symm, hd.symm⟩
      · exact ⟨fe, hkeep fe hfe, rfl, rfl⟩
    obtain ⟨b₁, hb₁, hk₁, hd₁⟩ := base fe₁ h₁
    obtain ⟨b₂, hb₂, hk₂, hd₂⟩ := base fe₂ h₂
    have := eKey_inj C hb₁ hb₂ (hk₁.symm.trans (hk.trans hk₂))
    rw [hd₁, hd₂, this]
  · have hq' : q ∈ ((canonF E ops).dels.filter fun y _ => !(CA.cX Xl).contains y).getD y [] := hq
    rw [nmap_filter_getD'] at hq'
    split at hq'
    · rw [← hops]; exact ((C.cons.dels y q).1 hq').1
    · cases hq'

theorem jr_init {more : List Op} (hH : Hist (ops ++ more)) (hX : ∀ x ∈ Xl, Dead ops x ∧ Behind ops more x) :
    JR more ((canonF E ops).compact Xl) (G.compact Xl (canon ops)) := by
  have hA := compact_agree E ex ops Xl hh hm (fun x hx => (hX x hx).1)
  have C := ctx_canonF hh hm
  have S := compact_sim hh (fun x hx => (hX x hx).1)
  have hbeh : ∀ x ∈ Xl, Behind ops more x := fun x hx => (hX x hx).2
  have hdead : ∀ e₁ ∈ (canon ops).edges, ∀ e₂ ∈ (canon ops).edges, e₁.dst = e₂.dst → e₁.creator = e₂.creator →
      (canon ops).dead e₁ = (canon ops).dead e₂ := fun _ h1 _ h2 hd hc => canon_dead_same h1 h2 hd hc
  have hk : ∀ k ∈ (canon ops).kills, k.1 ∈ (canon ops).edges := canon_kills
  have hdE : ∀ fe ∈ ((canonF E ops).compact Xl).edgesRev,
      ((canonF E ops).compact Xl).deadE fe = (canonF E ops).deadE fe := by
    intro fe hfe
    unfold FL.deadE
    rw [CA.dead_eq', nset_filter_contains]
    have : (CA.cKeys Xl (canonF E ops)).contains (eKey fe) = true :=
      foldl_insert_contains.2 (.inr ⟨fe, hfe, rfl⟩)
    rw [this, Bool.and_true]
  -- kill class of a pseudo-edge, fast side
  have kF : ∀ fe ∈ CA.cPs Xl (canonF E ops), kap more fe.2.1 fe.creator = more.filter (delOf fe.2.1) := by
    intro fe hp
    obtain ⟨h, hh', hsrc, hd, hc, -⟩ := cps_hop Xl hh hm hp
    have he := (cedge_iff hh hm (toE E ex h)).2 ⟨h, hh', rfl⟩
    have := kap_lastHop hH hbeh he hsrc
    have e1 : (toE E ex h).dst = fe.2.1 := hd
    have e2 : (toE E ex h).creator.id = fe.creator := by
      show (xop E ex h.creator).id = _
      rw [xop_id C (canonF_creators hh hm hh'), hc]
    rw [e1, e2] at this
    exact this
  -- kill class of a pseudo-edge, graph side
  have kG : ∀ qq ∈ mergePseudo (canon ops) (pseudoAll (canon ops) Xl),
      kap more qq.1.dst qq.1.creator.id = more.filter (delOf qq.1.dst) := by
    intro qq hqq
    obtain ⟨hq2, hqd, hqc, -, hq2s, -, -⟩ := pseudo_facts (mem_merge hqq)
    rw [hqc, hqd]; exact kap_lastHop hH hbeh hq2 hq2s
  have hpe : ∀ qq ∈ mergePseudo (canon ops) (pseudoAll (canon ops) Xl),
      qq.1 ∈ (G.compact Xl (canon ops)).edges := fun qq hqq => by
    show qq.1 ∈ (canon ops).edges.filter _ ++ (mergePseudo _ _).map (·.1)
    exact List.mem_append_right _ (List.mem_map_of_mem hqq)
  refine ⟨hA.1, hA.2.2.1, fun q => ?_⟩
  unfold quadF quadG
  simp only [List.mem_map]
  constructor
  · rintro ⟨fe, hfe, rfl⟩
    rw [hdE fe hfe]
    have hfe' := hfe
    rw [CA.edgesRev_eq] at hfe'
    rcases List.mem_append.1 hfe' with hp | hkp
    · have ht : CA.triFE (canonF E ops) fe ∈ (CA.cPs Xl (canonF E ops)).map (CA.triFE (canonF E ops)) :=
        List.mem_map_of_mem hp
      rw [ps_tri (E := E) (ex := ex) Xl hh hm, ← merge_tri] at ht
      obtain ⟨qq, hqq, hqt⟩ := List.mem_map.1 ht
      simp only [triP, CA.triFE, Prod.mk.injEq] at hqt
      obtain ⟨h1, h2, h3⟩ := hqt
      refine ⟨qq.1, hpe qq hqq, ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨h1, h2, by rw [compact_dead_pseudo hdead hk hqq]; exact h3, ?_⟩
      rw [kG qq hqq, kF fe hp, h2]
    · obtain ⟨hk0, hkc⟩ := List.mem_filter.1 hkp
      simp only [Bool.and_eq_true, Bool.not_eq_true', CA.inXS_eq] at hkc
      have he := (cedge_iff hh hm (toE E ex fe)).2 ⟨fe, hk0, rfl⟩
      obtain ⟨hin, hdd⟩ := S.keep _ he hkc.1 hkc.2
      refine ⟨toE E ex fe, hin, ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨rfl, rfl, by rw [hdd, cdead hh hm hk0], ?_⟩
      show kap more fe.2.1 (xop E ex fe.creator).id = kap more fe.2.1 fe.creator
      rw [xop_id C (canonF_creators hh hm hk0)]
  · rintro ⟨e, he, rfl⟩
    change e ∈ (canon ops).edges.filter (fun e => !inX Xl e.src && !inX Xl e.dst) ++
      (mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).map (·.1) at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨he0, hc⟩ := List.mem_filter.1 he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨fe, hfe, rfl⟩ := (cedge_iff hh hm _).1 he0
      have hfk : fe ∈ ((canonF E ops).compact Xl).edgesRev := by
        rw [CA.edgesRev_eq]
        refine List.mem_append_right _ (List.mem_filter.2 ⟨hfe, ?_⟩)
        simp only [CA.inXS_eq]
        simp only [toE] at hc
        simp [hc.1, hc.2]
      refine ⟨fe, hfk, ?_⟩
      obtain ⟨-, hdd⟩ := S.keep _ he0 hc.1 hc.2
      simp only [Prod.mk.injEq]
      refine ⟨rfl, rfl, by rw [hdE fe hfk, hdd, cdead hh hm hfe], ?_⟩
      show kap more fe.2.1 fe.creator = kap more fe.2.1 (xop E ex fe.creator).id
      rw [xop_id C (canonF_creators hh hm hfe)]
    · obtain ⟨qq, hqq, rfl⟩ := List.mem_map.1 he
      have ht : triP (canon ops) qq ∈ (mergePseudo (canon ops) (pseudoAll (canon ops) Xl)).map (triP (canon ops)) :=
        List.mem_map_of_mem hqq
      rw [merge_tri, ← ps_tri (E := E) (ex := ex) Xl hh hm] at ht
      obtain ⟨fe, hp, hft⟩ := List.mem_map.1 ht
      simp only [triP, CA.triFE, Prod.mk.injEq] at hft
      obtain ⟨h1, h2, h3⟩ := hft
      have hfk : fe ∈ ((canonF E ops).compact Xl).edgesRev := by
        rw [CA.edgesRev_eq]; exact List.mem_append_left _ hp
      refine ⟨fe, hfk, ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨h1, h2, by rw [hdE fe hfk, compact_dead_pseudo hdead hk hqq]; exact h3, ?_⟩
      rw [kG qq hqq, kF fe hp, h2]

theorem ok_init {L0 : List Nat} (hL0 : (ops.map (·.id)).foldlM (lstep E) [] = some L0) :
    OK E Xl ops ((CFL.ofFL E (canonF E ops)).compact Xl).ord := by
  have hops := canonF_ops hh hm
  rcases fold_sim (E := E) (l := (canonF E ops).ops) oinv_init with ⟨-, h2⟩ | ⟨st', L', h1, h2, h3⟩
  · rw [hops, hL0] at h2; cases h2
  · rw [hops, hL0] at h2
    obtain rfl := Option.some.inj h2
    refine ⟨FL.compactOrd Xl st', L0, ?_, hL0, ?_⟩
    · show ((canonF E ops).ops.foldlM (FL.ordStep E) {}).map (FL.compactOrd Xl) = _
      rw [h1]; rfl
    · have e : FL.compactOrd Xl st' = FL.ofList (L0.filter fun y => !(CA.cX Xl).contains y) := by
        show FL.ofList ((FL.ordList st').toList.filter fun y => !(CA.cX Xl).contains y) = _
        rw [ordList_of_oinv h3, List.toList_toArray]
      have hf : (L0.filter fun y => !(CA.cX Xl).contains y) = L0.filter fun y => !Xl.contains y :=
        List.filter_congr fun y _ => by rw [cX_contains]
      rw [e, hf]
      exact ofList_oinv (h3.2.2.1.filter _)

end Init

/-! ## Later ops -/

theorem not_contains_of {Xl : List Nat} {y : Nat} (hy : y ∉ Xl) : (!Xl.contains y) = true := by
  rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 fun h => hy (List.contains_iff_mem.1 h)

theorem apply_ind {E : Env} {ex : COp → Op} {ops more : List Op} {Xl : List Nat}
    (hH : Hist (ops ++ more)) (hM : Models E ex (ops ++ more))
    (hX : ∀ x ∈ Xl, Dead ops x ∧ Behind ops more x)
    {Lf : List Nat} (hrun : ((ops ++ more).map (·.id)).foldlM (lstep E) [] = some Lf) :
    ∀ (R pre : List Op), more = pre ++ R → ∀ (c : CFL) (g : G),
      Sim Xl (canon (ops ++ pre)) g → FI E (ops ++ pre) c.fl → JR R c.fl g → OK E Xl (ops ++ pre) c.ord →
      ∃ g', g.applyAll R = some g' ∧ Sim Xl (canon (ops ++ more)) g' ∧
        FI E (ops ++ more) (c.apply E (R.map (·.id))).fl ∧ JR [] (c.apply E (R.map (·.id))).fl g' ∧
        OK E Xl (ops ++ more) (c.apply E (R.map (·.id))).ord
  | [], pre, hmore, c, g, S, F, J, Ok => by
    rw [List.append_nil] at hmore
    subst hmore
    exact ⟨g, rfl, S, F, J, Ok⟩
  | o :: R', pre, hmore, c, g, S, F, J, Ok => by
    subst hmore
    have hP : Hist (ops ++ pre ++ [o]) := hist_prefix (B := R') (by simpa using hH)
    have hP0 : Hist (ops ++ pre) := hist_prefix hP
    obtain ⟨-, hfresh, -, -, -⟩ := hist_snoc_inv hP rfl
    have hsub : ∀ p ∈ ops ++ pre ++ [o], p ∈ ops ++ (pre ++ o :: R') := by
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with (hp | hp) | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr (.inl hp))
    have hmP : Models E ex (ops ++ pre ++ [o]) := hM.mono hsub
    obtain ⟨oc, hoc, hexo⟩ := hM.look o (hsub o (List.mem_append_right _ (List.mem_singleton_self _)))
    have hid : oc.id = o.id := by rw [← hM.id, hexo]
    have hraw : oc.raw = o.raw := by rw [← hM.raw, hexo]
    have hhas : c.fl.has.contains o.id = false := Bool.eq_false_iff.2 fun h => hfresh ((F.has _).1 h)
    have hcs : c.apply E ((o :: R').map (·.id)) =
        CFL.apply E (R'.map (·.id)) ⟨FL.step E oc c.fl, c.ord.bind fun st => FL.ordStep E st o.id⟩ := by
      unfold CFL.apply
      simp only [List.map_cons, List.foldl_cons, hhas, hoc, Bool.false_eq_true, if_false, ite_false]
    -- the horizon and the new op
    have hXins : ∀ x ∈ Xl, x ∈ inserted ops := fun x hx => (hX x hx).1.1
    have hbo : ∀ x ∈ Xl, ∃ q ∈ ops ++ pre, q.raw = .del x ∧ q.id ∈ o.past := by
      intro x hx
      obtain ⟨q, hq, hqr, hqp⟩ := (hX x hx).2
      exact ⟨q, List.mem_append_left _ hq, hqr,
        hqp o (List.mem_append_right _ (List.mem_cons_self ..))⟩
    have hnx : ∀ y ∈ Xl, (∀ u v, o.raw = .ins u v → u ≠ .atom y ∧ v ≠ .atom y) ∧
        (∀ z, o.raw = .del z → z ≠ y) := by
      intro y hy
      obtain ⟨q, hq, hqr, hqp⟩ := hbo y hy
      exact names_not hP hq hqr hqp
    have hoX : o.id ∉ Xl := fun h => by
      obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 (hXins _ h)
      exact hfresh (by rw [← hpid]; exact List.mem_map_of_mem (List.mem_append_left _ hp))
    -- the graph
    have hbeh1 : ∀ x ∈ Xl, ∃ q ∈ ops, q.raw = .del x ∧ ∀ o' ∈ [o], q.id ∈ o'.past := by
      intro x hx
      obtain ⟨q, hq, hqr, hqp⟩ := (hX x hx).2
      exact ⟨q, hq, hqr, fun o' ho' => by
        rw [List.mem_singleton.1 ho']; exact hqp o (List.mem_append_right _ (List.mem_cons_self ..))⟩
    obtain ⟨g1, hg1, S1⟩ := sim_fold hXins [o] pre g hP hbeh1 S
    have hap : apply o g = some g1 := by simpa [G.applyAll] using hg1
    have hoR : o ∉ R' := by
      intro hoR
      have hnd := (hist_basic hH).1
      rw [List.map_append, List.map_append, List.map_cons] at hnd
      have := (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.1
      exact (List.nodup_cons.1 this).1 (List.mem_map_of_mem hoR)
    -- the run
    obtain ⟨st, L, hst, hL, hoi⟩ := Ok
    have hrun' : ((ops ++ pre ++ [o]).map (·.id) ++ R'.map (·.id)).foldlM (lstep E) [] = some Lf := by
      rw [← List.map_append]; simpa using hrun
    obtain ⟨L2, hL2, -⟩ := foldlM_prefix hrun'
    have hL2' := hL2
    rw [List.map_append] at hL2'
    obtain ⟨Lb, hLb, hLc⟩ := foldlM_prefix hL2'
    rw [hL] at hLb
    obtain rfl := Option.some.inj hLb
    have hls : lstep E L o.id = some L2 := by simpa using hLc
    have hlf : lstep E (L.filter fun y => !Xl.contains y) o.id = some (L2.filter fun y => !Xl.contains y) := by
      refine lstep_filter hoc (fun u v hr => ⟨?_, fun y hy => ?_, fun y hy => ?_⟩) (fun z hr => ?_) hls
      · rw [hid]; exact not_contains_of hoX
      · exact not_contains_of fun hyX => ((hnx y hyX).1 u v (hraw ▸ hr)).1 hy
      · exact not_contains_of fun hyX => ((hnx y hyX).1 u v (hraw ▸ hr)).2 hy
      · exact not_contains_of fun hyX => (hnx z hyX).2 z (hraw ▸ hr) rfl
    have Ok1 : OK E Xl (ops ++ pre ++ [o]) (c.ord.bind fun st => FL.ordStep E st o.id) := by
      rw [hst]
      rcases ordStep_sim (E := E) hoi o.id with ⟨-, h2⟩ | ⟨st', L', h1, h2, h3⟩
      · rw [hlf] at h2; cases h2
      · rw [hlf] at h2
        obtain rfl := Option.some.inj h2
        exact ⟨st', L2, h1, hL2, h3⟩
    have key : FI E (ops ++ pre ++ [o]) (FL.step E oc c.fl) ∧ JR R' (FL.step E oc c.fl) g1 := by
      cases hor : o.raw with
      | ins u v =>
        have hrc : oc.raw = .ins u v := hraw.trans hor
        obtain ⟨-, -, -, rfl⟩ := apply_ins_inv hor hap
        refine ⟨fi_ins F hmP hoc hexo hfresh hP0 hrc,
          jr_ins F hmP hoc hexo hfresh hP0 hrc J hor (fun e he => ?_) S.kE'⟩
        have hv := S.eV' e he
        have hno : (canon (ops ++ pre)).has (.atom o.id) = false := by
          apply Bool.eq_false_iff.2; intro h
          obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 (canon_has.1 h)
          exact hfresh (by rw [← hpid]; exact List.mem_map_of_mem hp)
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h] at hv; rw [hv.2] at hno; cases hno
        · rw [h] at hv; rw [hv.1] at hno; cases hno
      | del x =>
        have hrc : oc.raw = .del x := hraw.trans hor
        obtain ⟨-, rfl⟩ := apply_del_inv hor hap
        exact ⟨fi_del F hmP hoc hexo hrc, jr_del F hmP hoc hexo hrc J hor hoR⟩
    obtain ⟨F1, J1⟩ := key
    obtain ⟨g', h1, h2, h3, h4, h5⟩ := apply_ind hH hM hX hrun R' (pre ++ [o]) (by simp)
      ⟨FL.step E oc c.fl, c.ord.bind fun st => FL.ordStep E st o.id⟩ g1
      (by simpa using S1) (by simpa using F1) J1 (by simpa using Ok1)
    refine ⟨g', ?_, h2, ?_⟩
    · unfold G.applyAll
      rw [List.foldlM_cons, hap]
      exact h1
    · rw [hcs]; exact ⟨h3, h4, h5⟩

/-- **Later ops on a compacted snapshot agree with the compacted graph, and
it flattens to what the whole history denotes.** -/
theorem cfl_apply_agree : CFLApplyAgree := by
  intro E ex ops more Xl d hH hM hX
  dsimp only
  have hh : Hist ops := hist_prefix hH
  have hm : Models E ex ops := hM.mono fun p hp => List.mem_append_left _ hp
  have hX0 : ∀ x ∈ Xl, Dead ops x := fun x hx => (hX x hx).1
  -- the full run
  obtain ⟨stF, hstF, hfnF, -, -⟩ := placeRun_hist hH
  have hxF : ((ops ++ more).map (·.id)).map (xop E ex) = ops ++ more := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (ops ++ more)]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨c, hc, hcp⟩ := hM.look p hp
    show xop E ex p.id = p
    rw [xop_of hc, hcp]
  have agreeF : ∀ c ∈ (ops ++ more).map (·.id), Agree E (xop E ex c) c := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨cc, hcc, hccp⟩ := hM.look p hp
    have hcid : cc.id = p.id := by rw [← hM.id, hccp]
    exact ⟨cc, hcc, hcid, by rw [xop_of hcc, hccp], by rw [xop_of hcc, hM.raw]⟩
  have hrun : ((ops ++ more).map (·.id)).foldlM (lstep E) [] = some stF.ids :=
    run_ok (s := []) agreeF (by rw [hxF]; exact hstF)
  have hrun2 : (ops.map (·.id) ++ more.map (·.id)).foldlM (lstep E) [] = some stF.ids := by
    rw [← List.map_append]; exact hrun
  obtain ⟨L0, hL0, -⟩ := foldlM_prefix hrun2
  -- the initial state, then the later ops
  obtain ⟨g', hg', S', F', J', Ok'⟩ := apply_ind hH hM hX hrun more [] (by simp)
    ((CFL.ofFL E (canonF E ops)).compact Xl) (G.compact Xl (canon ops))
    (by simpa using compact_sim hh hX0) (by rw [List.append_nil]; exact fi_init Xl hh hm) (jr_init Xl hh hm hH hX)
    (by simpa using ok_init Xl hh hm hL0)
  have hGA := graphAgree_of F' J'
  refine ⟨g', hg', hGA, ?_⟩
  obtain ⟨st, L, hst, hL, hoi⟩ := Ok'
  rw [hrun] at hL
  obtain rfl := Option.some.inj hL
  have hnd : stF.ids.Nodup := ids_nodup_of_full hfnF
  unfold CFL.flatten
  rw [hst, Option.map_some, ordList_of_oinv hoi, flattenOrd_eqA F'.inc hGA (hnd.filter _),
    flattenL_sim hH S' hstF d]
  exact (sim_denotes_iff S' d).trans ((Mochi.Lines.Incr.denotes_iff (G.Equiv.refl _) d).trans
    (graggle_iff_spec hH d))

end Mochi.Impl.Fast.LP
