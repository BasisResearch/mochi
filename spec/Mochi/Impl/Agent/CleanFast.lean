import Mochi.Impl.Agent.Clean
import Mochi.Impl.Fast.Proof.Compact

/-!
# C13: deciding `Clean` of a line snapshot in `O(n log n)`

`Agent.cleanL` runs the list checker of `LinesFlatten.lean` twice (the
ranking run, then `flatten`), each quadratic in the snapshot: the serial
placement rebuilds the id list for every op, and `alive`, `zombie`, the
ranking and the segment searches scan every edge for every line. The landing
engine replays the whole store on every `land` (`Agent/Engine.lean`), so a
file of 8,000 lines costs seconds on every landing.

`cleanLF` decides the same thing on the indexed snapshot of `Impl/Fast`:

* `envOf ops` stores each op under its id as its own change (`chg = id`,
  `pos = 0`), and each delete's past as its ancestor set, so `Env.hb a b` is
  the reference `hb` whenever `b` is a delete (the only case the indexed
  snapshot asks, `LP.Ctx.hb`). This is linear in the ops and the deletes'
  pasts.
* `canonF (envOf ops) ops` is the indexed snapshot of the ops; on it,
  `rankedRunF` is `rankedRun` (`rankedRunF_eq`) and `FL.flatten` is
  `flatten` (`LP.flatten_eq'`), through the reference snapshot `refS`, which
  has the same ops and the same graph up to `Same` as the given one
  (`flatten_congr`, `rankedRun_congr`).
* The ids must be distinct (`nodupB`, checked in linear time); otherwise
  `cleanLF` is `cleanL`.

`cleanLF_eq`: on every snapshot with `Inv`, `cleanLF` is `cleanL`, so it
decides `Clean` exactly (`cleanLF_iff`).
-/

namespace Mochi.Impl.Agent

open Mochi.Lines Mochi.Lines.Incr Mochi.Impl.LinesS Mochi.Impl.Fast Mochi.Impl.Fast.LP

/-! ## Congruence: the checks read the graph only up to `Same` -/

section Congr
variable {g h : G} (hg : LSnap.Same g h)
include hg

theorem dead_congr (e : Edge) : g.dead e = h.dead e :=
  LSnap.any_congr_mem hg.2.2 fun _ _ => rfl

theorem alive_congr : g.alive = h.alive := by
  funext x
  unfold G.alive
  have hv : g.verts.contains x = h.verts.contains x := by
    apply Bool.eq_iff_iff.2; rw [List.contains_iff_mem, List.contains_iff_mem, hg.1]
  rw [hv, LSnap.all_congr_mem (hg.incoming x) fun e _ => by rw [dead_congr hg]]

theorem zombie_congr : g.zombie = h.zombie := by
  unfold G.zombie
  refine LSnap.any_congr_mem hg.1 fun x _ => ?_
  rw [LSnap.any_congr_mem (hg.incoming x) fun e _ => dead_congr hg e,
    LSnap.any_congr_mem (hg.incoming x) fun e _ => by rw [dead_congr hg]]

theorem ranked_congr : ranked g = ranked h := by
  funext full
  unfold ranked
  rw [LSnap.all_congr_mem hg.2.1 fun _ _ => rfl]

theorem vertsAll_congr (f : OpId → Bool) : g.verts.all f = h.verts.all f :=
  LSnap.all_congr_mem hg.1 fun _ _ => rfl

theorem segReach_congr : segReach g = segReach h := by
  funext full a b
  have hi : ∀ (v : Anchor) (R : List Anchor), (g.edges.filter (·.dst == v)).any (fun e => R.contains e.src) =
      (h.edges.filter (·.dst == v)).any (fun e => R.contains e.src) := by
    intro v R
    rw [List.any_filter, List.any_filter]
    exact LSnap.any_congr_mem hg.2.1 fun _ _ => rfl
  unfold segReach
  simp only [hi]

end Congr

theorem flatten_congr {s t : LSnap} (ho : s.ops = t.ops) (hg : LSnap.Same s.g t.g) : flatten s = flatten t := by
  unfold flatten
  rw [zombie_congr hg, ho, alive_congr hg, ranked_congr hg, segReach_congr hg]
  simp only [vertsAll_congr hg]

theorem rankedRun_congr {s t : LSnap} (ho : s.ops = t.ops) (hg : LSnap.Same s.g t.g) : rankedRun s = rankedRun t := by
  unfold rankedRun
  rw [ho, ranked_congr hg]
  simp only [vertsAll_congr hg]

theorem same_symm {g h : G} (hg : LSnap.Same g h) : LSnap.Same h g :=
  ⟨fun x => (hg.1 x).symm, fun e => (hg.2.1 e).symm, fun k => (hg.2.2 k).symm⟩

theorem same_trans {g h k : G} (h₁ : LSnap.Same g h) (h₂ : LSnap.Same h k) : LSnap.Same g k :=
  ⟨fun x => (h₁.1 x).trans (h₂.1 x), fun e => (h₁.2.1 e).trans (h₂.2.1 e), fun q => (h₁.2.2 q).trans (h₂.2.2 q)⟩

/-! ## The ranking run on the indexed snapshot -/

/-- `rankedRun` on an indexed snapshot (the first checks of `FL.flatten`). -/
def rankedRunF (E : Env) (s : FL) : Bool :=
  match FL.order E s with
  | none => false
  | some ord =>
    FL.rankedOK s (FL.rankList ord.toList 1 {}) ord.size &&
      s.verts.toList.all fun x => (FL.rankList ord.toList 1 {}).contains x

theorem rankedRunF_eq {E : Env} {ex : COp → Op} {s : FL} (h : Ctx E ex s) :
    rankedRunF E s = rankedRun (refS E ex s) := by
  have agree : ∀ c ∈ s.ops, LP.Agree E (xop E ex c) c := by
    intro c hc
    obtain ⟨o, ho, hid⟩ := h.look c hc
    exact ⟨o, ho, hid, by rw [xop_of ho, h.id, hid], by rw [xop_of ho, h.raw]⟩
  unfold rankedRunF rankedRun
  rw [order_eq, refS_ops h]
  cases hp : placeRun (s.ops.map (xop E ex)) [] with
  | none =>
    cases hl : s.ops.foldlM (lstep E) [] with
    | none => rfl
    | some Lf =>
      obtain ⟨c, hc, o, y, z, ho, hr, hsub⟩ := run_fail (s := []) agree List.nodup_nil hp hl
      have hnd := (fold_sub (L := []) hl List.nodup_nil).2
      have hfe : (Anchor.atom c, Anchor.atom z, c, true) ∈ s.edgesRev :=
        (h.cons.edges _).2 ⟨c, hc, o, .atom y, .atom z, ho, hr, .inr rfl⟩
      simp only [Option.map_some, List.size_toArray, rankedOK_bad hnd hfe hsub, Bool.false_and]
  | some st =>
    have hl : s.ops.foldlM (lstep E) [] = some st.ids := run_ok (s := []) agree hp
    have hnd := (fold_sub (L := []) hl List.nodup_nil).2
    rw [hl]
    simp only [Option.map_some, List.size_toArray, rankedOK_eq h hnd, vertsOK_eq h hnd]
    rfl

/-! ## The environment of a list of ops -/

/-- An op as its own change. -/
def cop (o : Op) : COp := ⟨o.id, o.raw, o.id, 0⟩

def isDel (o : Op) : Bool := match o.raw with
  | .del _ => true
  | .ins _ _ => false

/-- Each op under its id; each delete's past as its ancestor set. -/
def envOf (ops : List Op) : Env :=
  { ops := ops.foldl (fun m o => m.insert o.id (cop o)) {}
    anc := (ops.filter isDel).foldl (fun m o => m.insert o.id (Std.TreeSet.ofList o.past compare)) {} }

def origOf (ops : List Op) : Std.HashMap Nat Op := ops.foldl (fun m o => m.insert o.id o) {}

/-- The op an indexed op stands for: the original with its id, if it agrees. -/
def exOf (M : Std.HashMap Nat Op) (c : COp) : Op :=
  match M[c.id]? with
  | some p => if p.id = c.id ∧ p.raw = c.raw then p else ⟨c.id, c.raw, []⟩
  | none => ⟨c.id, c.raw, []⟩

theorem exOf_id (M : Std.HashMap Nat Op) (c : COp) : (exOf M c).id = c.id := by
  unfold exOf; split
  · split
    · next h => exact h.1
    · rfl
  · rfl

theorem exOf_raw (M : Std.HashMap Nat Op) (c : COp) : (exOf M c).raw = c.raw := by
  unfold exOf; split
  · split
    · next h => exact h.2
    · rfl
  · rfl

section Fold
variable {β : Type} (k : Op → Nat) (v : Op → β)

theorem hfold_notin : ∀ (l : List Op) (m : Std.HashMap Nat β) (i : Nat), i ∉ l.map k →
    (l.foldl (fun m o => m.insert (k o) (v o)) m)[i]? = m[i]?
  | [], _, _, _ => rfl
  | o :: l, m, i, hi => by
    rw [List.foldl_cons, hfold_notin l _ i (fun h => hi (List.mem_cons_of_mem _ h)),
      Std.HashMap.getElem?_insert]
    have : k o ≠ i := fun e => hi (e ▸ List.mem_cons_self ..)
    simp [this]

theorem hfold_mem : ∀ (l : List Op) (m : Std.HashMap Nat β) (o : Op), (l.map k).Nodup → o ∈ l →
    (l.foldl (fun m o => m.insert (k o) (v o)) m)[k o]? = some (v o)
  | [], _, _, _, h => absurd h List.not_mem_nil
  | p :: l, m, o, hnd, ho => by
    rw [List.foldl_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ho with rfl | ho
    · rw [hfold_notin k v l _ _ hnd.1, Std.HashMap.getElem?_insert]; simp
    · exact hfold_mem l _ o hnd.2 ho

end Fold

section Env
variable {ops : List Op} (hnd : (ops.map (·.id)).Nodup)
include hnd

theorem envOf_ops {o : Op} (ho : o ∈ ops) : (envOf ops).ops[o.id]? = some (cop o) :=
  hfold_mem (·.id) cop ops _ o hnd ho

theorem origOf_get {o : Op} (ho : o ∈ ops) : (origOf ops)[o.id]? = some o :=
  hfold_mem (·.id) id ops _ o hnd ho

theorem exOf_cop {o : Op} (ho : o ∈ ops) : exOf (origOf ops) (cop o) = o := by
  unfold exOf
  simp only [cop, origOf_get hnd ho, and_self, ite_true]

theorem envOf_anc {o : Op} (ho : o ∈ ops) (hd : isDel o = true) :
    (envOf ops).anc.getD o.id {} = Std.TreeSet.ofList o.past compare := by
  show ((ops.filter isDel).foldl (fun (m : Std.HashMap Nat NSet) o => m.insert o.id (Std.TreeSet.ofList o.past compare)) {}).getD o.id {} = _
  rw [Std.HashMap.getD_eq_getD_getElem?,
    hfold_mem (·.id) (fun o => Std.TreeSet.ofList o.past compare) _ _ o
      ((hnd.sublist (List.filter_sublist.map _))) (List.mem_filter.2 ⟨ho, hd⟩)]
  rfl

theorem lookId {i : Nat} (hi : i ∈ ops.map (·.id)) :
    ∃ o ∈ ops, o.id = i ∧ (envOf ops).ops[i]? = some (cop o) := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hi
  exact ⟨o, ho, rfl, envOf_ops hnd ho⟩

theorem envOf_idOK : IdOK (envOf ops) (ops.map (·.id)) := by
  intro i hi c hc
  obtain ⟨o, -, rfl, h⟩ := lookId hnd hi
  rw [hc] at h; cases h; rfl

theorem canonF_envOf_ops : (canonF (envOf ops) ops).ops = ops.map (·.id) := by
  have hl := envOf_idOK hnd
  have hlook : ∀ i ∈ ops.map (·.id), ∃ c, (envOf ops).ops[i]? = some c ∧ c.id = i := by
    intro i hi
    obtain ⟨o, -, rfl, h⟩ := lookId hnd hi
    exact ⟨cop o, h, rfl⟩
  unfold canonF
  rw [apply_fresh hl hasOK_empty (fun i hi => ⟨by simp [FL.empty, FL.ops], (hlook i hi).imp fun _ h => h.1⟩) hnd,
    stepAll_ops hlook]
  rfl

theorem ctx_envOf : Ctx (envOf ops) (exOf (origOf ops)) (canonF (envOf ops) ops) := by
  have hops := canonF_envOf_ops hnd
  have hl : IdOK (envOf ops) (canonF (envOf ops) ops).ops := hops ▸ envOf_idOK hnd
  have hs : canonF (envOf ops) ops = FL.apply (envOf ops) (canonF (envOf ops) ops).ops FL.empty := by
    unfold canonF; exact apply_canon (envOf_idOK hnd)
  obtain ⟨-, hnd', hlk⟩ := canon_struct hl hs
  refine ⟨cons_canon hl hs, hnd', fun i hi => ?_, exOf_id _, exOf_raw _,
    fun i hi j hj a b ha hb y hy => ?_⟩
  · obtain ⟨o, ho⟩ := hlk i hi
    exact ⟨o, ho, hl i hi o ho⟩
  · rw [hops] at hi hj
    obtain ⟨p, hp, rfl, hpa⟩ := lookId hnd hi
    obtain ⟨q, hq, rfl, hqb⟩ := lookId hnd hj
    rw [ha] at hpa; cases hpa
    rw [hb] at hqb; cases hqb
    have hqd : isDel q = true := by simp only [cop] at hy; simp [isDel, hy]
    unfold Env.hb Lines.hb
    rw [exOf_cop hnd hp, exOf_cop hnd hq]
    simp only [cop, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_or]
    rw [envOf_anc hnd hq hqd, Std.TreeSet.contains_ofList]

theorem xop_envOf : (canonF (envOf ops) ops).ops.map (xop (envOf ops) (exOf (origOf ops))) = ops := by
  rw [canonF_envOf_ops hnd, List.map_map]
  conv => rhs; rw [← List.map_id ops]
  refine List.map_congr_left fun o ho => ?_
  show exOf (origOf ops) ((envOf ops).ops.getD o.id default) = o
  rw [Std.HashMap.getD_eq_getD_getElem?, envOf_ops hnd ho]
  exact exOf_cop hnd ho

/-- The reference snapshot of the indexed one has the ops, and the
set-defined graph, of `ops`. -/
theorem refS_envOf : (refS (envOf ops) (exOf (origOf ops)) (canonF (envOf ops) ops)).ops = ops ∧
    LSnap.Same (refS (envOf ops) (exOf (origOf ops)) (canonF (envOf ops) ops)).g (canon ops) := by
  have C := ctx_envOf hnd
  have hx := xop_envOf hnd
  refine ⟨(refS_ops C).trans hx, ?_⟩
  have := refS_same C
  rw [hx] at this
  exact this

end Env

/-! ## `cleanLF` -/

/-- The list has no repeated element (one hash-set pass). -/
def nodupB : List Nat → Std.HashSet Nat → Bool
  | [], _ => true
  | x :: l, s => if s.contains x then false else nodupB l (s.insert x)

theorem nodupB_sound : ∀ (l : List Nat) (s : Std.HashSet Nat), nodupB l s = true → l.Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, s, h => by
    unfold nodupB at h
    split at h
    · cases h
    · next hx =>
      refine List.nodup_cons.2 ⟨fun hm => ?_, nodupB_sound l _ h⟩
      -- every element of `l` is absent from `s.insert x`, `x` included
      have key : ∀ (l : List Nat) (s : Std.HashSet Nat), nodupB l s = true → ∀ y ∈ l, s.contains y = false := by
        intro l
        induction l with
        | nil => intro _ _ y hy; cases hy
        | cons z l ih =>
          intro s hs y hy
          unfold nodupB at hs
          split at hs
          · cases hs
          · next hz =>
            rcases List.mem_cons.1 hy with rfl | hy
            · simpa using hz
            · have := ih _ hs y hy
              rw [Std.HashSet.contains_insert] at this
              simp only [Bool.or_eq_false_iff] at this
              exact this.2
      have := key l _ h x hm
      rw [Std.HashSet.contains_insert] at this
      simp at this

/-- `cleanL`, on the indexed snapshot when the ids are distinct. -/
def cleanLF (s : LSnap) : Bool :=
  if nodupB (s.ops.map (·.id)) {} then
    let E := envOf s.ops
    let fl := canonF E s.ops
    if rankedRunF E fl then (FL.flatten E fl).isSome else cleanBrute s.ops
  else cleanL s

theorem cleanLF_eq {s : LSnap} (hi : LSnap.Inv s) : cleanLF s = cleanL s := by
  unfold cleanLF
  split
  · next hb =>
    have hnd := nodupB_sound _ _ hb
    have C := ctx_envOf hnd
    obtain ⟨hro, hrs⟩ := refS_envOf hnd
    have hsame : LSnap.Same (refS (envOf s.ops) (exOf (origOf s.ops)) (canonF (envOf s.ops) s.ops)).g s.g :=
      same_trans hrs (same_symm hi)
    simp only
    rw [rankedRunF_eq C, flatten_eq' C, rankedRun_congr hro hsame, flatten_congr hro hsame]
    rfl
  · rfl

theorem cleanLF_iff {s : LSnap} (hi : LSnap.Inv s) : cleanLF s = true ↔ (LSnap.abs s).Clean := by
  rw [cleanLF_eq hi]; exact cleanL_iff hi

end Mochi.Impl.Agent
