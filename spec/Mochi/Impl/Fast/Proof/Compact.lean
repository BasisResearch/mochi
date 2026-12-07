import Mochi.Impl.Fast.CompactSpec
import Mochi.Impl.Fast.Proof.LinesFlat
import Mochi.Lines.Proof.Compact

/-!
# Fast compaction: proofs (C11)

* `ctx_canonF`: the canonical fast snapshot of a history modelled by `E`, `ex`
  is a `Ctx` (the hypotheses of the fast flatten proof), its ops are the
  history's ids, and they expand back to the history.
* `horizon_behind : HorizonBehind`.
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines Mochi.Lines.Incr

theorem hist_ids_nodup : ∀ {ops : List Op}, Hist ops → (ops.map (·.id)).Nodup
  | _, .nil => List.nodup_nil
  | _, .snoc (ops := ops) (o := o) h hfresh _ _ _ _ => by
    rw [List.map_append, List.nodup_append]
    refine ⟨hist_ids_nodup h, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rintro a ha b rfl rfl; exact hfresh ha

theorem _root_.Mochi.Impl.Fast.Models.mono {E : Env} {ex : COp → Op} {L L' : List Op} (h : Models E ex L') (hs : ∀ o ∈ L, o ∈ L') :
    Models E ex L :=
  ⟨fun o ho => h.look o (hs o ho), h.id, h.raw, fun i j a b ha hb hal hbl => h.hb i j a b ha hb (hs _ hal) (hs _ hbl)⟩

theorem _root_.Mochi.Impl.Fast.Models.lookId {E : Env} {ex : COp → Op} {L : List Op} (h : Models E ex L) {i : Nat}
    (hi : i ∈ L.map (·.id)) : ∃ p ∈ L, p.id = i ∧ ∃ c, E.ops[i]? = some c ∧ ex c = p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  exact ⟨p, hp, rfl, h.look p hp⟩

theorem _root_.Mochi.Impl.Fast.Models.idOK {E : Env} {ex : COp → Op} {L : List Op} (h : Models E ex L) : IdOK E (L.map (·.id)) := by
  intro i hi o ho
  obtain ⟨p, -, hpi, c, hc, hcp⟩ := h.lookId hi
  rw [ho] at hc; cases hc
  rw [← h.id, hcp, hpi]

theorem stepAll_ops {E : Env} : ∀ {A : List Nat} {s : FL}, (∀ i ∈ A, ∃ o, E.ops[i]? = some o ∧ o.id = i) →
    (stepAll E A s).ops = s.ops ++ A
  | [], s, _ => by simp [stepAll]
  | i :: A, s, h => by
    obtain ⟨o, ho, hid⟩ := h i (List.mem_cons_self ..)
    have hst : stepI E s i = FL.step E o s := by simp [stepI, ho]
    show (stepAll E A (stepI E s i)).ops = _
    rw [stepAll_ops (fun j hj => h j (List.mem_cons_of_mem _ hj)), hst, step_ops, hid]
    simp

section
variable {E : Env} {ex : COp → Op} {ops : List Op} (hh : Hist ops) (hm : Models E ex ops)
include hh hm

theorem canonF_ops : (canonF E ops).ops = ops.map (·.id) := by
  have hl := hm.idOK
  have hlook : ∀ i ∈ ops.map (·.id), ∃ o, E.ops[i]? = some o ∧ o.id = i := by
    intro i hi
    obtain ⟨-, -, -, c, hc, -⟩ := hm.lookId hi
    exact ⟨c, hc, hl i hi c hc⟩
  unfold canonF
  rw [apply_fresh hl hasOK_empty (fun i hi => ⟨by simp [FL.empty, FL.ops], (hlook i hi).imp fun _ h => h.1⟩)
    (hist_ids_nodup hh), stepAll_ops hlook]
  rfl

theorem canonF_xop : (canonF E ops).ops.map (xop E ex) = ops := by
  rw [canonF_ops hh hm, List.map_map]
  conv => rhs; rw [← List.map_id ops]
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨c, hc, hcp⟩ := hm.look p hp
  show xop E ex p.id = p
  rw [xop_of hc, hcp]

theorem ctx_canonF : Ctx E ex (canonF E ops) := by
  have hops := canonF_ops hh hm
  have hl : IdOK E (canonF E ops).ops := hops ▸ hm.idOK
  have hs : canonF E ops = FL.apply E (canonF E ops).ops FL.empty := by
    unfold canonF; exact apply_canon (hm.idOK)
  obtain ⟨-, hnd, hlk⟩ := canon_struct hl hs
  refine ⟨cons_canon hl hs, hnd, fun i hi => ?_, hm.id, hm.raw, fun i hi j hj a b ha hb _ _ => ?_⟩
  · obtain ⟨o, ho⟩ := hlk i hi
    exact ⟨o, ho, hl i hi o ho⟩
  · rw [hops] at hi hj
    obtain ⟨p, hp, -, c, hc, hcp⟩ := hm.lookId hi
    obtain ⟨q, hq, -, c', hc', hcq⟩ := hm.lookId hj
    rw [ha] at hc; cases hc; rw [hb] at hc'; cases hc'
    exact hm.hb i j a b ha hb (hcp ▸ hp) (hcq ▸ hq)

end

theorem horizon_behind : HorizonBehind := by
  intro E ex ops more h hh hm ht hmore x hx
  have hho : Hist ops := by
    have := hh
    exact Mochi.Lines.Incr.hist_prefix this
  have hmo : Models E ex ops := hm.mono fun o ho => List.mem_append_left _ ho
  have C := ctx_canonF hho hmo
  have hxop := canonF_xop hho hmo
  have hops := canonF_ops hho hmo
  unfold compactable at hx
  obtain ⟨hxv, hxc⟩ := List.mem_filter.1 hx
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hxc
  obtain ⟨hdead, q, hq, hqp⟩ := hxc
  have hxv' : (canonF E ops).verts.contains x = true := Std.TreeSet.contains_iff_mem.2 (Std.TreeSet.mem_toList.1 hxv)
  obtain ⟨hxo, o, u, v, ho, hr⟩ := (C.cons.verts x).1 hxv'
  obtain ⟨hqo, qo, hqo', hqr⟩ := (C.cons.dels x q).1 hq
  refine ⟨⟨?_, fun e he => ?_⟩, ?_⟩
  · -- inserted
    rw [hops] at hxo
    obtain ⟨p, hp, hpx, c, hc, hcp⟩ := hmo.lookId hxo
    rw [ho] at hc; cases hc
    unfold inserted
    refine List.mem_filterMap.2 ⟨p, hp, ?_⟩
    rw [← hcp, hmo.raw, hr, hmo.id]
    simp [← hpx, ← hcp, hmo.id]
  · -- every incoming edge is dead
    unfold incoming at he
    obtain ⟨he, hd⟩ := List.mem_filter.1 he
    rw [← hxop] at he
    obtain ⟨fe, hfe, rfl⟩ := (mem_edges_exs C).1 he
    have hfx : fe.2.1 = .atom x := by simpa [toE] using hd
    have hin : fe ∈ (canonF E ops).incoming x := (C.cons.inc x fe).2 ⟨hfe, hfx⟩
    have := hdead fe hin
    rw [dead_eq C hfe, hxop] at this
    exact this
  · -- behind the horizon
    rw [hops] at hqo
    obtain ⟨p, hp, hpq, c, hc, hcp⟩ := hmo.lookId hqo
    rw [hqo'] at hc; cases hc
    refine ⟨p, hp, by rw [← hcp, hmo.raw, hqr], fun o' ho' => ?_⟩
    obtain ⟨oc, hoc, hanc⟩ := hmore o' ho'
    obtain ⟨c', hc', hcp'⟩ := hm.look o' (List.mem_append_right _ ho')
    rw [hoc] at hc'; cases hc'
    -- the delete's change is `h` or an ancestor of `h`, so an ancestor of `o'`'s change
    have hin : (E.anc.getD oc.chg {}).contains qo.chg = true := by
      unfold inPast at hqp
      rw [hqo'] at hqp
      simp only [Bool.or_eq_true, beq_iff_eq] at hqp
      rcases hqp with heq | hq
      · rw [heq]; exact hanc
      · exact ht _ _ hanc _ hq
    have hhb : E.hb qo oc = true := by
      unfold Env.hb; rw [hin]; simp
    rw [hm.hb q o'.id qo oc hqo' hoc (hcp ▸ List.mem_append_left _ hp) (hcp' ▸ List.mem_append_right _ ho'),
      hcp, hcp'] at hhb
    unfold Lines.hb at hhb
    simpa using hhb

end Mochi.Impl.Fast.LP

namespace Mochi.Impl.Fast

/-- An uncompacted snapshot as a `CFL` flattens as the snapshot does. -/
theorem CFL.ofFL_flatten (E : Env) (s : FL) : (CFL.ofFL E s).flatten = FL.flatten E s := by
  rw [FL.flatten_eq_flattenOrd]
  unfold CFL.flatten CFL.ofFL FL.order
  cases s.ops.foldlM (FL.ordStep E) {} <;> rfl

end Mochi.Impl.Fast
