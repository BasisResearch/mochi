import Mochi.Impl.Fast.Lines
import Mochi.Impl.Fast.Diff
import Mochi.Impl.Fast.Proof.LinesFlat
import Mochi.Impl.Fast.Proof.DiffEq

/-!
# The fast line layer refines the reference

**Abstraction.** A fast snapshot `s` stands for the reference snapshot built
by applying its ops, expanded by `ex` (the compact op with its past), in its
order: `FL.abs`. `ExOK` says `ex` keeps ids and raws, is injective on the
ops involved, and that `Env.hb` is the reference `hb` of the expansions.

Theorems:

* `abs_apply`, `abs_join`: the fast `apply`/`join` abstract to the
  reference ones.
* `canon_*`: snapshots built by `apply`/`join` from empty are *canonical*
  (equal to applying their own ops to empty), the shape `flatten_eq` needs.
* `flatten_eq`: on a canonical snapshot, the indexed flatten computes exactly
  the reference `LinesS.flatten` of the abstraction (so `flatten_sound`,
  `flatten_complete`, `flatten_spec` transfer).
* `diffLinesF_eq`, `diffLines_pasts`: the fast diff is the reference diff with
  pasts dropped, and the reference pasts are the base plus the earlier ops.
-/

namespace Mochi.Impl.Fast

open Mochi.Lines Mochi.Impl.LinesS

/-- The compact op of id `i`, expanded. -/
def exId (E : Env) (ex : COp → Op) (i : Nat) : Option Op := E.ops[i]?.map ex

/-- `ex` is a faithful expansion on the ops `l`. -/
structure ExOK (E : Env) (ex : COp → Op) (l : List Nat) : Prop where
  mem : ∀ i ∈ l, ∃ o, E.ops[i]? = some o ∧ o.id = i
  id : ∀ o, (ex o).id = o.id
  raw : ∀ o, (ex o).raw = o.raw
  hb : ∀ i ∈ l, ∀ j ∈ l, ∀ a b, E.ops[i]? = some a → E.ops[j]? = some b →
    E.hb a b = Lines.hb (ex a) (ex b)

def FL.abs (E : Env) (ex : COp → Op) (s : FL) : LSnap :=
  LSnap.apply (s.ops.filterMap (exId E ex)) LSnap.empty

/-- Built by applying its own ops to the empty snapshot. -/
def FL.Canon (E : Env) (s : FL) : Prop := s = FL.apply E s.ops FL.empty

/-- Every op is stored under its own id (as `Env.addOps` does). -/
def Env.WF (E : Env) : Prop := ∀ (i : Nat) (o : COp), E.ops[i]? = some o → o.id = i

theorem ExOK.idOK {E : Env} {ex : COp → Op} {l : List Nat} (hex : ExOK E ex l) : LP.IdOK E l := by
  intro i hi o ho
  obtain ⟨o', ho', hid⟩ := hex.mem i hi
  rw [ho] at ho'; cases ho'; exact hid

theorem abs_apply {E : Env} {ex : COp → Op} {s : FL} {l : List Nat} (hs : FL.Canon E s)
    (hex : ExOK E ex (s.ops ++ l)) :
    FL.abs E ex (FL.apply E l s) = LSnap.apply (l.filterMap (exId E ex)) (FL.abs E ex s) :=
  LP.absL_apply hex.id (LP.hasOK_of_canon (hex.idOK.mono fun _ h => List.mem_append_left _ h) hs)
    hex.idOK

theorem abs_join {E : Env} {ex : COp → Op} {a b : FL} (ha : FL.Canon E a) (hex : ExOK E ex (a.ops ++ b.ops)) :
    FL.abs E ex (FL.join E a b) = LSnap.join (FL.abs E ex a) (FL.abs E ex b) := by
  unfold FL.join
  split
  · rename_i hb
    have : b.ops = [] := by simp [FL.ops, List.isEmpty_iff.1 hb]
    simp only [FL.abs, this, List.filterMap_nil]
    rfl
  · rw [abs_apply ha hex]
    exact (LP.lsnap_join_eq _ _).symm

theorem canon_empty (E : Env) : FL.Canon E FL.empty := rfl

theorem canon_apply {E : Env} (hE : E.WF) {s : FL} (hs : FL.Canon E s) (l : List Nat) :
    FL.Canon E (FL.apply E l s) := by
  have h : FL.apply E l s = FL.apply E (s.ops ++ l) FL.empty := by
    conv => lhs; rw [hs]
    rw [LP.apply_append]
  unfold FL.Canon
  rw [h]
  exact LP.apply_canon fun i _ o ho => hE i o ho

theorem canon_join {E : Env} (hE : E.WF) {a b : FL} (ha : FL.Canon E a) : FL.Canon E (FL.join E a b) := by
  unfold FL.join
  split
  · exact ha
  · exact canon_apply hE ha _

/-- **The indexed flatten is the reference flatten.** -/
theorem flatten_eq {E : Env} {ex : COp → Op} {s : FL} (hs : FL.Canon E s) (hex : ExOK E ex s.ops) :
    FL.flatten E s = LinesS.flatten (FL.abs E ex s) := by
  have ctx : LP.Ctx E ex s :=
    ⟨LP.cons_canon hex.idOK hs, (LP.canon_struct hex.idOK hs).2.1, hex.mem, hex.id, hex.raw,
      fun i hi j hj a b ha hb _ _ => hex.hb i hi j hj a b ha hb⟩
  have habs : FL.abs E ex s = LP.refS E ex s := by
    show LSnap.apply (s.ops.filterMap fun i => E.ops[i]?.map ex) LSnap.empty = _
    rw [LP.exs_eq ctx]; rfl
  rw [habs]
  exact LP.flatten_eq' ctx

theorem diffLinesF_eq (base : List Nat) (old : List (OpId × Bytes)) (new : List Bytes) (next : Nat) :
    (diffLinesF old new next).1.toList = (diffLines base old new next).1.map (fun o => (o.id, o.raw)) ∧
    (diffLinesF old new next).2.1.toList = (diffLines base old new next).2.1 ∧
    (diffLinesF old new next).2.2 = (diffLines base old new next).2.2 :=
  DiffProof.diffLinesF_eq' base old new next

theorem diffLines_pasts (base : List Nat) (old : List (OpId × Bytes)) (new : List Bytes) (next : Nat) :
    ∀ k (h : k < (diffLines base old new next).1.length),
      ((diffLines base old new next).1[k]).past = base ++ ((diffLines base old new next).1.take k).map (·.id) :=
  DiffProof.diffLines_pasts' base old new next

end Mochi.Impl.Fast
