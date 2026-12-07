import Mochi.Spec.Kind

/-!
# Level A0, generic: merge as atom-level serializability

Any sequential data type whose ops declare honest footprints gets a merge
that is order-blind, total, and conservative, and whose clean results mean
something:

* `SeqType`: a sequential semantics (`apply`) plus, per op, the locations it
  reads (its context) and writes, and the happens-before order the ops carry
  (each op names what it saw, as a Pijul change names its context).
* The one law, `commute`: two ops that do not write what the other reads
  commute. This is what "honest footprints" means.
* A schedule is a listing of all the ops that respects happens-before and
  never lets an op observe a concurrent op's write to its context (the
  author did not see it).
* A set of ops *denotes* a document `d` when some schedule runs to `d`.
  Clean means it denotes something; otherwise the set is a conflict.

Proved here: every schedule gives the same result (`schedule_unique`), so a
clean merge is deterministic; and a sequential history is always clean, to
the sequential result (`sequential_clean`). The view is the op set itself, so
order blindness and conservation hold by construction; the content of the
contract is uniqueness and sequential completeness.
-/

namespace Mochi

structure SeqType where
  Doc : Type
  Op : Type
  Loc : Type
  empty : Doc
  apply : Op → Doc → Option Doc
  reads : Op → List Loc
  writes : Op → List Loc
  /-- `a` happened before `b` (`b` saw `a`). -/
  hb : Op → Op → Prop
  hb_asymm : ∀ {a b}, hb a b → ¬ hb b a
  /-- Honest footprints: ops that do not write each other's context commute. -/
  commute : ∀ a b d, (∀ l ∈ writes a, l ∉ reads b) → (∀ l ∈ writes b, l ∉ reads a) →
    (apply a d).bind (apply b) = (apply b d).bind (apply a)

namespace SeqType
variable (T : SeqType)

def run : List T.Op → T.Doc → Option T.Doc
  | [], d => some d
  | o :: os, d => (T.apply o d).bind (run os)

/-- `a` writes a location `b` read. -/
def Clobbers (a b : T.Op) : Prop := ∃ l ∈ T.writes a, l ∈ T.reads b

def Concurrent (a b : T.Op) : Prop := ¬ T.hb a b ∧ ¬ T.hb b a

/-- `a` may come before `b` in a schedule. -/
def MayPrecede (a b : T.Op) : Prop :=
  ¬ T.hb b a ∧ ¬ (T.Concurrent a b ∧ T.Clobbers a b)

def Schedule (l : List T.Op) : Prop := l.Nodup ∧ l.Pairwise T.MayPrecede

/-- The view of an op set: the set itself. -/
def View := T.Op → Prop

def Denotes (v : T.View) (d : T.Doc) : Prop :=
  ∃ l, (∀ o, o ∈ l ↔ v o) ∧ T.Schedule l ∧ T.run l T.empty = some d

theorem run_swap {a b : T.Op} (r : List T.Op) (d : T.Doc)
    (h₁ : ¬ T.Clobbers a b) (h₂ : ¬ T.Clobbers b a) :
    T.run (a :: b :: r) d = T.run (b :: a :: r) d := by
  have hc := T.commute a b d (fun l hl hr => h₁ ⟨l, hl, hr⟩) (fun l hl hr => h₂ ⟨l, hl, hr⟩)
  simp only [run]
  rw [← Option.bind_assoc, hc, Option.bind_assoc]

/-- Move `x` to the front past ops it does not clobber or get clobbered by. -/
theorem run_move_front (x : T.Op) (ys zs : List T.Op) (d : T.Doc)
    (h : ∀ y ∈ ys, ¬ T.Clobbers x y ∧ ¬ T.Clobbers y x) :
    T.run (ys ++ x :: zs) d = T.run (x :: (ys ++ zs)) d := by
  induction ys generalizing d with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (List.mem_cons_self ..)
    have ih' := fun d => ih d (fun y' hy' => h y' (List.mem_cons_of_mem _ hy'))
    show T.run (y :: (ys ++ x :: zs)) d = T.run (x :: y :: (ys ++ zs)) d
    rw [← run_swap T (ys ++ zs) d hy.2 hy.1]
    simp only [run]
    congr 1
    funext d'
    exact ih' d'

/-- **Uniqueness**: all schedules of the same ops give the same document. -/
theorem schedule_unique {l₁ l₂ : List T.Op} (h₁ : T.Schedule l₁) (h₂ : T.Schedule l₂)
    (hp : l₁.Perm l₂) (d : T.Doc) : T.run l₁ d = T.run l₂ d := by
  induction l₁ generalizing l₂ d with
  | nil => rw [List.Perm.nil_eq hp]
  | cons x xs ih =>
    obtain ⟨ys, zs, rfl⟩ := List.append_of_mem (hp.mem_iff.1 (List.mem_cons_self ..))
    have hpw₁ := List.pairwise_cons.1 h₁.2
    have hpw₂ := List.pairwise_append.1 h₂.2
    have hnd₂ := List.nodup_append.1 h₂.1
    have comm : ∀ y ∈ ys, ¬ T.Clobbers x y ∧ ¬ T.Clobbers y x := by
      intro y hy
      have hyx : T.MayPrecede y x := hpw₂.2.2 y hy x (List.mem_cons_self ..)
      have hyxs : y ∈ xs := by
        have : y ∈ x :: xs := hp.mem_iff.2 (List.mem_append_left _ hy)
        rcases List.mem_cons.1 this with rfl | h
        · exact absurd rfl (hnd₂.2.2 y hy y (List.mem_cons_self ..))
        · exact h
      have hxy : T.MayPrecede x y := hpw₁.1 y hyxs
      have conc : T.Concurrent x y := ⟨hyx.1, hxy.1⟩
      exact ⟨fun c => hxy.2 ⟨conc, c⟩, fun c => hyx.2 ⟨⟨conc.2, conc.1⟩, c⟩⟩
    rw [run_move_front T x ys zs d comm]
    simp only [run]
    congr 1
    funext d'
    apply ih
    · exact ⟨(List.nodup_cons.1 h₁.1).2, hpw₁.2⟩
    · have hs : (ys ++ zs).Sublist (ys ++ x :: zs) :=
        List.Sublist.append_left (List.sublist_cons_self x zs) ys
      exact ⟨h₂.1.sublist hs, h₂.2.sublist hs⟩
    · exact (hp.trans List.perm_middle).cons_inv

/-- A clean view denotes exactly one document. -/
theorem denotes_unique {v : T.View} {d₁ d₂ : T.Doc}
    (h₁ : T.Denotes v d₁) (h₂ : T.Denotes v d₂) : d₁ = d₂ := by
  obtain ⟨l₁, hm₁, hs₁, hr₁⟩ := h₁
  obtain ⟨l₂, hm₂, hs₂, hr₂⟩ := h₂
  have hp : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup hs₁.1 hs₂.1).2
    (fun o => (hm₁ o).trans (hm₂ o).symm)
  have := T.schedule_unique hs₁ hs₂ hp T.empty
  rw [hr₁, hr₂] at this
  exact Option.some.inj this

/-- **Sequential completeness**: a history where each op saw all earlier ones
is a schedule, so it is clean and denotes the sequential result. -/
theorem sequential_clean {l : List T.Op} (hnd : l.Nodup) (hseq : l.Pairwise T.hb)
    {d : T.Doc} (hrun : T.run l T.empty = some d) :
    T.Denotes (fun o => o ∈ l) d :=
  ⟨l, fun _ => Iff.rfl, ⟨hnd, hseq.imp fun h => ⟨T.hb_asymm h, fun hc => hc.1.1 h⟩⟩, hrun⟩

/-- The generic file kind. -/
def toKind : Kind where
  Op := T.Op
  View := T.View
  render ops := fun o => o ∈ ops
  render_perm h := funext fun o => propext (h o)
  Reflected v o := v o
  conserve _ _ h := h
  Clean v := ∃ d, T.Denotes v d

end SeqType
end Mochi
