import MochiMmap.World
import MochiMmap.Safety

namespace Mochi.Machine.Mmap

/-- All states in a finite transition prefix are admitted until its finish predicate. -/
def safePrefix {State : Type} (transition : State → (State → Prop) → Prop) (finish : State → Prop) :
    Nat → State → Prop
  | 0, _ => True
  | n+1, s => finish s ∨ ∃ mid, transition s mid ∧
      ∀ t, mid t → safePrefix transition finish n t

theorem safePrefix_down {State : Type} {transition : State → (State → Prop) → Prop}
    {finish : State → Prop} {n : Nat} {s : State}
    (h : safePrefix transition finish (n+1) s) : safePrefix transition finish n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rcases h with hf | ⟨mid,ht,hnext⟩
    · exact Or.inl hf
    · exact Or.inr ⟨mid,ht,fun t hp => ih (hnext t hp)⟩

theorem safePrefix_finish {State : Type} (transition : State → (State → Prop) → Prop)
    (finish : State → Prop) (n : Nat) (s : State) (h : finish s) :
    safePrefix transition finish n s := by
  cases n with
  | zero => trivial
  | succ n => exact Or.inl h

/-- A finite admitted block preserves the prefix safety supplied at its endpoint. -/
theorem eventually_safePrefix {State : Type} {transition : State → (State → Prop) → Prop}
    {finish post : State → Prop} {n : Nat} {s : State} (h : Eventually transition post s)
    (hpost : ∀ t, post t → safePrefix transition finish n t) :
    safePrefix transition finish n s := by
  induction h generalizing n with
  | done s hp => exact hpost s hp
  | step s mid ht hnext ih =>
    cases n with
    | zero => trivial
    | succ n =>
      exact Or.inr ⟨mid,ht,fun t hp => ih t hp (fun u hu => safePrefix_down (hpost u hu))⟩

/-- A loop that takes an admitted step before returning to its invariant is safe
for every finite prefix, including executions with no terminal iteration. -/
theorem safePrefix_loop {State : Type} (transition : State → (State → Prop) → Prop)
    (finish invariant : State → Prop)
    (hstep : ∀ s, invariant s → finish s ∨ ∃ mid, transition s mid ∧
      ∀ t, mid t → Eventually transition (fun u => invariant u ∨ finish u) t) :
    ∀ n s, invariant s → safePrefix transition finish n s := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro s hs
    rcases hstep s hs with hf | ⟨mid,ht,hnext⟩
    · exact Or.inl hf
    · refine Or.inr ⟨mid,ht,fun t hp => ?_⟩
      apply eventually_safePrefix (hnext t hp)
      intro u hu
      rcases hu with hi | hf
      · exact ih u hi
      · exact safePrefix_finish transition finish n u hf

/-- The generic transition predicate agrees with the existing CPU safety predicate. -/
theorem safePrefix_cpu (execute : MachineState → Effects) (stop : Int64) (n : Nat)
    (s : MachineState) :
    safePrefix (fun t post => (execute t).All post) (fun t => t.pc=stop) n s =
      safeForWith execute stop n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hs : s.pc=stop
    · simp only [safePrefix,safeForWith,hs,↓reduceIte,true_or]
    · simp only [safePrefix,safeForWith,hs,↓reduceIte,false_or]
      apply propext
      constructor
      · rintro ⟨mid,ht,hnext⟩
        apply effects_all_mono _ _ _ (fun t hp => ?_) ht
        simpa only [ih] using hnext t hp
      · intro ht
        refine ⟨safeForWith execute stop n,ht,fun t hp => ?_⟩
        simpa only [ih] using hp

/-- A reached endpoint distinct from the initial state follows an admitted step. -/
theorem eventually_guarded {State : Type} {transition : State → (State → Prop) → Prop}
    {post : State → Prop} {s : State} (h : Eventually transition post s) (hn : ¬post s) :
    ∃ mid, transition s mid ∧ ∀ t, mid t → Eventually transition post t := by
  cases h with
  | done s hp => exact False.elim (hn hp)
  | step s mid ht hnext => exact ⟨mid,ht,hnext⟩



/-- A finite completed block admits every prefix until its proved endpoint. -/
theorem eventually_safe_prefixes {State : Type}
    {transition : State → (State → Prop) → Prop} {post : State → Prop} {s : State}
    (h : Eventually transition post s) :
    ∀ count, safePrefix transition post count s := by
  intro count
  exact eventually_safePrefix h (fun t ht => safePrefix_finish transition post count t ht)

/-- Prefix safety composes through every proved intermediate boundary. -/
theorem safePrefix_bind {State : Type}
    (transition : State → (State → Prop) → Prop) (middle finish : State → Prop)
    (count : Nat) (s : State)
    (hSafe : safePrefix transition middle count s)
    (hFinish : ∀ t, middle t → safePrefix transition finish count t) :
    safePrefix transition finish count s := by
  induction count generalizing s with
  | zero => trivial
  | succ count ih =>
    rcases hSafe with hm | ⟨mid,ht,hnext⟩
    · exact hFinish s hm
    · refine Or.inr ⟨mid,ht,fun t hp => ?_⟩
      exact ih t (hnext t hp) (fun u hu => safePrefix_down (hFinish u hu))


end Mochi.Machine.Mmap
