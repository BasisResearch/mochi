module

public import MochiMmap.Execute

@[expose] public section
namespace Mochi.Machine.Mmap

/-- Finite total correctness for an instruction engine with explicit runtime
summaries. Each summary must use the standard instruction effects interface. -/
def runsWith (execute : MachineState → Effects) (stop : Int64)
    (post : MachineState → Prop) : Nat → MachineState → Prop
  | fuel, s => if s.pc = stop then post s else
    match fuel with
    | 0 => False
    | n + 1 => (execute s).All (runsWith execute stop post n)

/-- The original fetched-instruction engine is an exact instance. -/
theorem runsWith_base (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (stop : Int64) (post : MachineState → Prop) (fuel : Nat) (s : MachineState) :
    runsWith (stepWith lookup) stop post fuel s = returnsWith lookup stop post fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold runsWith returnsWith
    by_cases hs : s.pc = stop
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      rw [funext ih]

/-- One concrete, decoded C instruction in the selected execution engine. -/
theorem runsWith_step {execute : MachineState → Effects}
    {s : MachineState} {stop : Int64} {post : MachineState → Prop} {n : Nat}
    {lookup : DataMem → Int64 → Option Encoding.Decoded} {decoded : Encoding.Decoded}
    (hcode : execute s = stepWith lookup s) (hne : s.pc ≠ stop)
    (hf : lookup s.data.dmem s.pc = some decoded)
    (h : (instruction decoded s).All (runsWith execute stop post n)) :
    runsWith execute stop post (n+1) s := by
  simpa only [runsWith, hne, ↓reduceIte, hcode, stepWith, hf] using h

/-- A summary's entire effects tree must satisfy the remaining program. -/
theorem runsWith_summary {execute : MachineState → Effects}
    {s : MachineState} {stop : Int64} {post : MachineState → Prop} {n : Nat}
    (hne : s.pc ≠ stop) (h : (execute s).All (runsWith execute stop post n)) :
    runsWith execute stop post (n+1) s := by
  simpa only [runsWith, hne, ↓reduceIte] using h

/-- A finite execution satisfies every larger instruction/summary bound. -/
theorem runsWith_fuel_mono {execute : MachineState → Effects}
    {stop : Int64} {post : MachineState → Prop} {n m : Nat} {s : MachineState}
    (hle : n ≤ m) (h : runsWith execute stop post n s) :
    runsWith execute stop post m s := by
  induction n generalizing m s with
  | zero =>
    by_cases hs : s.pc = stop
    · rw [runsWith.eq_def]
      dsimp only
      rw [ite_eq_left hs]
      simpa only [runsWith, hs, ↓reduceIte] using h
    · simpa only [runsWith, hs, ↓reduceIte] using h
  | succ n ih =>
    by_cases hs : s.pc = stop
    · rw [runsWith.eq_def]
      dsimp only
      rw [ite_eq_left hs]
      simpa only [runsWith, hs, ↓reduceIte] using h
    · cases m with
      | zero => omega
      | succ m =>
        rw [runsWith.eq_def] at h ⊢
        dsimp only at h ⊢
        rw [ite_eq_right hs] at h ⊢
        exact effects_all_mono _ _ _ (fun t ht => ih (by omega) ht) h

/-- A single runtime entry overrides the ordinary fetched instruction engine. -/
def withRuntime (entry : Int64) (runtime : MachineState → Effects) (s : MachineState) : Effects :=
  if s.pc = entry then runtime s else stepWith fetchC s

theorem withRuntime_code (entry : Int64) (runtime : MachineState → Effects)
    (s : MachineState) (h : s.pc ≠ entry) :
    withRuntime entry runtime s = stepWith fetchC s := by simp only [withRuntime, h, ↓reduceIte]

theorem withRuntime_call (entry : Int64) (runtime : MachineState → Effects)
    (s : MachineState) (h : s.pc = entry) :
    withRuntime entry runtime s = runtime s := by simp only [withRuntime, h, ↓reduceIte]

/-- Runtime dispatch for any of the conservative byte decoders. -/
def withRuntimeUsing (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (entry : Int64) (runtime : MachineState → Effects) (s : MachineState) : Effects :=
  if s.pc = entry then runtime s else stepWith lookup s

theorem withRuntimeUsing_base (entry : Int64) (runtime : MachineState → Effects) :
    withRuntimeUsing fetchC entry runtime = withRuntime entry runtime := rfl

theorem withRuntimeUsing_code (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (entry : Int64) (runtime : MachineState → Effects) (s : MachineState) (h : s.pc ≠ entry) :
    withRuntimeUsing lookup entry runtime s = stepWith lookup s := by
  simp only [withRuntimeUsing, h, ↓reduceIte]

theorem withRuntimeUsing_call (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (entry : Int64) (runtime : MachineState → Effects) (s : MachineState) (h : s.pc = entry) :
    withRuntimeUsing lookup entry runtime s = runtime s := by
  simp only [withRuntimeUsing, h, ↓reduceIte]

theorem runsWith_post_mono {execute : MachineState → Effects}
    {stop : Int64} {P Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (hpost : ∀ t, P t → Q t) (h : runsWith execute stop P n s) :
    runsWith execute stop Q n s := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s.pc = stop
    · simpa only [runsWith, hs, ↓reduceIte] using hpost s (by
        simpa only [runsWith, hs, ↓reduceIte] using h)
    · simpa only [runsWith, hs, ↓reduceIte] using h
  | succ n ih =>
    by_cases hs : s.pc = stop
    · simpa only [runsWith, hs, ↓reduceIte] using hpost s (by
        simpa only [runsWith, hs, ↓reduceIte] using h)
    · rw [runsWith.eq_def] at h ⊢
      dsimp only at h ⊢
      rw [ite_eq_right hs] at h ⊢
      exact effects_all_mono _ _ _ (fun t ht => ih ht) h

end Mochi.Machine.Mmap
