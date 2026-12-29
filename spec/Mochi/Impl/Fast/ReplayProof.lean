import Mochi.Impl.Fast.Cli

namespace Mochi.Impl.Fast.FState

open Mochi.Impl Mochi.Impl.Cli

/-- The successful operation, indexed by the actual record and the state
returned by replay. The lookup witness matters for projections of the log. -/
inductive Replayed (s : FState) : Record Cli.Hash → FState → Prop where
  | submit {k o u} (get : s.objs.getObj cobjC k = some o) (step : s.submit o = some u) :
      Replayed s (.submit k) { u with log := s.log ++ [.submit k] }
  | land {i u} (step : s.land i = some u) :
      Replayed s (.land i) { u with log := s.log ++ [.land i] }

theorem replayed {s t : FState} {r : Record Cli.Hash} (h : s.replay r = .ok t) :
    Replayed s r t := by
  cases r with
  | submit k =>
    simp only [replay] at h
    split at h
    · split at h
      · cases h
        exact .submit ‹_› ‹_›
      · cases h
    · cases h
  | land i =>
    simp only [replay] at h
    split at h
    · cases h
      exact .land ‹_›
    · cases h

/-- Lift a successful step invariant without imposing any condition on errors. -/
theorem replays_preserve {P : FState → Prop}
    (step : ∀ {s t r}, P s → replay s r = .ok t → P t)
    (rs : List (Record Cli.Hash)) {s t : FState} (hs : P s)
    (h : rs.foldlM replay s = .ok t) : P t := by
  induction rs generalizing s with
  | nil => cases h; exact hs
  | cons r rs ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · exact ih (step hs ‹_›) h

/-- Prove an observation of a complete replay from the observation of its tail.
The induction hypothesis starts at the state with the log already updated. -/
theorem replays_induction {P : List (Record Cli.Hash) → FState → FState → Prop}
    (nil : ∀ s, P [] s s)
    (submit : ∀ s t rs k o u, s.objs.getObj cobjC k = some o → s.submit o = some u →
      P rs { u with log := s.log ++ [.submit k] } t → P (.submit k :: rs) s t)
    (land : ∀ s t rs i u, s.land i = some u →
      P rs { u with log := s.log ++ [.land i] } t → P (.land i :: rs) s t) :
    ∀ rs s t, List.foldlM replay s rs = .ok t → P rs s t := by
  intro rs s t h
  induction rs generalizing s with
  | nil => cases h; exact nil _
  | cons r rs ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · next u hr =>
      cases replayed hr with
      | submit hg hs => exact submit _ _ _ _ _ _ hg hs (ih _ h)
      | land hl => exact land _ _ _ _ _ hl (ih _ h)

end Mochi.Impl.Fast.FState
