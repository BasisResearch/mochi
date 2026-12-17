import Mochi

/-! Exact approval boundaries. These ascriptions reject additional premises,
retained exclusions, changed conclusions, or a different store/load pairing. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

example : ∀ (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState),
    FState.load o l = .ok st → ACmd.refusalCommits cmd = false →
    ∀ (n : Nat), exitOf (runAOn cmd inp o l st) = some n → refusalCode n = true →
      NoEffect (runAOn cmd inp o l st) := @refusal_has_no_effect

open Mochi.Impl.Agent.RefreshModePolicy

example : ∀ (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) (b : ByteArray), files.lookup p = some b → touched base now dirty p = true →
    Keeps ⟨b, modeAt now p⟩ (finish files base now next dirty post blocked p) := @proposed_C3

example (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) (b : ByteArray) (hp : files.lookup p = some b)
    (ht : touched base now dirty p = true) :
    Keeps ⟨b, modeAt now p⟩ (finishFast files base now next dirty post blocked p) := by
  rw [finishFast_eq]
  exact proposed_C3 _ _ _ _ _ _ _ _ _ hp ht
