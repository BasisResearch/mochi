import MochiMmap.PrefixSafety
import MochiMmap.OpenRetryContext

namespace Mochi.Machine.Mmap

namespace OpenRetryContext

/-- A retry boundary retains the original frame and its next response index. -/
def Boundary (ctx : OpenRetryContext) (s : WorldState LinuxOpenStream) : Prop :=
  ∃ k, s.cpu.pc=ctx.pc ∧ OpenLoopFrame ctx.owned ctx.initial s.cpu.data ∧
    ctx.live s.cpu.data ∧ s.world=ctx.stream.skip k

/-- The loop stops after an admitted terminal response, with the complete result. -/
def Finished (ctx : OpenRetryContext) (s : WorldState LinuxOpenStream) : Prop :=
  ∃ k, ctx.Result k s ∧ (ctx.stream.skip k).current ≠ .interrupted

/-- The cursor distinguishes a completed attempt from its starting state. -/
theorem skip_ne_next (s : LinuxOpenStream) (k : Nat) : s.skip k ≠ s.skip (k+1) := by
  intro h
  have hc := congrArg LinuxOpenStream.cursor h
  simp only [LinuxOpenStream.skip] at hc
  omega

/-- Every loop boundary admits a step before a new boundary or a terminal result. -/
theorem boundary_step (ctx : OpenRetryContext) (s : WorldState LinuxOpenStream)
    (hs : ctx.Boundary s) :
    ctx.Finished s ∨ ∃ mid, worldWithCpu ctx.cpuStep ctx.external s mid ∧
      ∀ t, mid t → Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun u => ctx.Boundary u ∨ ctx.Finished u) t := by
  classical
  rcases s with ⟨⟨e,pc⟩,stream⟩
  rcases hs with ⟨k,hpc,hframe,hlive,hstream⟩
  dsimp only at hpc hframe hlive hstream
  subst pc
  subst stream
  apply Or.inr
  by_cases hi : (ctx.stream.skip k).current=.interrupted
  · have h := ctx.interrupted e k hframe hlive hi
    obtain ⟨mid,ht,hnext⟩ := eventually_guarded h (by
      intro hend
      exact skip_ne_next ctx.stream k hend.2.2.2)
    refine ⟨mid,ht,fun t hp => ?_⟩
    apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ (hnext t hp)
    intro u hu
    exact Or.inl ⟨k+1,hu⟩
  · have h := ctx.attempt e k hframe hlive
    obtain ⟨mid,ht,hnext⟩ := eventually_guarded h (by
      intro hend
      exact skip_ne_next ctx.stream k hend.1)
    refine ⟨mid,ht,fun t hp => ?_⟩
    apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ (hnext t hp)
    intro u hu
    exact Or.inr ⟨k,hu,hi⟩

/-- Safety holds for every finite execution prefix and every response stream. -/
theorem safe_prefix (ctx : OpenRetryContext) (count : Nat) (e : MachineData) (k : Nat)
    (hframe : OpenLoopFrame ctx.owned ctx.initial e) (hlive : ctx.live e) :
    safePrefix (worldWithCpu ctx.cpuStep ctx.external) ctx.Finished count
      ⟨⟨e,ctx.pc⟩,ctx.stream.skip k⟩ := by
  exact safePrefix_loop (worldWithCpu ctx.cpuStep ctx.external) ctx.Finished ctx.Boundary
    ctx.boundary_step count _ ⟨k,rfl,hframe,hlive,rfl⟩

/-- The constructor's initial retry boundary is safe even under infinite EINTR. -/
theorem initial_safe (ctx : OpenRetryContext) (hlive : ctx.live ctx.initial) :
    ∀ count, safePrefix (worldWithCpu ctx.cpuStep ctx.external) ctx.Finished count
      ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  intro count
  simpa only [LinuxOpenStream.skip_zero] using
    ctx.safe_prefix count ctx.initial 0 (OpenLoopFrame.refl ctx.owned ctx.initial) hlive

end OpenRetryContext
end Mochi.Machine.Mmap
