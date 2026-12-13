import MochiMmap.LinuxOpen

namespace Mochi.Machine.Mmap

/-- Verified retry iterations compose with Kraken's decreasing-loop theorem.
The finite interruption premise is used here for completion. Each iteration
must separately establish its actual fetched CPU and external-call behavior. -/
theorem linux_open_retry_eventually
    (transition : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (invariant post : WorldState LinuxOpenStream → Prop)
    (initial : WorldState LinuxOpenStream) (n : Nat)
    (hinitial : invariant initial) (hprefix : initial.world.InterruptedPrefix n)
    (hterminal : ∀ s, invariant s → s.world.current ≠ .interrupted →
      Eventually transition post s)
    (hretry : ∀ s, invariant s → s.world.current = .interrupted →
      Eventually transition
        (fun t => invariant t ∧ t.world = s.world.advance) s) :
    Eventually transition post initial := by
  apply reg_dec_loop transition post initial
    (fun k s => invariant s ∧ s.world.InterruptedPrefix k) n
  refine ⟨⟨hinitial,hprefix⟩,?_,?_⟩
  · intro s hs
    exact hterminal s hs.1 ((LinuxOpenStream.prefix_zero s.world).mp hs.2)
  · intro s k hk hs
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ n =>
      rcases (LinuxOpenStream.prefix_succ s.world n).mp hs.2 with ⟨hc,hp⟩
      apply eventually_weaken transition _ _ s ?_ (hretry s hs.1 hc)
      intro t ht
      exact ⟨ht.1,by simpa only [ht.2,Nat.add_sub_cancel] using hp⟩

end Mochi.Machine.Mmap
