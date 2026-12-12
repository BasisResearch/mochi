import MochiMmap.Executor

namespace Mochi.Machine.Mmap

theorem runsWith_next (execute : MachineState → Effects) (d nextData : MachineData)
    (pc nextPC stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hne : pc ≠ stop)
    (hstep : (execute ⟨d,pc⟩).All (fun t => t.data = nextData ∧ t.pc = nextPC))
    (cont : runsWith execute stop post fuel ⟨nextData,nextPC⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  apply runsWith_summary hne
  apply effects_all_mono _ _ _ ?_ hstep
  intro t ht
  rcases t with ⟨data,nextPc⟩
  rcases ht with ⟨hd,hp⟩
  dsimp only at hd hp
  subst data
  subst nextPc
  exact cont

end Mochi.Machine.Mmap
