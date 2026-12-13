import MochiMmap.OpenRetryContext

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

namespace OpenRetryContext

/-- A terminal error's actual locator CALL and three decision instructions
reach the non-EINTR branch with the exact errno and original caller frame. -/
theorem terminal_errno (ctx : OpenRetryContext) (e : MachineData) (number : UInt32)
    (errorPC : Int64) (hframe : OpenLoopFrame ctx.owned ctx.initial e) (hlive : ctx.live e)
    (hnumber : number ≠ 4)
    (herrno : Mem.loadInt e.dmem ctx.errnoAddress.toBitVec 4=some (number.toNat : Int))
    (htError : errorPC=(ctx.callPC+11)+16+rel32Offset ctx.ea ctx.eb ctx.ec ctx.ez)
    (hsQuery : ctx.callPC+11 ≠ errorPC) (hsEntry : ctx.queryEntry ≠ errorPC)
    (hsDecision : ∀ off : Nat, off ∈ [0,2,5] → ((ctx.callPC+11)+5)+.ofNat off ≠ errorPC) :
    runsWith (optionalCpuEngine ctx.cpuStep) errorPC
      (fun t => OpenLoopFrame ctx.owned ctx.initial t.data ∧ ctx.live t.data ∧
        t.data.regs.rbx=e.regs.rbx ∧ t.data.regs.rdi.toUInt32=number)
      5 ⟨e,ctx.callPC+11⟩ := by
  obtain ⟨_,_,_,hcQuery,hcDecision,_⟩ := open_loop_bytes_fields ctx.large
    ctx.a ctx.b ctx.c ctx.z ctx.qa ctx.qb ctx.qc ctx.qz ctx.ea ctx.eb ctx.ec ctx.ez
    ctx.pc ctx.callPC ctx.callPC_eq (ctx.loaded e hframe)
  obtain ⟨_,_,hDecisionOwned,_⟩ := open_loop_owned_fields ctx.owned ctx.large ctx.pc ctx.callPC
    ctx.callPC_eq ctx.codeOwned
  obtain ⟨word,hslot⟩ := ctx.liveSlot e hframe hlive
  have hSeparate : ∀ p, ctx.queryOwned p → ∀ i, i < 8 →
      p ≠ e.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
    simpa only [hframe.stack] using ctx.querySeparate
  have hAlign : (nearCallData e ((ctx.callPC+11)+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,hframe.stack] using ctx.callAlign
  have hDifferent : (number.toBitVec == 4#32)=false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    exact hnumber (UInt32.toBitVec_inj.mp heq)
  apply open_errno_path_loaded (optionalCpuEngine ctx.cpuStep) ctx.queryOwned ctx.live
    ctx.errnoAddress ctx.queryRuntime ctx.fsBase e (ctx.callPC+11) ctx.queryEntry errorPC
    ctx.qa ctx.qb ctx.qc ctx.qz ctx.ea ctx.eb ctx.ec ctx.ez number word 0 _
    (ctx.queryCode e hcQuery) (ctx.queryRuntimeCode _) ctx.decisionCode hcQuery hcDecision
    ctx.queryTarget hsQuery hsEntry hsDecision hslot hSeparate
    (fun i hi => ctx.queryInclude _ (hDecisionOwned i hi)) ctx.errnoOwned herrno
    (ctx.liveCall e _ hlive) hAlign ctx.queryContract ctx.liveFrame
  intro t hpc hreturned hdi _
  have hpcFinal : t.pc=errorPC := by
    simpa only [hDifferent,Bool.false_eq_true,↓reduceIte,htError] using hpc
  have hqueryFrame := ByteReturn.nearLoopFrame ctx.queryOwned e ((ctx.callPC+11)+5) _ t
    hreturned.frame hSeparate
  have hfinal : OpenLoopFrame ctx.owned ctx.initial t.data ∧ ctx.live t.data ∧
      t.data.regs.rbx=e.regs.rbx ∧ t.data.regs.rdi.toUInt32=number :=
    ⟨hframe.trans (hqueryFrame.mono ctx.queryInclude),hreturned.live,hreturned.frame.rbx,
      by rw [hdi]; exact UInt32.toUInt32_toUInt64 number⟩
  simpa only [runsWith,hpcFinal,↓reduceIte] using hfinal

/-- The complete open stage distinguishes an exact descriptor continuation
from the terminal error's prepared errno branch and retains the world index. -/
def TerminalResult (ctx : OpenRetryContext) (errorPC : Int64) (n : Nat)
    (t : WorldState LinuxOpenStream) : Prop :=
  t.world=ctx.stream.skip (n+1) ∧ OpenLoopFrame ctx.owned ctx.initial t.cpu.data ∧
  ctx.live t.cpu.data ∧
  match (ctx.stream.skip n).current with
    | .interrupted => False
    | .descriptor fd _ => t.cpu.pc=ctx.pc+104 ∧ t.cpu.data.regs.rbx=fd.toUInt64
    | .error number _ _ _ => t.cpu.pc=errorPC ∧ t.cpu.data.regs.rdi.toUInt32=number

/-- Every finite EINTR prefix reaches the emitted descriptor continuation or
executes the terminal errno lookup/decision with its exact positive number. -/
theorem terminal_complete (ctx : OpenRetryContext) (n : Nat) (errorPC : Int64)
    (hlive : ctx.live ctx.initial) (hprefix : ctx.stream.InterruptedPrefix n)
    (htError : errorPC=(ctx.callPC+11)+16+rel32Offset ctx.ea ctx.eb ctx.ec ctx.ez)
    (hsQuery : ctx.callPC+11 ≠ errorPC) (hsEntry : ctx.queryEntry ≠ errorPC)
    (hsDecision : ∀ off : Nat, off ∈ [0,2,5] → ((ctx.callPC+11)+5)+.ofNat off ≠ errorPC) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external) (ctx.TerminalResult errorPC n)
      ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  have h := ctx.complete n hlive hprefix
  refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ h ?_
  intro t ht
  obtain ⟨hresult,hterminal⟩ := ht
  rcases hresult with ⟨hworld,hpc,hframe,hli,hbx,_,herrno⟩
  cases hreply : (ctx.stream.skip n).current with
  | interrupted => exact False.elim (hterminal hreply)
  | descriptor fd signed =>
    have hp : t.cpu.pc=ctx.pc+104 := by
      simpa only [hreply,LinuxOpenReply.result_sign,Bool.false_eq_true,↓reduceIte] using hpc
    have hb : t.cpu.data.regs.rbx=fd.toUInt64 := by
      simpa only [hreply,LinuxOpenReply.result] using hbx
    exact .done _ ⟨hworld,hframe,hli,by simpa only [hreply] using And.intro hp hb⟩
  | error number positive signed terminal =>
    have hp : t.cpu.pc=ctx.callPC+11 := by
      simpa only [hreply,LinuxOpenReply.result_sign,↓reduceIte,Int64.add_assoc,
        show (5+6 : Int64)=11 by decide] using hpc
    have he : Mem.loadInt t.cpu.data.dmem ctx.errnoAddress.toBitVec 4=some (number.toNat : Int) := by
      simpa [hreply,LinuxOpenReply.errorNumber] using herrno
    have hrun := ctx.terminal_errno t.cpu.data number errorPC hframe hli terminal he
      htError hsQuery hsEntry hsDecision
    have hafter := runsWith_optional_world ctx.cpuStep ctx.external errorPC _ 5
      ⟨t.cpu.data,ctx.callPC+11⟩ t.world hrun
    have hstart : Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun s => s.cpu.pc=errorPC ∧
          (OpenLoopFrame ctx.owned ctx.initial s.cpu.data ∧ ctx.live s.cpu.data ∧
            s.cpu.data.regs.rbx=t.cpu.data.regs.rbx ∧ s.cpu.data.regs.rdi.toUInt32=number) ∧
          s.world=t.world) t := by
      rcases t with ⟨⟨d,nextPC⟩,world⟩
      dsimp only at hp hafter
      subst nextPC
      exact hafter
    apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ hstart
    intro s hs
    rcases hs with ⟨hpcFinal,⟨hframeFinal,hliveFinal,_,hnumberFinal⟩,hworldFinal⟩
    refine ⟨hworldFinal.trans hworld,hframeFinal,hliveFinal,?_⟩
    simpa only [hreply] using And.intro hpcFinal hnumberFinal

end OpenRetryContext
end Mochi.Machine.Mmap
