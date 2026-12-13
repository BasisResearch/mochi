import MochiMmap.ErrorClose
import MochiMmap.ErrnoLocation

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- After the actual errno capture and close, the caller frame reflects the
captured zero-extended error number and retains the original descriptor. -/
theorem LibcCloseReturn.saved_errno_frame (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (d : MachineData) (number : UInt32) (ret : Int64) (t : MachineState)
    (h : LibcCloseReturn owned live (nearCallData (savedErrnoData (closeArgsData d) number) ret) t)
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned (savedErrnoData d number) t.data ∧
      t.data.regs.rbx=d.regs.rbx ∧ t.data.regs.r12.toUInt32=number ∧ live t.data := by
  have hf := ByteReturn.nearLoopFrame owned (savedErrnoData (closeArgsData d) number) ret _ t
    h.toByteReturn hSeparate
  refine ⟨⟨hf.memory,hf.stack,hf.path,hf.r12,hf.r13,hf.r14,hf.r15⟩,h.rbx,?_,h.live⟩
  rw [h.r12]
  exact saved_errno_number (closeArgsData d) number

/-- The errno locator, descriptor move, saved-error load, close CALL and finite
libc returns compose in six steps. Later errno changes cannot replace the
captured value, and all continuation code is derived from the caller frame. -/
theorem error_locate_close_loaded (execute : MachineState → Effects)
    (owned queryOwned : BitVec 64 → Prop) (live closeAvailable : MachineData → Prop)
    (errnoAddress : UInt64) (fd number : UInt32) (fsBase : BitVec 64)
    (queryRuntime closeRuntime : MachineState → Effects) (d : MachineData)
    (pc queryEntry closeEntry stop : Int64) (qa qb qc qz ca cb cc cz : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hqueryCode : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hqueryRuntime : execute ⟨nearCallData d (pc+5),queryEntry⟩=
      queryRuntime ⟨nearCallData d (pc+5),queryEntry⟩)
    (hargsCode : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec closeArgsBytes →
      execute ⟨e,pc+5⟩=stepWith (fetchG fsBase) ⟨e,pc+5⟩)
    (hsaveCode : ∀ e : MachineData, BytesAt e.dmem ((pc+5)+2).toBitVec savedErrnoBytes →
      execute ⟨e,(pc+5)+2⟩=stepWith (fetchG fsBase) ⟨e,(pc+5)+2⟩)
    (hcloseCode : ∀ e : MachineData, BytesAt e.dmem (((pc+5)+2)+3).toBitVec [0xe8,ca,cb,cc,cz] →
      execute ⟨e,((pc+5)+2)+3⟩=stepWith fetchF ⟨e,((pc+5)+2)+3⟩)
    (hcloseRuntime : ∀ e : MachineData,
      execute ⟨e,closeEntry⟩=closeRuntime ⟨e,closeEntry⟩)
    (hcQuery : BytesAt d.dmem pc.toBitVec [0xe8,qa,qb,qc,qz])
    (hcArgs : BytesAt d.dmem (pc+5).toBitVec closeArgsBytes)
    (hcSave : BytesAt d.dmem ((pc+5)+2).toBitVec savedErrnoBytes)
    (hcClose : BytesAt d.dmem (((pc+5)+2)+3).toBitVec [0xe8,ca,cb,cc,cz])
    (hArgsOwned : ∀ i, i < 2 → queryOwned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hSaveOwned : ∀ i, i < 3 → queryOwned (((pc+5)+2).toBitVec+BitVec.ofNat 64 i))
    (hCloseOwned : ∀ i, i < 5 → queryOwned ((((pc+5)+2)+3).toBitVec+BitVec.ofNat 64 i))
    (hErrnoOwned : ∀ i, i < 4 → queryOwned (errnoAddress.toBitVec+BitVec.ofNat 64 i))
    (hInclude : ∀ p, owned p → queryOwned p)
    (hSeparate : ∀ p, queryOwned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (htQuery : queryEntry=pc+5+rel32Offset qa qb qc qz)
    (htClose : closeEntry=(((pc+5)+2)+3)+5+rel32Offset ca cb cc cz)
    (hsQuery : pc ≠ stop) (hsQueryEntry : queryEntry ≠ stop)
    (hsArgs : pc+5 ≠ stop) (hsSave : (pc+5)+2 ≠ stop)
    (hsClose : ((pc+5)+2)+3 ≠ stop) (hsCloseEntry : closeEntry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : live (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (herrno : Mem.loadInt d.dmem errnoAddress.toBitVec 4=some (number.toNat : Int))
    (hfd : d.regs.rbx.toUInt32=fd)
    (hqueryContract : ErrnoLocationContract queryOwned live errnoAddress queryEntry queryRuntime)
    (hcloseContract : LibcCloseContract owned closeAvailable live fd closeEntry closeRuntime)
    (hLiveSlot : ∀ e, OpenLoopFrame queryOwned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word)
    (hCloseAvailable : ∀ e, OpenLoopFrame queryOwned d e → live e →
      closeAvailable (nearCallData (savedErrnoData (closeArgsData e) number) ((((pc+5)+2)+3)+5)))
    (cont : ∀ e : MachineData, OpenLoopFrame owned (savedErrnoData d number) e →
      e.regs.rbx=d.regs.rbx → e.regs.r12.toUInt32=number → live e →
      runsWith execute stop post fuel ⟨e,pc+15⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+4)+2) ⟨d,pc⟩
  apply errno_location_call_loaded execute queryOwned live errnoAddress queryRuntime d pc queryEntry stop
    qa qb qc qz oldCall (fuel+4) post hqueryCode hqueryRuntime hcQuery htQuery hsQuery hsQueryEntry
    hslot havailable halign hqueryContract
  intro r hpc hquery
  have hframe := ByteReturn.nearLoopFrame queryOwned d (pc+5) _ r hquery.frame hSeparate
  have hcArgsNew : BytesAt r.data.dmem (pc+5).toBitVec closeArgsBytes :=
    bytesAt_frame hframe.memory (by simpa [closeArgsBytes] using hArgsOwned) hcArgs
  have hcSaveNew : BytesAt r.data.dmem ((pc+5)+2).toBitVec savedErrnoBytes :=
    bytesAt_frame hframe.memory (by simpa [savedErrnoBytes] using hSaveOwned) hcSave
  have hcCloseNew : BytesAt r.data.dmem (((pc+5)+2)+3).toBitVec [0xe8,ca,cb,cc,cz] :=
    bytesAt_frame hframe.memory (by simpa using hCloseOwned) hcClose
  have hword : Mem.loadInt r.data.dmem r.data.regs.rax.toBitVec 4=some (number.toNat : Int) := by
    rw [hquery.pointer]
    exact (loadInt_frame _ 4 hframe.memory hErrnoOwned).trans herrno
  have hSeparateNew : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ r.data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
    intro p hp i hi
    rw [hframe.stack]
    exact hSeparate p (hInclude p hp) i hi
  have hAlignClose :
      (nearCallData (savedErrnoData (closeArgsData r.data) number) ((((pc+5)+2)+3)+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,savedErrnoData,closeArgsData,hframe.stack] using halign
  have hfdNew : r.data.regs.rbx.toUInt32=fd := by
    rw [hquery.frame.rbx]
    exact hfd
  obtain ⟨closeWord,hCloseWord⟩ := hLiveSlot r.data hframe hquery.live
  change runsWith execute stop post (fuel+4) ⟨r.data,r.pc⟩
  rw [hpc]
  apply error_close_loaded execute owned closeAvailable live fd number fsBase closeRuntime r.data
    (pc+5) closeEntry stop ca cb cc cz closeWord fuel post (hargsCode _ hcArgsNew)
    (hsaveCode _ hcSaveNew) (hcloseCode _ hcCloseNew) (hcloseRuntime _) hcArgsNew hcSaveNew hcCloseNew
    htClose hsArgs hsSave hsClose hsCloseEntry hCloseWord hword
    (hCloseAvailable r.data hframe hquery.live) hAlignClose hfdNew hcloseContract
  intro t hpcFinal hclose _
  obtain ⟨hcFrame,hbx,hnumber,hlive⟩ := hclose.saved_errno_frame owned live r.data number
    ((((pc+5)+2)+3)+5) t hSeparateNew
  have hCaptured : OpenLoopFrame owned (savedErrnoData d number) (savedErrnoData r.data number) :=
    ⟨fun p hp => hframe.memory p (hInclude p hp),hframe.stack,hframe.path,rfl,
      hframe.r13,hframe.r14,hframe.r15⟩
  have hbxOriginal : t.data.regs.rbx=d.regs.rbx := hbx.trans hquery.frame.rbx
  have hrun := cont t.data (hCaptured.trans hcFrame) hbxOriginal hnumber hlive
  change runsWith execute stop post fuel ⟨t.data,t.pc⟩
  rw [hpcFinal]
  simpa only [Int64.add_assoc,show (5+(2+(3+5)) : Int64)=15 by decide] using hrun

end Mochi.Machine.Mmap
