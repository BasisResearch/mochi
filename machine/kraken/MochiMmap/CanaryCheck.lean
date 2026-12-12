import MochiMmap.Canary

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

def canaryCheckBytes : List UInt8 :=
  [0x64,0x48,0x2b,0x14,0x25,0x28,0,0,0,0x0f,0x85,0xb8,0,0,0]

theorem canary_check_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec canaryCheckBytes) :
    fetchG fsBase mem pc = some ⟨9,Encoding.plain .W64
      (.sub (.reg (.low .rdx .W64)) (.regOrMem (.mem (canaryAddress fsBase))))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 0 (by decide)
      (d := ⟨9,Encoding.plain .W64
        (.sub (.reg (.low .rdx .W64)) (.regOrMem (.mem (canaryAddress fsBase))))⟩) (by rfl)

theorem canary_check_fetch_9 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec canaryCheckBytes) :
    fetchG fsBase mem (pc+9) = some ⟨6,.branch (some .nz) (pc+199)⟩ := by
  have h := fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 9 (by decide)
    (d := ⟨6,.branch (some .nz) ((pc+.ofNat 9)+6+184)⟩) (by rfl)
  simpa only [fetchG,Int64.add_assoc,show (.ofNat 9 : Int64)=9 by rfl,
    show (9+(6+184) : Int64)=199 by decide] using h

/-- The actual SUB and JNE reach the normal epilogue when the saved canary
matches TLS. The full result word, RAM and remaining registers are preserved. -/
theorem canary_check_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (word : Int) (fuel : Nat)
    (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem pc.toBitVec canaryCheckBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec canaryCheckBytes)
    (hs : ∀ off : Nat, off ∈ [0,9] → pc+.ofNat off ≠ stop)
    (hword : Mem.loadInt d.dmem (fsBase+40#64) 8 = some word)
    (hsaved : d.regs.rdx.toBitVec = BitVec.ofInt 64 word)
    (cont : runsWith execute stop post fuel
      ⟨{ d with
        regs := { d.regs with rdx := 0 }
        status := ⟨false,true,false,true,false,false⟩ },pc+15⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (canary_check_fetch_0 fsBase pc hc) ?_
  rw [canary_sub_equal_all fsBase d pc word _ hword hsaved]
  refine runsWith_step (hcode _ 9 (by decide) hc) (hs 9 (by decide))
    (canary_check_fetch_9 fsBase pc hc) ?_
  simpa only [instruction,Effects.All,CondCode.interp,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,Int64.add_assoc,show (Int64.ofNat 6 : Int64)=6 by rfl,show (9+6 : Int64)=15 by decide] using cont

end Mochi.Machine.Mmap
