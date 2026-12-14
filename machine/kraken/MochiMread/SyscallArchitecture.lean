/- Adapted from buzzsaw FizzBuzz/KrakenSyscall/Architecture.lean.
Copyright (c) 2026 Kiran Gopinathan. MIT license in machine/kraken/LICENSE-buzzsaw. -/

import Kraken.X64.Semantics
import Kraken.Mem
import MochiMread.LineComplete

namespace Mochi.Machine.Mread.Syscall
/-- The unprefixed long-mode opcode consumes exactly its two bytes. -/
def decode : List UInt8 → Option (List UInt8)
  | 0x0f :: 0x05 :: rest => some rest
  | _ => none

/-- Fetch both opcode bytes from current ordinary RAM. -/
def fetch (m : DataMem) (pc : Int64) : Bool :=
  match m.get? pc.toBitVec with
  | some 0x0f => m.get? (pc.toBitVec+1) == some 0x05
  | _ => false

/-- Architectural full flags accompany the six arithmetic status bits. -/
def projectFlags (f : BitVec 64) : StatusFlags :=
  ⟨f[0],f[2],f[4],f[6],f[7],f[11]⟩

/-- Linux's pinned entry comment specifies clearing RF before the R11 save. -/
def savedFlags (f : BitVec 64) : BitVec 64 := f &&& ~~~(0x10000#64)

/-- Selected CPU configuration and selectors for the admitted long-mode entry. -/
structure Config where
  longMode : Bool
  cs64 : Bool
  syscallEnabled : Bool
  userCPL : Nat
  fredDisabled : Bool
  cetDisabled : Bool
  lstar : UInt64
  star : BitVec 64
  flagMask : BitVec 64
  deriving Repr

/-- Carry the external state through the architectural entry projection. -/
structure Input (Pending : Type) where
  state : MachineState
  flags : BitVec 64
  config : Config
  pending : Pending

/-- Admit lower-canonical userspace, a canonical kernel target, RF-clear flags
and the stated long-mode configuration with CET and FRED disabled. -/
def Admitted {P : Type} (s : Input P) : Prop :=
  s.config.longMode=true ∧ s.config.cs64=true ∧ s.config.syscallEnabled=true ∧
  s.config.userCPL=3 ∧ s.config.cetDisabled=true ∧ s.config.fredDisabled=true ∧
  s.flags[16]=false ∧
  0 ≤ s.state.pc.toInt ∧ s.state.pc.toInt+2 < 2^47 ∧
  (s.config.lstar.toNat < 2^47 ∨ 2^64-2^47 ≤ s.config.lstar.toNat) ∧
  s.state.data.status=projectFlags s.flags

/-- The architectural entry event exposes the saved CPU and kernel target. -/
structure Entry (Pending : Type) where
  origin : Input Pending
  kernel : MachineData
  kernelRIP : UInt64
  kernelFlags : BitVec 64
  csSelector : BitVec 16
  ssSelector : BitVec 16
  cpl : Nat
  next : Int64
  pending : Pending

/-- Entry projection: no stack access, no memory effect and no Linux result. -/
def enter {P : Type} (s : Input P) : Entry P :=
  let next := s.state.pc+2
  let saved := savedFlags s.flags
  let masked := saved &&& ~~~s.config.flagMask
  let cs := (s.config.star >>> 32).setWidth 16 &&& 0xfffc#16
  { origin := s
    kernel := {s.state.data with
      regs := {s.state.data.regs with rcx := UInt64.ofBitVec next.toBitVec, r11 := UInt64.ofBitVec saved}
      status := projectFlags masked}
    kernelRIP := s.config.lstar, kernelFlags := masked
    csSelector := cs, ssSelector := (s.config.star >>> 32).setWidth 16+8, cpl := 0, next := next
    pending := s.pending }

/-- Effects remain original Kraken grants/continuations. Only an explicit handler
can consume entry; the instruction itself has no successful-return continuation. -/
def interp {P : Type} (s : Input P) (trap : Entry P → Effects) : Effects :=
  .require_exec_access ⟨s.state.pc,s.state.pc+2⟩ (fun _ => trap (enter s))

theorem decode_exact (rest : List UInt8) : decode ([0x0f,0x05]++rest)=some rest := rfl

theorem decode_consumption (bs rest : List UInt8) (h : decode bs=some rest) :
    bs=[0x0f,0x05]++rest := by
  unfold decode at h
  split at h <;> simp_all

theorem fetch_exact (m : DataMem) (pc : Int64)
    (a : m.get? pc.toBitVec=some 0x0f) (b : m.get? (pc.toBitVec+1)=some 0x05) :
    fetch m pc=true := by unfold fetch; rw [a,b]; rfl

theorem fetch_missing_first (m : DataMem) (pc : Int64) (h : m.get? pc.toBitVec=none) :
    fetch m pc=false := by unfold fetch; rw [h]

theorem fetch_missing_second (m : DataMem) (pc : Int64)
    (h : m.get? (pc.toBitVec+1)=none) : fetch m pc=false := by
  unfold fetch
  split <;> simp_all

theorem fetch_current (m n : DataMem) (pc : Int64)
    (a : m.get? pc.toBitVec=n.get? pc.toBitVec)
    (b : m.get? (pc.toBitVec+1)=n.get? (pc.toBitVec+1)) : fetch m pc=fetch n pc := by
  unfold fetch
  rw [a,b]

theorem entry_saves {P : Type} (s : Input P) :
    (enter s).kernel.regs.rcx=UInt64.ofBitVec (s.state.pc+2).toBitVec ∧
    (enter s).kernel.regs.r11=UInt64.ofBitVec (savedFlags s.flags) ∧
    (enter s).kernelFlags=savedFlags s.flags &&& ~~~s.config.flagMask ∧
    (enter s).kernelRIP=s.config.lstar ∧ (enter s).next=s.state.pc+2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem entry_frame {P : Type} (s : Input P) :
    (enter s).kernel.dmem=s.state.data.dmem ∧
    (enter s).kernel.zmms=s.state.data.zmms ∧
    (enter s).kernel.regs.rsp=s.state.data.regs.rsp ∧
    (enter s).pending=s.pending := ⟨rfl,rfl,rfl,rfl⟩

theorem entry_register_frame {P : Type} (s : Input P) (r : Reg64)
    (hc : r≠.rcx) (hj : r≠.r11) :
    (enter s).kernel.regs.get64 r=s.state.data.regs.get64 r := by
  cases r <;> simp_all [enter,Reg64s.get64]

/-- A successful current fetch supplies both actual opcode bytes. -/
theorem fetch_sound (m : DataMem) (pc : Int64) (h : fetch m pc=true) :
    m.get? pc.toBitVec=some 0x0f ∧ m.get? (pc.toBitVec+1)=some 0x05 := by
  unfold fetch at h
  split at h <;> simp_all

theorem saved_rf_clear (f : BitVec 64) : (savedFlags f)[16]=false := by
  simp [savedFlags]

/-- All original modeled arithmetic flags survive RF clearing in the save. -/
theorem saved_projection (f : BitVec 64) : projectFlags (savedFlags f)=projectFlags f := by
  simp [projectFlags,savedFlags]

/-- The supported RF-clear domain agrees with the full-RFLAGS save. -/
theorem saved_when_rf_clear (f : BitVec 64) (clear : f[16]=false) : savedFlags f=f := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [savedFlags,BitVec.getElem_and,BitVec.getElem_not]
  by_cases eq : i=16
  · subst i; simp [clear]
  · have mask : (0x10000#64)[i]=false := by
      simp only [BitVec.getElem_eq_testBit_toNat]
      change (2^16 : Nat).testBit i=false
      exact Nat.testBit_two_pow_of_ne (Ne.symm eq)
    simp [mask]

/-- The admitted next PC has the exact nonwrapping userspace address. -/
theorem next_nonwrapping {P : Type} (s : Input P) (ok : Admitted s) :
    (enter s).next.toInt=s.state.pc.toInt+2 ∧
    0≤(enter s).next.toInt ∧ (enter s).next.toInt<2^47 := by
  obtain ⟨_,_,_,_,_,_,_,lo,hi,_,_⟩ := ok
  have value : (s.state.pc+2).toInt=s.state.pc.toInt+2 := by
    rw [Int64.toInt_add]
    change (s.state.pc.toInt+2).bmod (2^64)=s.state.pc.toInt+2
    rw [Int.bmod_eq_emod_of_lt,Int.emod_eq_of_lt] <;> omega
  exact ⟨value,by change 0≤(s.state.pc+2).toInt; rw [value]; omega,
    by change (s.state.pc+2).toInt<2^47; rw [value]; exact hi⟩

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall

/-- One full RF-clear flag word realizing the six modeled arithmetic flags. -/
def flagsForStatus : StatusFlags → BitVec 64
  | ⟨carry,parity,auxiliary,zero,sign,overflow⟩ =>
    BitVec.ofNat 64 (2+carry.toNat+4*parity.toNat+16*auxiliary.toNat+
      64*zero.toNat+128*sign.toNat+2048*overflow.toNat)

/-- Every modeled arithmetic status has an exact full-flags realization. -/
theorem flags_for_status_projection (status : StatusFlags) :
    projectFlags (flagsForStatus status)=status := by
  rcases status with ⟨carry,parity,auxiliary,zero,sign,overflow⟩
  cases carry <;> cases parity <;> cases auxiliary <;> cases zero <;>
    cases sign <;> cases overflow <;> decide

/-- The realizing word lies in the syscall entry's explicit RF-clear domain. -/
theorem flags_for_status_rf_clear (status : StatusFlags) :
    (flagsForStatus status)[16]=false := by
  rcases status with ⟨carry,parity,auxiliary,zero,sign,overflow⟩
  cases carry <;> cases parity <;> cases auxiliary <;> cases zero <;>
    cases sign <;> cases overflow <;> decide

/-- Legal hardware mode and a nonwrapping user PC give an inhabited entry interface. -/
theorem syscall_input_admitted {Pending : Type} (pending : Pending)
    (state : MachineState) (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0 ≤ state.pc.toInt ∧ state.pc.toInt+2 < 2^47)
    (target : config.lstar.toNat < 2^47 ∨ 2^64-2^47 ≤ config.lstar.toNat) :
    Admitted ⟨state,flagsForStatus state.data.status,config,pending⟩ := by
  obtain ⟨long,wide,enabled,privilege,cet,fred⟩ := mode
  exact ⟨long,wide,enabled,privilege,cet,fred,flags_for_status_rf_clear _,user.1,user.2,target,
    (flags_for_status_projection _).symm⟩

end Mochi.Machine.Mread.Syscall
