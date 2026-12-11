module

public import MochiMmap.Decode
public import Kraken.X64.OmniSemantics
import all Kraken.X64.Semantics
import all Kraken.Mem

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding

def decodeExact (pc : Int64) (bytes : List UInt8) : Option Decoded :=
  match decodeOne pc bytes with
  | some (d, []) => some d
  | _ => none

/-- Incremental instruction fetch from the current memory, capped at 15 bytes. -/
def fetchAux (read : Nat → Option UInt8) (pc : Int64) :
    Nat → List UInt8 → Option Decoded
  | fuel, bytes =>
    match decodeExact pc bytes with
    | some d => some d
    | none => match fuel with
      | 0 => none
      | n + 1 => match read bytes.length with
        | none => none
        | some b => fetchAux read pc n (bytes ++ [b])

def fetch (m : DataMem) (pc : Int64) : Option Decoded :=
  fetchAux (fun i => m.get? (pc.toBitVec + BitVec.ofNat 64 i)) pc 15 []

/-- Execute the decoded instruction through the pinned Kraken semantics.
ENDBR64 advances the PC under the premise that CET enforcement is disabled. -/
def instruction (d : Decoded) (s : MachineState) : Effects :=
  let p : Std.Rco Int64 := ⟨s.pc, s.pc + .ofNat d.size⟩
  let next := fun t => Effects.done ⟨t, p.upper⟩
  let jump := fun pc t => Effects.done ⟨t, pc⟩
  match d.kind with
  | .instruction i => @Instr.interp ⟨fun _ => -1⟩ i s.data p next jump
  | .branch cc target =>
      .require_exec_access p fun _ =>
        match cc with
        | none => jump target s.data
        | some cc => if cc.interp s.data.status then jump target s.data else next s.data
  | .endbr64 => .require_exec_access p fun _ => next s.data

def step (s : MachineState) : Effects :=
  match fetch s.data.dmem s.pc with
  | none => .unimplemented "unsupported instruction bytes"
  | some d => instruction d s

/-- Finite total-correctness predicate. Every nondeterministic flag choice must
return within the instruction bound. Unmapped loads and unsupported instructions
make this predicate false through Kraken's `Effects.All`. -/
def returns (stop : Int64) (post : MachineState → Prop) : Nat → MachineState → Prop
  | fuel, s => if s.pc = stop then post s else
    match fuel with
    | 0 => False
    | n + 1 => (step s).All (returns stop post n)

theorem returns_step {s : MachineState} {stop : Int64} {post : MachineState → Prop}
    {n : Nat} {d : Encoding.Decoded} (hne : s.pc ≠ stop)
    (hf : fetch s.data.dmem s.pc = some d)
    (h : (instruction d s).All (returns stop post n)) :
    returns stop post (n + 1) s := by
  simpa only [returns, hne, ↓reduceIte, step, hf] using h


def BytesAt (m : DataMem) (p : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i, i < bs.length → m.get? (p + BitVec.ofNat 64 i) = some bs[i]!

/-- Read requests accepted by this first single-thread model are ordinary
allocated RAM accesses. `Effects.All` rejects MMIO and checks every flag choice.
The loader and mapping contracts supply readable memory and executable code. -/
def ForeachInitial (s : MachineState) (stop : Int64) : Prop :=
  s.pc = 0 ∧ stop ≠ 0 ∧ stop ≠ 4 ∧
  fetch s.data.dmem 0 = some ⟨4, .endbr64⟩ ∧
  fetch s.data.dmem 4 = some ⟨1, .instruction (.regular .W64 .W64 .ret)⟩ ∧
  Mem.loadInt s.data.dmem (s.data.regs.get64 .rsp) 8 = some stop.toInt

/-- The foreach callback returns immediately, preserving all data except RSP,
which pops the System V return address. -/
theorem foreach_returns (s : MachineState) (stop : Int64)
    (h : ForeachInitial s stop) :
    returns stop (fun t => t.data =
      { s.data with regs := s.data.regs.set64 .rsp (s.data.regs.get64 .rsp + 8) }) 2 s := by
  obtain ⟨hpc, h0, h4, hf0, hf4, hr⟩ := h
  cases s with
  | mk data pc =>
    dsimp at hpc
    subst pc
    simp only [returns, h0, Ne.symm h0, ↓reduceIte, step, hf0, instruction,
      Effects.All, show (0 : Int64) + Int64.ofNat 4 = 4 from rfl]
    simp only [returns, Ne.symm h4, ↓reduceIte, step, hf4, instruction,
      Instr.interp, Operation.interp, MachineData.load, hr, Effects.All]
    simp [returns, Int64.ofBitVec_toBitVec]

end Mochi.Machine.Mmap
