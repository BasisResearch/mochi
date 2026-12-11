module

public import Kraken.X64.Semantics
import all Kraken.X64.Syntax

@[expose] public section

/-!
Restricted field decoder adapted from buzzsaw's FizzBuzz/NpElf/Decoder.lean
and PrefixEncoding.lean at the local pinned checkout. See vendor/buzzsaw/LICENSE.
The selected opcode fields form part of the machine model. Rejection makes
execution unsupported. No expected symbol, address table, or instruction bytes
are consulted by the decoder.
-/
namespace Mochi.Machine.Mmap.Encoding

inductive Kind where
  | instruction (instruction : Instr)
  | branch (condition : Option CondCode) (destination : Int64)
  | endbr64
  deriving DecidableEq, Repr

structure Decoded where
  size : Nat
  kind : Kind
  deriving DecidableEq, Repr

def extendedReg (field extension : Nat) : Option Reg64 :=
  let registers := if extension = 0 then
    [Reg64.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi]
    else [Reg64.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  registers[field]?

def byteRegister (rex : Bool) (field extension : Nat) : Option (Reg .W8) :=
  if rex then (extendedReg field extension).map (fun r => .low r .W8)
  else match field with
    | 0 => some (.low .rax .W8) | 1 => some (.low .rcx .W8)
    | 2 => some (.low .rdx .W8) | 3 => some (.low .rbx .W8)
    | 4 => some .ah | 5 => some .ch | 6 => some .dh | 7 => some .bh
    | _ => none

def scale (field : Nat) : Width :=
  match field with | 0 => .W8 | 1 => .W16 | 2 => .W32 | _ => .W64

def unsigned (count : Nat) (bytes : List UInt8) : Option (Nat × List UInt8) :=
  if count ≤ bytes.length then
    some (((bytes.take count).mapIdx (fun i b => b.toNat * 256^i)).sum, bytes.drop count)
  else none

def signed (bits value : Nat) : Int :=
  if value < 2^(bits-1) then value else (value : Int) - 2^bits

structure Prefix where
  size : Nat
  rex : Bool
  op16 : Bool
  w : Nat
  r : Nat
  x : Nat
  b : Nat

def prefixes (bytes : List UInt8) : Option (Prefix × List UInt8) :=
  let op16 := bytes.head? == some 0x66
  let rest := if op16 then bytes.drop 1 else bytes
  let n := if op16 then 1 else 0
  match rest with
  | first :: tail =>
    if first.toNat / 16 = 4 then
      let v := first.toNat % 16
      if op16 ∧ v / 8 = 1 then none else
        some (⟨n+1, true, op16, v / 8, v / 4 % 2, v / 2 % 2, v % 2⟩, tail)
    else some (⟨n, false, op16, 0, 0, 0, 0⟩, rest)
  | [] => none

def Prefix.width (p : Prefix) : Width :=
  if p.w = 1 then .W64 else if p.op16 then .W16 else .W32

/-- Register field at an operand width; byte registers follow REX presence. -/
def regOf (p : Prefix) (w : Width) (field ext : Nat) : Option (Reg w) :=
  match w with
  | .W8 => byteRegister p.rex field ext
  | .W16 => (extendedReg field ext).map (fun r => .low r .W16)
  | .W32 => (extendedReg field ext).map (fun r => .low r .W32)
  | .W64 => (extendedReg field ext).map (fun r => .low r .W64)

/-- Mod 00/01/10 memory operands: SIB (REX.X index; index 100 without REX.X is
"no index"; base 101 with mod 00 is "no base, disp32"), RIP-relative (mod 00,
r/m 101, disp32) and base+disp8/disp32. Returns the operand, the number of
bytes after ModRM, and the remaining bytes. -/
def memory (p : Prefix) (mode rm : Nat) (bytes : List UInt8) :
    Option (AddrExpr × Nat × List UInt8) := do
  if 3 ≤ mode then none else do
    let (base, index, used, rest) ← if rm = 4 then
        match bytes with
        | sib :: tail => do
          let bf := sib.toNat % 8
          let xf := sib.toNat / 8 % 8
          let index ← if xf = 4 ∧ p.x = 0 then some none else do
            let r ← extendedReg xf p.x
            some (some (⟨r, scale (sib.toNat / 64)⟩ : AddrIndex))
          if mode = 0 ∧ bf = 5 then some (none, index, 1, tail) else do
            let base ← extendedReg bf p.b
            some (some (RegOrRip.reg base), index, 1, tail)
        | [] => none
      else if mode = 0 ∧ rm = 5 then some (some RegOrRip.rip, none, 0, bytes)
      else do
        let base ← extendedReg rm p.b
        some (some (RegOrRip.reg base), none, 0, bytes)
    let count := if mode = 1 then 1 else
      if mode = 2 ∨ base = some .rip ∨ base = none then 4 else 0
    let (value, tail) ← unsigned count rest
    let disp := if count = 0 then 0 else signed (8*count) value
    return (⟨base, index, .int64 (.ofInt disp)⟩, used+count, tail)

def rmOperand (p : Prefix) (w : Width) (mode rm : Nat) (bytes : List UInt8) :
    Option (RegOrMem w × Nat × List UInt8) :=
  if mode = 3 then (regOf p w rm p.b).map (fun r => (.reg r, 0, bytes))
  else (memory p mode rm bytes).map (fun (a, n, rest) => (.mem a, n, rest))

/-- Condition field n is the n-th Kraken condition code (Kraken uses the
architectural order o,no,c,nc,z,nz,be,a,s,ns,p,np,l,ge,le,g). -/
def condition (field : Nat) : Option CondCode :=
  match field with
  | 0 => some .o | 1 => some .no | 2 => some .c | 3 => some .nc
  | 4 => some .z | 5 => some .nz | 6 => some .be | 7 => some .a
  | 8 => some .s | 9 => some .ns | 10 => some .p | 11 => some .np
  | 12 => some .l | 13 => some .ge | 14 => some .le | 15 => some .g
  | _ => none

/-- ALU group by opcode-row / ModRM extension: 0 add, 4 and, 5 sub, 6 xor,
7 cmp. OR/ADC/SBB are not in the np text and are rejected. -/
def alu {w : Width} (field : Nat) (dst : RegOrMem w) (src : Operand w) : Option (Operation w) :=
  match field with
  | 0 => some (.add dst src) | 4 => some (.and dst src) | 5 => some (.sub dst src)
  | 6 => some (.xor dst src) | 7 => some (.cmp dst src)
  | _ => none

def imm (count : Nat) (bytes : List UInt8) : Option (ConstExpr × List UInt8) :=
  (unsigned count bytes).map (fun (v, rest) => (.int64 (.ofInt (signed (8*count) v)), rest))

def plain (w : Width) (op : Operation w) : Kind := .instruction (.regular .W64 w op)

/-- Unprefixed relative control transfers (rel8 Jcc/JMP, rel32 Jcc/JMP/CALL). -/
def relative (pc : Int64) (op : UInt8) (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  if op.toNat / 16 = 7 then do
    let cc ← condition (op.toNat % 16)
    let (v, rest) ← unsigned 1 bytes
    return (⟨2, .branch (some cc) (pc + 2 + .ofInt (signed 8 v))⟩, rest)
  else if op = 0xeb then do
    let (v, rest) ← unsigned 1 bytes
    return (⟨2, .branch none (pc + 2 + .ofInt (signed 8 v))⟩, rest)
  else if op = 0xe9 then do
    let (v, rest) ← unsigned 4 bytes
    return (⟨5, .branch none (pc + 5 + .ofInt (signed 32 v))⟩, rest)
  else if op = 0xe8 then do
    let (v, rest) ← unsigned 4 bytes
    return (⟨5, plain .W64 (.call (.rel (.int64 (.ofInt (signed 32 v)))))⟩, rest)
  else if op = 0xc3 then return (⟨1, plain .W64 .ret⟩, bytes)
  else if op = 0x0f then
    match bytes with
    | near :: tail => do
      if near.toNat / 16 ≠ 8 then none else do
        let cc ← condition (near.toNat % 16)
        let (v, rest) ← unsigned 4 tail
        return (⟨6, .branch (some cc) (pc + 6 + .ofInt (signed 32 v))⟩, rest)
    | [] => none
  else none

/-- Two-byte 0F forms with ModRM: IMUL r,r/m (AF), CMOVcc (40..4F), MOVZX r,r/m8 (B6). -/
def twoByte (p : Prefix) (op2 m : UInt8) (bytes : List UInt8) :
    Option (Kind × Nat × List UInt8) := do
  let mode := m.toNat / 64
  let field := m.toNat / 8 % 8
  let rm := m.toNat % 8
  let w := p.width
  let dst ← regOf p w field p.r
  if op2 = 0x1f ∧ field = 0 then do
    let (_, n, rest) ← rmOperand p w mode rm bytes
    return (plain w (.nop (p.size + 3 + n)), n, rest)
  else if op2 = 0xaf then do
    let (src, n, rest) ← rmOperand p w mode rm bytes
    return (plain w (.imul none (.reg dst) (.regOrMem src)), n, rest)
  else if op2.toNat / 16 = 4 then do
    let cc ← condition (op2.toNat % 16)
    let (src, n, rest) ← rmOperand p w mode rm bytes
    return (plain w (.cmovcc cc dst src), n, rest)
  else if op2 = 0xb6 then do
    let (src, n, rest) ← rmOperand p .W8 mode rm bytes
    return (plain w (.movzx (w' := .W8) (.reg dst) src), n, rest)
  else none

/-- One-byte opcodes with ModRM. -/
def modrm (p : Prefix) (op m : UInt8) (bytes : List UInt8) :
    Option (Kind × Nat × List UInt8) := do
  let mode := m.toNat / 64
  let field := m.toNat / 8 % 8
  let rm := m.toNat % 8
  let w := p.width
  if op.toNat < 0x40 ∧ (op.toNat % 8 = 1 ∨ op.toNat % 8 = 3) then do
    -- ALU r/m,r (row+1) and r,r/m (row+3)
    let r ← regOf p w field p.r
    let (other, n, rest) ← rmOperand p w mode rm bytes
    let operation ← if op.toNat % 8 = 1 then alu (op.toNat / 8) other (.reg r)
      else alu (op.toNat / 8) (.reg r) (.regOrMem other)
    return (plain w operation, n, rest)
  else if op = 0x85 ∨ op = 0x89 ∨ op = 0x8b ∨ op = 0x88 then do
    let w := if op = 0x88 then .W8 else w
    if op = 0x88 ∧ p.op16 then none else do
      let r ← regOf p w field p.r
      let (other, n, rest) ← rmOperand p w mode rm bytes
      let operation := if op = 0x85 then Operation.test other (.reg r)
        else if op = 0x8b then Operation.mov (.reg r) (.regOrMem other)
        else Operation.mov other (.reg r)
      return (plain w operation, n, rest)
  else if op = 0x8d then do
    if mode = 3 ∨ w = .W16 then none else do
      let r ← regOf p w field p.r
      let (addr, n, rest) ← memory p mode rm bytes
      return (plain w (.lea r addr), n, rest)
  else if op = 0x69 then do
    if w = .W16 then none else do
      let r ← regOf p w field p.r
      let (src, n, rest) ← rmOperand p w mode rm bytes
      let (v, tail) ← imm 4 rest
      return (plain w (.imul (some (.reg r)) src (.imm v)), n+4, tail)
  else if op = 0x80 ∨ op = 0x81 ∨ op = 0x83 then do
    let w := if op = 0x80 then .W8 else w
    if p.op16 ∨ p.r ≠ 0 then none else do
      let (dst, n, rest) ← rmOperand p w mode rm bytes
      let count := if op = 0x81 then 4 else 1
      let (v, tail) ← imm count rest
      let operation ← alu field dst (.imm v)
      return (plain w operation, n+count, tail)
  else if op = 0xc6 ∨ op = 0xc7 then do
    let w := if op = 0xc6 then .W8 else w
    if p.op16 ∨ p.r ≠ 0 ∨ field ≠ 0 then none else do
      let (dst, n, rest) ← rmOperand p w mode rm bytes
      let count := if op = 0xc7 then 4 else 1
      let (v, tail) ← imm count rest
      return (plain w (.mov dst (.imm v)), n+count, tail)
  else if op = 0xc1 ∨ op = 0xd1 ∨ op = 0xd3 then do
    if p.op16 ∨ p.r ≠ 0 ∨ (field ≠ 4 ∧ field ≠ 5) then none else do
      let (dst, n, rest) ← rmOperand p w mode rm bytes
      let (count, used, tail) ← if op = 0xd3 then some (ShiftCountExpr.cl, 0, rest) else if op = 0xd1 then
        some (ShiftCountExpr.imm8 (.int64 1), 0, rest) else
        (unsigned 1 rest).map (fun (v, tail) => (ShiftCountExpr.imm8 (.int64 (.ofNat v)), 1, tail))
      let operation := if field = 4 then Operation.shl dst count else Operation.shr dst count
      return (plain w operation, n+used, tail)
  else if op = 0xf7 then do
    if p.op16 ∨ p.r ≠ 0 ∨ field ≠ 0 then none else do
      let (dst, n, rest) ← rmOperand p w mode rm bytes
      let (v, tail) ← imm 4 rest
      return (plain w (.test dst (.imm v)), n+4, tail)
  else if op = 0xfe ∨ op = 0xff then do
    let w := if op = 0xfe then .W8 else w
    if p.op16 ∨ p.r ≠ 0 ∨ (field ≠ 0 ∧ field ≠ 1) then none else do
      let (dst, n, rest) ← rmOperand p w mode rm bytes
      return (plain w (if field = 0 then .inc dst else .dec dst), n, rest)
  else none

/-- Opcodes with no ModRM after the prefixes: MOV r,imm (B8+r, REX.W: imm64),
ALU/TEST rAX,imm32 (05/25/2D/35/3D, A9). -/
def immediate (p : Prefix) (op : UInt8) (bytes : List UInt8) : Option (Kind × Nat × List UInt8) := do
  let w := p.width
  if p.op16 ∨ p.r ≠ 0 ∨ p.x ≠ 0 then none else
  if 0xb8 ≤ op.toNat ∧ op.toNat ≤ 0xbf then do
    let r ← regOf p w (op.toNat % 8) p.b
    let count := if w = .W64 then 8 else 4
    let (v, tail) ← unsigned count bytes
    return (plain w (.mov (.reg r) (.imm (.int64 (.ofNat v)))), count, tail)
  else if p.b ≠ 0 then none
  else if (op.toNat < 0x40 ∧ op.toNat % 8 = 5) ∨ op = 0xa9 then do
    let dst : RegOrMem w := .reg (← regOf p w 0 0)
    let (v, tail) ← imm 4 bytes
    let operation ← if op = 0xa9 then some (Operation.test dst (.imm v))
      else alu (op.toNat / 8) dst (.imm v)
    return (plain w operation, 4, tail)
  else none

def raw (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match bytes with
  | 0xf3 :: 0x0f :: 0x1e :: 0xfa :: rest => some (⟨4, .endbr64⟩, rest)
  | 0x90 :: rest => some (⟨1, plain .W32 (.nop 1)⟩, rest)
  | 0x66 :: 0x90 :: rest => some (⟨2, plain .W16 (.nop 2)⟩, rest)
  | _ => do
    let (p, rest) ← prefixes bytes
    match rest with
    | op :: tail =>
      if p.size = 0 then
        match relative pc op tail with
        | some r => some r
        | none => general p op tail
      else general p op tail
    | [] => none
where
  general (p : Prefix) (op : UInt8) (tail : List UInt8) : Option (Decoded × List UInt8) :=
    match immediate p op tail with
    | some (k, n, rest) => some (⟨p.size+1+n, k⟩, rest)
    | none =>
      match tail with
      | m :: operands =>
        if op = 0x0f then
          match operands with
          | m2 :: more => (twoByte p m m2 more).map (fun (k, n, rest) => (⟨p.size+3+n, k⟩, rest))
          | [] => none
        else (modrm p op m operands).map (fun (k, n, rest) => (⟨p.size+2+n, k⟩, rest))
      | [] => none

/-- Exact positive consumption and the architectural 15-byte bound are checked
independently of every opcode case. -/
def decodeOne (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (d, tail) ← raw pc bytes
  if 0 < d.size ∧ d.size ≤ 15 ∧ d.size ≤ bytes.length ∧ bytes.drop d.size = tail then
    some (d, tail)
  else none

def scan : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, pc, bytes => do
    let (d, tail) ← decodeOne pc bytes
    let ds ← scan fuel (pc + .ofNat d.size) tail
    return (pc, d) :: ds


end Mochi.Machine.Mmap.Encoding
