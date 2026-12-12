import MochiMmap.U64Code
import MochiMmap.EqCode
import Kraken.X64.Parser.Basic
import Lean.Data.Json
open Lean Mochi.Machine.Mmap Encoding

structure Row where
  pc : Nat
  size : Nat
  text : String
  target : Option Int
  deriving FromJson

/-- Byte immediates are compared at their encoded operand width. -/
def normalise : Instr → Instr
  | .regular aw .W8 (.cmp dst (.imm (.int64 c))) =>
      .regular aw .W8 (.cmp dst (.imm (.int64 (.ofNat (c.toBitVec.toNat % 256)))))
  | i => i

def compareOne (item : Int64 × Decoded) (row : Row) : Except String Unit := do
  if item.1.toInt != row.pc || item.2.size != row.size then
    throw s!"boundary mismatch at {row.pc}"
  let text := (row.text.splitOn " ").filter (· != "")
  let mnemonic := text.headD ""
  match item.2.kind with
  | .endbr64 =>
      unless row.text == "endbr64" do throw s!"ENDBR64 mismatch at {row.pc}"
  | .branch condition destination =>
      unless row.target == some destination.toInt do throw s!"branch target mismatch at {row.pc}"
      match ← Kraken.X64.Parser.parse s!"{mnemonic} L" with
      | [.instr (.regular _ _ (.jcc actual _))] =>
          unless condition == some actual do throw s!"branch condition mismatch at {row.pc}"
      | [.instr (.regular _ _ (.jmp _))] =>
          unless condition == none do throw s!"branch condition mismatch at {row.pc}"
      | _ => throw s!"branch parse mismatch at {row.pc}"
  | .instruction (.regular _ _ (.call (.rel (.int64 displacement)))) =>
      let target := item.1 + .ofNat item.2.size + displacement
      unless row.target == some target.toInt do throw s!"call target mismatch at {row.pc}"
      match ← Kraken.X64.Parser.parse s!"{mnemonic} L" with
      | [.instr (.regular _ _ (.call _))] => pure ()
      | _ => throw s!"call parse mismatch at {row.pc}"
  | .instruction (.regular _ _ (.nop _)) =>
      let nopMnemonic := (text.dropWhile (fun word => word == "data16" || word == "cs")).headD ""
      unless nopMnemonic.startsWith "nop" || row.text == "xchg   %ax,%ax" ||
          " ".intercalate text == "xchg %ax,%ax" do
        throw s!"NOP mismatch at {row.pc}"
  | .instruction instruction =>
      match ← Kraken.X64.Parser.parse row.text with
      | [.instr actual] =>
          unless normalise instruction == normalise actual do
            throw s!"AST mismatch at {row.pc}\nexpected {repr instruction}\nobjdump {repr actual}"
      | _ => throw s!"instruction parse mismatch at {row.pc}"

def main (args : List String) : IO Unit := do
  let (symbol, path, tailDump) ← match args with
    | [symbol, path] => pure (symbol, path, none)
    | ["mochi_mmap_u64_tail", path, dump] => pure ("mochi_mmap_u64_tail", path, some dump)
    | ["mochi_mmap_eq_call", path, dump] => pure ("mochi_mmap_eq_call", path, some dump)
    | _ => throw (IO.userError "expected symbol, objdump JSON, and optional relocated bytes")
  let bytes ← match symbol with
    | "map_foreach" => pure foreachBytes
    | "mochi_mmap_u8" => pure u8Bytes
    | "mochi_mmap_size" => pure sizeBytes
    | "mochi_mmap_eq_prefix" => pure eqPrefixBytes
    | "mochi_mmap_eq_suffix" => pure eqSuffixBytes
    | "mochi_mmap_eq_false" => pure eqFalseBytes
    | "mochi_mmap_u64" => pure u64Bytes
    | "mochi_mmap_eq_call" => do
        let some dump := tailDump | throw (IO.userError "call bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        unless bytes.length == 5 && bytes.head? == some 0xe8 do
          throw (IO.userError "expected an E8 call and four displacement bytes")
        pure bytes
    | "mochi_mmap_u64_tail" => do
        let some dump := tailDump | throw (IO.userError "tail bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        unless bytes.length == 5 && bytes.head? == some 0xe9 do
          throw (IO.userError "expected an E9 jump and four displacement bytes")
        pure bytes
    | _ => throw (IO.userError s!"unknown symbol {symbol}")
  let some listing := Encoding.scanD bytes.length 0 bytes
    | throw (IO.userError "decoder rejected the quoted bytes")
  let rows : Array Row ← IO.ofExcept <| fromJson? (← IO.ofExcept <| Json.parse (← IO.FS.readFile path))
  unless rows.size == listing.length do throw (IO.userError "instruction count differs")
  let mut mutants := 0
  for (item, row) in listing.zip rows.toList do
    IO.ofExcept (compareOne item row)
    if let .branch condition target := item.2.kind then
      for cc in [CondCode.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g] do
        if condition != some cc then
          let changed := (item.1, { item.2 with kind := .branch (some cc) target })
          if (compareOne changed row).isOk then
            throw (IO.userError s!"missed branch-condition mutant at {row.pc}")
          mutants := mutants + 1
  IO.println s!"{symbol}: {rows.size} objdump boundaries, instruction ASTs, and branch targets agree; {mutants} changed branch conditions rejected"
