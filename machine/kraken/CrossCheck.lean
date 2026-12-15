import MochiMread.TextNativeFetch
import MochiMread.TextBitFetch
import MochiMmap.OpenLoopBytes
import MochiMmap.ErrorRoute
import MochiMmap.ErrorClose
import MochiMmap.ErrorFree
import MochiMmap.DecodeError
import MochiMmap.ErrorAlloc
import MochiMmap.IOFinish
import MochiMmap.ObjectAllocCode
import MochiMmap.ClassLoad
import MochiMmap.ExternalLegacyWrap
import MochiMmap.ConstructorVector
import MochiMmap.IOResultWords
import MochiMmap.CloseRuntime
import MochiMmap.MapHeaderSmall
import MochiMmap.MapHeaderTiny
import MochiMmap.MapHeaderDispatch
import MochiMmap.MapHeaderBulkCode
import MochiMmap.OpenInitial
import MochiMmap.MapHeaderPrepare
import MochiMmap.MapHeaderWords
import MochiMmap.MmapCode
import MochiMmap.MallocCode
import MochiMmap.MapAllocInit
import MochiMmap.StatResult
import MochiMmap.StatPrepare
import MochiMmap.OpenTag
import MochiMmap.OpenArgs
import MochiMmap.OpenErrno
import MochiMmap.OpenResult
import MochiMmap.OpenPrologue
import MochiMmap.OpenEpilogue
import MochiMmap.Canary
import MochiMmap.InitCode
import MochiMmap.SlicePayloadCode
import MochiMmap.FinalizeCode
import MochiMmap.SliceSetupCode
import MochiMmap.SliceCopyCode
import MochiMmap.U64Code
import MochiMmap.EqCode
import MochiMmap.SliceCode
import MochiMmap.SliceBodyCode
import MochiMmap.SliceReturnCode
import MochiMmap.HeaderScalarCode
import MochiMmap.VectorDecode
import MochiMmap.LegacyVector
import MochiMmap.VectorBytes
import Kraken.X64.Parser.Basic
import Lean.Data.Json
import MochiMread.Bytes
import MochiMread.MemcpyCode
import MochiMread.FillScalar
import MochiMread.ReaderEngine
import MochiMread.ParseCode
import MochiMread.FlushCode
import MochiMread.PutCharCode
import MochiMread.StringCode
import MochiMread.NumberDecoder
import MochiMread.SpanCpu
import MochiMread.ErrorDecoder
import MochiMread.PutSliceCode
import MochiMread.LineCode
import MochiMread.NeedCountCode
open Lean Mochi.Machine.Mmap Encoding

structure Row where
  pc : Nat
  size : Nat
  text : String
  target : Option Int
  deriving FromJson

/-- Scalar immediates are compared at the modeled operand width. -/
def normalise : Instr → Instr
  | .regular aw .W8 (.cmp dst (.imm (.int64 c))) =>
      .regular aw .W8 (.cmp dst (.imm (.int64 (.ofNat (c.toBitVec.toNat % 256)))))
  | .regular aw .W32 (.and dst (.imm (.int64 c))) =>
      .regular aw .W32 (.and dst (.imm (.int64 (.ofNat (c.toBitVec.toNat % 4294967296)))))
  | i => i

def parseGpr64 (operand : String) : Except String Reg64 := do
  match ← Kraken.X64.Parser.parse s!"mov {operand}, %rax" with
  | [.instr (.regular _ .W64 (.mov _ (.regOrMem (.reg (.low register .W64)))))] => pure register
  | _ => throw "expected a 64-bit general-purpose register"

def parseXmm (operand : String) : Except String RegMm := do
  match ← Kraken.X64.Parser.parse s!"vmovups {operand}, %xmm0" with
  | [.instr (.avx _ .W128 (.vmovups _ (.avx (.xmm register))))] => pure register
  | _ => throw "expected an XMM register"

/-- VEX operands use the independent Kraken assembly parser. The integer store
is checked through the bit-copy operation whose effect equality is proved. -/
def compareVector (decoded : VectorDecoded) (row : Row) : Except String Unit := do
  unless row.pc == 0 && row.size == decoded.size && row.target == none do
    throw "vector boundary mismatch"
  let words := (row.text.splitOn " ").filter (· != "")
  let mnemonic := words.headD ""
  let operands := " ".intercalate (words.drop 1)
  let fields := (operands.splitOn ",").map (·.trimAscii.toString)
  match decoded.operation with
  | .movq destination source =>
      unless mnemonic == "vmovq" do throw "VMOVQ mnemonic mismatch"
      let [src,dst] := fields | throw "VMOVQ operand count differs"
      let actualSource ← parseGpr64 src
      let actualDestination ← parseXmm dst
      unless actualSource == source && actualDestination == destination do
        throw "VMOVQ operands differ"
  | .unpackLowQ destination first second =>
      unless mnemonic == "vpunpcklqdq" do throw "VPUNPCKLQDQ mnemonic mismatch"
      let [src2,src1,dst] := fields | throw "VPUNPCKLQDQ operand count differs"
      let actualFirst ← parseXmm src1
      let actualSecond ← parseXmm src2
      let actualDestination ← parseXmm dst
      unless actualFirst == first && actualSecond == second && actualDestination == destination do
        throw "VPUNPCKLQDQ operands differ"
  | .store128 destination source =>
      unless mnemonic == "vmovdqu" do throw "VMOVDQU mnemonic mismatch"
      match ← Kraken.X64.Parser.parse s!"vmovups {operands}" with
      | [.instr (.avx _ .W128 (.vmovups (.mem actualDestination) (.avx (.xmm actualSource))))] =>
          unless actualDestination == destination && actualSource == source do
            throw "VMOVDQU operands differ"
      | _ => throw "VMOVDQU operand parse failed"

def compareLegacyVector (decoded : VectorDecoded) (row : Row) : Except String Unit := do
  unless row.pc == 0 && row.size == decoded.size && row.target == none do
    throw "legacy vector boundary mismatch"
  let words := (row.text.splitOn " ").filter (· != "")
  let mnemonic := words.headD ""
  let operands := " ".intercalate (words.drop 1)
  let fields := (operands.splitOn ",").map (·.trimAscii.toString)
  match decoded.operation with
  | .movq destination source =>
      unless mnemonic == "movq" do throw "MOVQ mnemonic mismatch"
      let [src,dst] := fields | throw "MOVQ operand count differs"
      let actualSource ← parseGpr64 src
      let actualDestination ← parseXmm dst
      unless actualSource == source && actualDestination == destination do
        throw "MOVQ operands differ"
  | .unpackLowQ destination first second =>
      unless mnemonic == "punpcklqdq" do throw "PUNPCKLQDQ mnemonic mismatch"
      let [src,dst] := fields | throw "PUNPCKLQDQ operand count differs"
      let actualSource ← parseXmm src
      let actualDestination ← parseXmm dst
      unless actualSource == second && actualDestination == first && actualDestination == destination do
        throw "PUNPCKLQDQ operands differ"
  | .store128 destination source =>
      unless mnemonic == "movups" do throw "MOVUPS mnemonic mismatch"
      match ← Kraken.X64.Parser.parse row.text with
      | [.instr (.avx _ .W128 (.movups (.mem actualDestination) (.avx (.xmm actualSource))))] =>
          unless actualDestination == destination && actualSource == source do
            throw "MOVUPS operands differ"
      | _ => throw "MOVUPS operand parse failed"

/-- Operand fields are independently parsed from objdump using the pinned
assembly parser, including the qword-insertion selector and load address. -/
def compareConstructorVector (decoded : ConstructorVectorDecoded) (row : Row) : Except String Unit := do
  unless row.pc == 0 && row.size == decoded.size && row.target == none do
    throw "constructor vector boundary mismatch"
  let words := (row.text.splitOn " ").filter (· != "")
  let mnemonic := words.headD ""
  let operands := " ".intercalate (words.drop 1)
  let fields := (operands.splitOn ",").map (·.trimAscii.toString)
  match decoded.operation with
  | .insertQ destination first source high =>
      unless mnemonic == "vpinsrq" do throw "VPINSRQ mnemonic mismatch"
      let [selector,src,old,dst] := fields | throw "VPINSRQ operand count differs"
      let actualSource ← parseGpr64 src
      let actualFirst ← parseXmm old
      let actualDestination ← parseXmm dst
      let immediate ← match ← Kraken.X64.Parser.parse s!"mov {selector}, %rax" with
        | [.instr (.regular _ .W64 (.mov _ (.imm (.int64 value))))] => pure value
        | _ => throw "VPINSRQ selector parse failed"
      unless actualSource == source && actualFirst == first && actualDestination == destination &&
          (immediate.toBitVec.toNat % 2 == 1) == high do
        throw "VPINSRQ operands differ"
  | .loadQ destination source =>
      unless mnemonic == "movq" do throw "MOVQ load mnemonic mismatch"
      let dst :: reversedSource := fields.reverse | throw "MOVQ load destination missing"
      let sourceText := ",".intercalate reversedSource.reverse
      let actualSource ← match ← Kraken.X64.Parser.parse s!"movq {sourceText}, %rax" with
        | [.instr (.regular _ .W64 (.mov _ (.regOrMem (.mem address))))] => pure address
        | _ => throw "MOVQ load address parse failed"
      let actualDestination ← parseXmm dst
      unless actualSource == source && actualDestination == destination do
        throw "MOVQ load operands differ"

def compareConstructorStore (decoded : ConstructorStoreDecoded) (row : Row) : Except String Unit := do
  unless row.pc == 0 && row.size == decoded.size && row.target == none do
    throw "constructor qword store boundary mismatch"
  let words := (row.text.splitOn " ").filter (· != "")
  unless words.headD "" == "movq" do throw "MOVQ store mnemonic mismatch"
  let fields := ((" ".intercalate (words.drop 1)).splitOn ",").map (·.trimAscii.toString)
  let src :: destination := fields | throw "MOVQ store source missing"
  let actualSource ← parseXmm src
  let actualDestination ← match ← Kraken.X64.Parser.parse s!"movq %rax, {",".intercalate destination}" with
    | [.instr (.regular _ .W64 (.mov (.mem address) _))] => pure address
    | _ => throw "MOVQ store address parse failed"
  unless actualSource == decoded.source && actualDestination == decoded.destination do
    throw "MOVQ store operands differ"

/-- The pinned assembly parser requires a base register inside parentheses.
For index-only LEA, parse a temporary explicit base and retain the original
omitted base in the independently parsed address. -/
def parseInstructionRow (text : String) : Except String Program := do
  if !(text.contains "(,") then
    return ← Kraken.X64.Parser.parse text
  let [before, after] := text.splitOn "(,"
    | throw "expected one index-only LEA operand"
  match ← Kraken.X64.Parser.parse (before ++ "(%rax," ++ after) with
  | [.instr (.regular aw width (.lea destination address))] =>
      unless address.base == some (.reg .rax) do
        throw "index-only LEA temporary base differs"
      pure [.instr (.regular aw width (.lea destination { address with base := none }))]
  | _ => throw "expected index-only LEA"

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
      match ← parseInstructionRow row.text with
      | [.instr actual] =>
          unless normalise instruction == normalise actual do
            throw s!"AST mismatch at {row.pc}\nexpected {repr instruction}\nobjdump {repr actual}"
      | _ => throw s!"instruction parse mismatch at {row.pc}"

def compareFs (item : Int64 × Decoded) (row : Row) : Except String Unit := do
  unless (row.text.splitOn "%fs:").length == 2 do
    throw "expected exactly one FS segment override"
  compareOne item { row with text := row.text.replace "%fs:" "" }


/-- VEX operands are checked through independent scalar and vector operand parsers. -/
def compareFillVector (decoded : Mochi.Machine.Mread.FillVectorDecoded) (row : Row) : Except String Unit := do
  unless row.size == decoded.size && row.target == none do
    throw s!"fill vector boundary mismatch at {row.pc}"
  let words := (row.text.splitOn " ").filter (· != "")
  let mnemonic := words.headD ""
  let operands := " ".intercalate (words.drop 1)
  let fields := (operands.splitOn ",").map (·.trimAscii.toString)
  match decoded.operation with
  | .moveDword destination source =>
      unless mnemonic == "vmovd" do throw "VMOVD mnemonic mismatch"
      let [src,dst] := fields | throw "VMOVD operand count differs"
      let actualSource ← match ← Kraken.X64.Parser.parse s!"mov {src}, %eax" with
        | [.instr (.regular _ .W32 (.mov _ (.regOrMem (.reg (.low register .W32)))))] => pure register
        | _ => throw "VMOVD source parse failed"
      let actualDestination ← parseXmm dst
      unless actualSource == source && actualDestination == destination do
        throw "VMOVD operands differ"
  | .broadcastByte256 destination source =>
      unless mnemonic == "vpbroadcastb" do throw "VPBROADCASTB mnemonic mismatch"
      let [src,dst] := fields | throw "VPBROADCASTB operand count differs"
      let actualSource ← parseXmm src
      let actualDestination ← match ← Kraken.X64.Parser.parse s!"vmovups {dst}, %ymm0" with
        | [.instr (.avx _ .W256 (.vmovups _ (.avx (.ymm register))))] => pure register
        | _ => throw "VPBROADCASTB destination parse failed"
      unless actualSource == source && actualDestination == destination do
        throw "VPBROADCASTB operands differ"
  | .store256 destination source =>
      unless mnemonic == "vmovdqu" do throw "VMOVDQU mnemonic mismatch"
      match ← Kraken.X64.Parser.parse s!"vmovups {operands}" with
      | [.instr (.avx _ .W256 (.vmovups (.mem actualDestination) (.avx (.ymm actualSource))))] =>
          unless actualSource == source && actualDestination == destination do
            throw "VMOVDQU operands differ"
      | _ => throw "VMOVDQU YMM store parse failed"
  | .clearUpper =>
      unless mnemonic == "vzeroupper" && operands == "" do
        throw "VZEROUPPER mnemonic or operand mismatch"

/-- Scan using the same scalar and VEX decoders selected by the proved fill engine. -/
def scanFill : Nat → Int64 → List UInt8 →
    Option (List (Int64 × Sum Decoded Mochi.Machine.Mread.FillVectorDecoded))
  | 0, _, [] => some []
  | 0, _, _ => none
  | fuel+1, pc, bytes => do
      if bytes.isEmpty then return []
      if bytes.head? == some 0xc4 || bytes.head? == some 0xc5 then
        let (decoded,tail) ← Mochi.Machine.Mread.decodeFillVector bytes
        let rest ← scanFill fuel (pc+.ofNat decoded.size) tail
        return (pc,.inr decoded)::rest
      else
        let (decoded,tail) ← Mochi.Machine.Mread.decodeFillScalar pc bytes
        let rest ← scanFill fuel (pc+.ofNat decoded.size) tail
        return (pc,.inl decoded)::rest

def checkFillRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let some listing := scanFill bytes.length 0 bytes | throw "fill decoder rejected the quoted bytes"
  unless rows.size == listing.length do throw "fill instruction count differs"
  let mut mutants := 0
  for (item,row) in listing.zip rows.toList do
    unless item.1.toInt == row.pc do throw s!"fill boundary mismatch at {row.pc}"
    match item.2 with
    | .inr decoded => compareFillVector decoded row
    | .inl decoded =>
        compareOne (item.1,decoded) row
        if let .branch condition target := decoded.kind then
          for cc in [CondCode.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g] do
            if condition != some cc then
              let changed := (item.1,{decoded with kind := .branch (some cc) target})
              if (compareOne changed row).isOk then
                throw s!"missed fill branch-condition mutant at {row.pc}"
              mutants := mutants+1
  return mutants


/-- Scan the same scalar/DIV cases selected by the common reader engine. -/
def scanReaderRows : Nat → Int64 → List UInt8 → Option (List (Int64 × Sum Decoded Mochi.Machine.Mread.Divide64Decoded))
  | 0, _, [] => some []
  | 0, _, _ => none
  | fuel+1, pc, bytes => do
      if bytes.isEmpty then return []
      match Mochi.Machine.Mread.decodeFillScalar pc bytes with
      | some (decoded,tail) =>
          let rest ← scanReaderRows fuel (pc+.ofNat decoded.size) tail
          return (pc,.inl decoded)::rest
      | none =>
          let (decoded,tail) ← Mochi.Machine.Mread.decodeDivide64 bytes
          let rest ← scanReaderRows fuel (pc+.ofNat decoded.size) tail
          return (pc,.inr decoded)::rest

def compareReaderDivide (pc : Int64) (decoded : Mochi.Machine.Mread.Divide64Decoded) (row : Row) : Except String Unit := do
  unless pc.toInt == row.pc && row.size == decoded.size && row.target == none do
    throw "divide instruction boundary mismatch"
  let words := (row.text.splitOn " ").filter (· != "")
  let mnemonic := words.headD ""
  unless mnemonic == "div" || mnemonic == "divq" do
    throw "divide mnemonic mismatch"
  let source ← parseGpr64 (" ".intercalate (words.drop 1))
  unless source == decoded.source do throw "divide source differs"

def checkReaderRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let some listing := scanReaderRows bytes.length 0 bytes | throw "rows decoder rejected the quoted bytes"
  unless rows.size == listing.length do throw "rows instruction count differs"
  let mut mutants := 0
  for (item,row) in listing.zip rows.toList do
    match item.2 with
    | .inr decoded => compareReaderDivide item.1 decoded row
    | .inl decoded =>
        compareOne (item.1,decoded) row
        if let .branch condition target := decoded.kind then
          for cc in [CondCode.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g] do
            if condition != some cc then
              let changed := (item.1,{decoded with kind := .branch (some cc) target})
              if (compareOne changed row).isOk then
                throw s!"missed rows branch-condition mutant at {row.pc}"
              mutants := mutants+1
  return mutants

inductive OutputDecoded where
  | scalar (instruction : Decoded)
  | divide (instruction : Mochi.Machine.Mread.Divide64Decoded)
  | syscall

/-- Follow the world engine's current scalar, divide and syscall decode priority. -/
def scanOutputRows : Nat → Int64 → List UInt8 → Option (List (Int64 × OutputDecoded))
  | 0, _, [] => some []
  | 0, _, _ => none
  | fuel+1, pc, bytes => do
      if bytes.isEmpty then return []
      match Mochi.Machine.Mread.decodeNumberScalar pc bytes with
      | some (decoded,tail) =>
          let rest ← scanOutputRows fuel (pc+.ofNat decoded.size) tail
          return (pc,.scalar decoded)::rest
      | none =>
          match Mochi.Machine.Mread.decodeDivide64 bytes with
          | some (decoded,tail) =>
              let rest ← scanOutputRows fuel (pc+.ofNat decoded.size) tail
              return (pc,.divide decoded)::rest
          | none =>
              let tail ← Mochi.Machine.Mread.Syscall.decode bytes
              let rest ← scanOutputRows fuel (pc+2) tail
              return (pc,.syscall)::rest

def checkOutputRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let some listing := scanOutputRows bytes.length 0 bytes | throw "output decoder rejected bytes"
  unless rows.size == listing.length do throw "output instruction count differs"
  let mut mutants := 0
  for (item,row) in listing.zip rows.toList do
    match item.2 with
    | .syscall =>
        unless item.1.toInt == row.pc && row.size == 2 && row.target == none &&
            row.text.trimAscii.toString == "syscall" do
          throw "syscall boundary, mnemonic or operands differ"
    | .divide decoded => compareReaderDivide item.1 decoded row
    | .scalar decoded =>
        compareOne (item.1,decoded) row
        if let .branch condition target := decoded.kind then
          for cc in [CondCode.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g] do
            if condition != some cc then
              if (compareOne (item.1,{decoded with kind := .branch (some cc) target}) row).isOk then
                throw "missed output branch-condition mutant"
              mutants := mutants+1
  return mutants

/-- Decode each emitted diagnostic instruction and compare its independent objdump AST. -/
def scanErrorRows : Nat → Int64 → List UInt8 → Option (List (Int64 × OutputDecoded))
  | 0, _, [] => some []
  | 0, _, _ => none
  | fuel+1, pc, bytes => do
      if bytes.isEmpty then return []
      match Mochi.Machine.Mread.decodeErrorScalar pc bytes with
      | some (decoded,tail) =>
          let rest ← scanErrorRows fuel (pc+.ofNat decoded.size) tail
          return (pc,.scalar decoded)::rest
      | none =>
          match Mochi.Machine.Mread.decodeDivide64 bytes with
          | some (decoded,tail) =>
              let rest ← scanErrorRows fuel (pc+.ofNat decoded.size) tail
              return (pc,.divide decoded)::rest
          | none =>
              let tail ← Mochi.Machine.Mread.Syscall.decode bytes
              let rest ← scanErrorRows fuel (pc+2) tail
              return (pc,.syscall)::rest

def checkErrorRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let some listing := scanErrorRows bytes.length 0 bytes | throw "diagnostic decoder rejected bytes"
  unless rows.size == listing.length do throw "diagnostic instruction count differs"
  let mut mutants := 0
  for (item,row) in listing.zip rows.toList do
    match item.2 with
    | .syscall =>
        unless item.1.toInt == row.pc && row.size == 2 && row.target == none &&
            row.text.trimAscii.toString == "syscall" do
          throw "syscall boundary, mnemonic or operands differ"
    | .divide decoded => compareReaderDivide item.1 decoded row
    | .scalar decoded =>
        compareOne (item.1,decoded) row
        if let .branch condition target := decoded.kind then
          for cc in [CondCode.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g] do
            if condition != some cc then
              if (compareOne (item.1,{decoded with kind := .branch (some cc) target}) row).isOk then
                throw "missed diagnostic branch-condition mutant"
              mutants := mutants+1
  return mutants

def checkParserRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let some listing := Mochi.Machine.Mread.scanParser bytes.length 0 bytes | throw "parser decoder rejected bytes"
  unless rows.size == listing.length do throw "parser instruction count differs"
  let mut mutants := 0
  for (item,row) in listing.zip rows.toList do
    compareOne item row
    if let .branch condition target := item.2.kind then
      for cc in [CondCode.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g] do
        if condition != some cc then
          if (compareOne (item.1,{item.2 with kind := .branch (some cc) target}) row).isOk then
            throw "missed parser branch-condition mutant"
          mutants := mutants+1
  return mutants

/-- Independently parse the emitted span ASTs, including the Intel bit-reset operands. -/
def checkSpanRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let mut pc : Nat := 0
  let mut remaining := bytes
  let mut mutants := 0
  for row in rows do
    unless row.pc==pc do throw "span instruction boundary differs"
    match Mochi.Machine.Mread.decodeSpanReset remaining with
    | some tail =>
        unless row.size==5 && row.target==none do throw "BTR boundary differs"
        let words := (row.text.splitOn " ").filter (· != "")
        unless words.headD ""=="btr" do throw "BTR mnemonic differs"
        let [selector,destination] := ((" ".intercalate (words.drop 1)).splitOn ",").map (·.trimAscii.toString)
          | throw "BTR operand count differs"
        let register ← parseGpr64 destination
        let bit ← match ← Kraken.X64.Parser.parse s!"mov {selector}, %rax" with
          | [.instr (.regular _ .W64 (.mov _ (.imm (.int64 value))))] => pure value
          | _ => throw "BTR selector parse failed"
        unless register==.rdx && bit.toBitVec.toNat==63 do throw "BTR operands differ"
        pc := pc+5
        remaining := tail
    | none =>
        let some (decoded,tail) := Mochi.Machine.Mread.decodeFillScalar (.ofNat pc) remaining
          | throw ("span decoder rejected instruction at "++toString pc)
        compareOne (.ofNat pc,decoded) row
        if let .branch condition target := decoded.kind then
          for cc in [CondCode.o,.no,.c,.nc,.z,.nz,.be,.a,.s,.ns,.p,.np,.l,.ge,.le,.g] do
            if condition != some cc then
              if (compareOne (.ofNat pc,{decoded with kind := .branch (some cc) target}) row).isOk then
                throw "span branch condition mutation was accepted"
              mutants := mutants+1
        pc := pc+decoded.size
        remaining := tail
  unless remaining.isEmpty do throw "span listing is incomplete"
  return mutants

/-- Cross-check every instruction used by the proved malformed, empty, bounded positive, repeated-chunk and cache-advice paths. -/
def checkSliceRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let selected := [0, 2, 4, 5, 6, 9, 15, 18, 21, 24, 30, 34, 41, 43, 50, 57, 62, 65, 67, 72, 80, 83, 86, 92, 95, 97, 100, 102, 104, 109, 114, 117, 119, 121, 128, 135, 138, 145, 151, 153, 156, 164, 171, 176, 178, 181, 192, 197, 200, 204, 209, 211, 215, 222, 224, 235, 242, 248, 251, 257, 264, 271, 278, 280, 285, 292, 295, 298, 302, 304, 306, 310, 320, 325, 329, 333, 336, 338, 341, 348, 351, 357, 360, 367, 369, 374, 377, 380, 384, 386, 392, 399, 404, 409, 416, 419, 421, 424, 430, 433, 436, 438, 443, 446, 450, 455, 464, 475, 481, 484, 487, 491, 494, 496, 501, 506, 509, 511, 514, 516, 519, 522, 524, 531, 534, 541, 547, 549, 557, 564, 569, 571, 576, 581, 584, 588, 593, 595, 599, 606, 608, 619, 622, 625, 631, 632, 633, 635, 637, 638, 640, 645, 650, 653, 655, 657, 664, 671, 678, 683, 686, 688, 690, 696, 699, 702, 704, 707, 709, 712, 714, 716, 721, 726, 729, 731, 733, 736, 738, 743, 748, 751, 753, 755, 760, 771, 776, 784, 787, 790, 793, 795, 798, 800, 803, 806, 808, 813, 815, 820, 825, 828, 830, 832]
  let mut mutants := 0
  for offset in selected do
    let some row := rows.find? (·.pc==offset) | throw "missing slice instruction"
    let localRow := {row with pc := 0, target := row.target.map (· - Int.ofNat offset)}
    let checked ← checkErrorRows ((bytes.drop offset).take row.size) #[localRow]
    mutants := mutants+checked
  unless selected.length==204 && mutants==580 do
    throw "incomplete slice cross-check"
  return mutants

def compareTextOne (item : Int64 × Decoded) (row : Row) : Except String Unit := do
  match item.2.kind with
  | .instruction (.regular aw .W32 (.or destination (.imm (.int64 value)))) =>
      unless item.1.toInt==row.pc && item.2.size==row.size && row.target==none do
        throw "OR boundary differs"
      match ← parseInstructionRow row.text with
      | [.instr (.regular actualAw .W32 (.or actualDestination (.imm (.int64 actualValue))))] =>
          unless aw==actualAw && destination==actualDestination &&
              value.toBitVec.toNat%4294967296==actualValue.toBitVec.toNat%4294967296 do
            throw "OR operands differ"
      | _ => throw "OR instruction differs"
  | _ => compareOne item row

def checkTextRows (bytes : List UInt8) (rows : Array Row) : Except String Nat := do
  let mut pc := 0
  let mut remaining := bytes
  let mut mutants := 0
  for row in rows do
    unless row.pc==pc do throw "text instruction boundary differs"
    match Mochi.Machine.Mread.decodeTextBitTest remaining with
    | some tail =>
        unless row.size==5 && row.target==none do throw "BT boundary differs"
        let words := (row.text.splitOn " ").filter (· != "")
        unless words.headD ""=="bt" do throw "BT mnemonic differs"
        let [selector,destination] := ((" ".intercalate (words.drop 1)).splitOn ",").map (·.trimAscii.toString)
          | throw "BT operand count differs"
        let register ← parseGpr64 destination
        let bit ← match ← Kraken.X64.Parser.parse s!"mov {selector}, %rax" with
          | [.instr (.regular _ .W64 (.mov _ (.imm (.int64 value))))] => pure value
          | _ => throw "BT selector parse failed"
        unless register==.rdi && bit.toBitVec.toNat==62 do throw "BT operands differ"
        pc := pc+5
        remaining := tail
    | none =>
        if (remaining.take 2)==[0x0f,0x05] then
          unless row.size==2 && row.target==none && row.text.trimAscii.toString=="syscall" do
            throw "text syscall differs"
          pc := pc+2
          remaining := remaining.drop 2
        else
          let some (decoded,tail) := Mochi.Machine.Mread.decodeTextLogic (.ofNat pc) remaining
            | throw ("text decoder rejected offset "++toString pc)
          compareTextOne (.ofNat pc,decoded) row
          if let .branch condition target := decoded.kind then
            for cc in [CondCode.o,.no,.c,.nc,.z,.nz,.be,.a,.s,.ns,.p,.np,.l,.ge,.le,.g] do
              if condition != some cc then
                if (compareTextOne (.ofNat pc,{decoded with kind := .branch (some cc) target}) row).isOk then
                  throw "text branch condition mutation accepted"
                mutants := mutants+1
          pc := pc+decoded.size
          remaining := tail
  unless remaining.isEmpty && pc==447 && rows.size==109 && mutants==274 do
    throw "incomplete text cross-check"
  return mutants

def main (args : List String) : IO Unit := do
  let (symbol, path, tailDump) ← match args with
    | [symbol, path] => pure (symbol, path, none)
    | ["class_scalar_load", path, dump] => pure ("class_scalar_load", path, some dump)
    | ["class_vector_load", path, dump] => pure ("class_vector_load", path, some dump)
    | ["object_alloc_call", path, dump] => pure ("object_alloc_call", path, some dump)
    | ["error_free_call", path, dump] => pure ("error_free_call", path, some dump)
    | ["decode_error_call", path, dump] => pure ("decode_error_call", path, some dump)
    | ["heartbeat_call", path, dump] => pure ("heartbeat_call", path, some dump)
    | ["close_call", path, dump] => pure ("close_call", path, some dump)
    | ["mochi_mmap_u64_tail", path, dump] => pure ("mochi_mmap_u64_tail", path, some dump)
    | ["mochi_mmap_slice_tail", path, dump] => pure ("mochi_mmap_slice_tail", path, some dump)
    | ["mochi_mmap_model_tail", path, dump] => pure ("mochi_mmap_model_tail", path, some dump)
    | ["mochi_mmap_eq_call", path, dump] => pure ("mochi_mmap_eq_call", path, some dump)
    | ["slice_memcpy_call", path, dump] => pure ("slice_memcpy_call", path, some dump)
    | ["slice_alloc_call", path, dump] => pure ("slice_alloc_call", path, some dump)
    | ["init_rip_foreach", path, dump] => pure ("init_rip_foreach", path, some dump)
    | ["init_rip_finalizer", path, dump] => pure ("init_rip_finalizer", path, some dump)
    | ["init_rip_class", path, dump] => pure ("init_rip_class", path, some dump)
    | ["init_register_call", path, dump] => pure ("init_register_call", path, some dump)
    | ["mmap_call", path, dump] => pure ("mmap_call", path, some dump)
    | ["malloc_call", path, dump] => pure ("malloc_call", path, some dump)
    | ["stat_call", path, dump] => pure ("stat_call", path, some dump)
    | ["open_call", path, dump] => pure ("open_call", path, some dump)
    | ["open_errno_call", path, dump] => pure ("open_errno_call", path, some dump)
    | ["open_once_call", path, dump] => pure ("open_once_call", path, some dump)
    | ["open_loop_small", path, dump] => pure ("open_loop_small", path, some dump)
    | ["open_loop_large", path, dump] => pure ("open_loop_large", path, some dump)
    | ["open_errno", path, dump] => pure ("open_errno", path, some dump)
    | ["open_prologue_small", path, dump] => pure ("open_prologue_small", path, some dump)
    | ["open_prologue_large", path, dump] => pure ("open_prologue_large", path, some dump)
    | ["finalize_munmap_call", path, dump] => pure ("finalize_munmap_call", path, some dump)
    | ["finalize_free_empty", path, dump] => pure ("finalize_free_empty", path, some dump)
    | ["finalize_free_nonempty", path, dump] => pure ("finalize_free_nonempty", path, some dump)
    | _ => throw (IO.userError "expected symbol, objdump JSON, and optional relocated bytes")
  let bytes ← match symbol with
    | "mread_put_slice" => pure Mochi.Machine.Mread.readerPutSliceBytes
    | "mread_put_text" => pure Mochi.Machine.Mread.readerPutTextBytes
    | "mread_die3" => pure Mochi.Machine.Mread.readerDie3Bytes
    | "mread_die" => pure Mochi.Machine.Mread.readerDieBytes
    | "mread_damaged" => pure Mochi.Machine.Mread.readerDamagedBytes
    | "mread_span" => pure Mochi.Machine.Mread.readerSpanBytes
    | "mread_word" => pure Mochi.Machine.Mread.readWordBytes
    | "mread_cell" => pure Mochi.Machine.Mread.cellPartBytes
    | "mread_memcpy" => pure Mochi.Machine.Mread.readerMemcpyBytes
    | "mread_memset" => pure Mochi.Machine.Mread.readerMemsetBytes
    | "mread_need_count" => pure Mochi.Machine.Mread.readerNeedCountBytes
    | "mread_parse" => pure Mochi.Machine.Mread.readerParseBytes
    | "mread_line" => pure Mochi.Machine.Mread.readerLineBytes
    | "mread_flush" => pure Mochi.Machine.Mread.Syscall.flushBytes
    | "mread_put_string" => pure Mochi.Machine.Mread.putStringBytes
    | "mread_put_number" => pure Mochi.Machine.Mread.putNumberBytes
    | "mread_put_char" => pure Mochi.Machine.Mread.Syscall.putCharBytes
    | "mread_rows" => pure Mochi.Machine.Mread.readerRowsBytes
    | "error_path" => pure errorPathBytes
    | "no_memory_args" => pure noMemoryArgsBytes
    | "open_error_jump" => pure openErrorJumpBytes
    | "mmap_error_jump" => pure mmapErrorJumpBytes
    | "no_memory_error_jump" => pure noMemoryErrorJumpBytes
    | "error_saved_errno" => pure savedErrnoBytes
    | "error_free_args" => pure errorFreeArgsBytes
    | "decode_error_args" => pure decodeErrorArgsBytes
    | "error_alloc_guard" => pure errorAllocGuardBytes
    | "error_object_move" => pure errorObjectMoveBytes
    | "io_success_jump_small" => pure (ioSuccessJumpBytes false)
    | "io_success_jump_large" => pure (ioSuccessJumpBytes true)
    | "object_alloc_args_external" => pure (objectAllocArgsBytes true)
    | "object_alloc_args_io" => pure (objectAllocArgsBytes false)
    | "external_alloc_guard_small" => pure (externalAllocGuardBytes false)
    | "external_alloc_guard_large" => pure (externalAllocGuardBytes true)
    | "io_alloc_guard_small" => pure (ioAllocGuardBytes false)
    | "io_alloc_guard_large" => pure (ioAllocGuardBytes true)
    | "class_scalar_load" | "class_vector_load" => do
        let some dump := tailDump | throw (IO.userError "class load bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        let count := if symbol == "class_vector_load" then 4 else 3
        let [a,b,c,z] := bytes.drop count | throw (IO.userError "class displacement bytes missing")
        let expected := if symbol == "class_vector_load" then classVectorLoadBytes a b c z
          else classScalarLoadBytes a b c z
        unless bytes == expected do throw (IO.userError "class load opcode or operand fields differ")
        pure bytes
    | "constructor_class_spill" => pure constructorClassSpillBytes
    | "open_loop_small" | "open_loop_large" => do
        let some dump := tailDump | throw (IO.userError "complete open loop bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        let large := symbol == "open_loop_large"
        let callOffset := if large then 11 else 10
        let [a,b,c,z] := (bytes.drop (callOffset+1)).take 4
          | throw (IO.userError "open CALL displacement bytes missing")
        let [qa,qb,qc,qz] := (bytes.drop (callOffset+12)).take 4
          | throw (IO.userError "errno CALL displacement bytes missing")
        let [ea,eb,ec,ez] := (bytes.drop (callOffset+23)).take 4
          | throw (IO.userError "terminal errno displacement bytes missing")
        unless bytes == openLoopBytes large a b c z qa qb qc qz ea eb ec ez do
          throw (IO.userError "complete open loop opcode or operand fields differ")
        pure bytes
    | "open_errno" => do
        let some dump := tailDump | throw (IO.userError "constructor errno bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        let [a,b,c,z] := bytes.drop 7 | throw (IO.userError "errno displacement bytes missing")
        unless bytes == openErrnoBytes a b c z do
          throw (IO.userError "constructor errno opcode or operand fields differ")
        pure bytes
    | "open_prologue_small" | "open_prologue_large" => do
        let some dump := tailDump | throw (IO.userError "constructor prologue bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        unless bytes.length == 51 do throw (IO.userError "constructor prologue length differs")
        let [ia,ib,ic,iz] := (bytes.drop 9).take 4 | throw (IO.userError "init displacement bytes missing")
        let [oa,ob,oc,oz] := (bytes.drop 47).take 4 | throw (IO.userError "once displacement bytes missing")
        unless bytes == openPrologueBytes (symbol == "open_prologue_large") ia ib ic iz oa ob oc oz do
          throw (IO.userError "constructor prologue opcode or operand fields differ")
        pure bytes
    | "map_header_dispatch_small" => pure (mapHeaderDispatchBytes false)
    | "map_header_dispatch_large" => pure (mapHeaderDispatchBytes true)
    | "map_header_four_small" => pure (mapHeaderFourBytes false)
    | "map_header_four_large" => pure (mapHeaderFourBytes true)
    | "map_header_nonzero_small" => pure (mapHeaderNonzeroBytes false)
    | "map_header_nonzero_large" => pure (mapHeaderNonzeroBytes true)
    | "map_header_small_small" => pure (mapHeaderSmallBytes false)
    | "map_header_small_large" => pure (mapHeaderSmallBytes true)
    | "map_header_tiny_small" => pure (mapHeaderTinyBytes false)
    | "map_header_tiny_large" => pure (mapHeaderTinyBytes true)
    | "map_header_bulk_small" => pure (mapHeaderBulkBytes false)
    | "map_header_bulk_large" => pure (mapHeaderBulkBytes true)
    | "open_initial_small" => pure (openInitialBytes false)
    | "open_initial_large" => pure (openInitialBytes true)
    | "close_args" => pure closeArgsBytes
    | "external_header_value" => pure externalHeaderValueBytes
    | "external_header_store" => pure externalHeaderStoreBytes
    | "external_vex_store" => pure externalVexStoreBytes
    | "external_class_move" => pure vectorMovqBytes
    | "external_map_move" => pure externalMapMoveBytes
    | "external_unpack" => pure externalUnpackBytes
    | "external_legacy_store" => pure externalLegacyStoreBytes
    | "constructor_insert" => pure constructorInsertBytes
    | "constructor_load" => pure constructorLoadBytes
    | "io_result_ok" => pure (ioResultWordsBytes false)
    | "io_result_error" => pure (ioResultWordsBytes true)
    | "map_header_prepare" => pure mapHeaderPrepareBytes
    | "map_header_last_word" => pure mapHeaderLastWordBytes
    | "map_header_first_word" => pure mapHeaderFirstWordBytes
    | "mmap_args" => pure mmapArgsBytes
    | "mmap_result_small" => pure (mmapResultBytes false)
    | "mmap_result_large" => pure (mmapResultBytes true)
    | "malloc_args" => pure mallocArgsBytes
    | "malloc_result_small" => pure (mallocResultBytes false)
    | "malloc_result_large" => pure (mallocResultBytes true)
    | "map_alloc_init_small" => pure (mapAllocInitBytes false)
    | "map_alloc_init_large" => pure (mapAllocInitBytes true)
    | "stat_result_small" => pure (statResultBytes false)
    | "stat_result_large" => pure (statResultBytes true)
    | "stat_prepare_small" => pure (statPrepareBytes false)
    | "stat_prepare_large" => pure (statPrepareBytes true)
    | "open_tag_small" => pure (openTagBytes false)
    | "open_tag_large" => pure (openTagBytes true)
    | "open_args_small" => pure (openArgsBytes false)
    | "open_args_large" => pure (openArgsBytes true)
    | "open_result_small" => pure (openResultBytes false)
    | "open_result_large" => pure (openResultBytes true)
    | "open_epilogue_small" => pure (openEpilogueBytes false)
    | "open_epilogue_large" => pure (openEpilogueBytes true)
    | "open_canary_load" => pure canaryLoadBytes
    | "open_canary_sub" => pure canarySubBytes
    | "slice_vmovq" => pure vectorMovqBytes
    | "slice_vpunpcklqdq" => pure vectorUnpackBytes
    | "slice_vmovdqu" => pure vectorStoreBytes
    | "slice_movq" => pure legacyMovqBytes
    | "slice_punpcklqdq" => pure legacyUnpackBytes
    | "slice_movups" => pure legacyStoreBytes
    | "slice_copy_loop" => pure sliceCopyLoopBytes
    | "slice_vex_setup" => pure sliceVexSetupBytes
    | "slice_legacy_setup" => pure sliceLegacySetupBytes
    | "slice_payload_prefix" => pure slicePayloadPrefixBytes
    | "slice_payload_reload" => pure slicePayloadReloadBytes
    | "init_prefix" => pure initPrefixBytes
    | "init_return" => pure initReturnBytes
    | "init_foreach" => pure initForeachBytes
    | "init_finalizer" => pure initFinalizerBytes
    | "init_rip_foreach" | "init_rip_finalizer" | "init_rip_class" => do
        let some dump := tailDump | throw (IO.userError "RIP-relative bytes required")
        let header : List UInt8 := match symbol with
          | "init_rip_foreach" => [0x48,0x8d,0x35]
          | "init_rip_finalizer" => [0x48,0x8d,0x3d]
          | _ => [0x48,0x89,0x05]
        let bytes := (← IO.FS.readBinFile dump).toList
        unless bytes.length == 7 && bytes.take 3 == header do
          throw (IO.userError "RIP-relative opcode or register fields differ")
        pure bytes
    | "init_class_client" => pure initClassClientBytes
    | "init_class_local" => pure initClassLocalBytes
    | "init_class_legacy" => pure initClassLegacyBytes
    | "finalize_prefix" => pure finalizePrefixBytes
    | "finalize_prepare" => pure finalizePrepareBytes
    | "finalize_reload" => pure finalizeReloadBytes
    | "slice_body_prefix" => pure sliceBodyPrefixBytes
    | "slice_short_return" => pure sliceShortReturnBytes
    | "slice_payload_return" => pure slicePayloadReturnBytes
    | "slice_header_count" => pure headerCountBytes
    | "slice_header_pointer" => pure headerPointerBytes
    | "slice_header_tag_value" => pure headerTagValueBytes
    | "slice_header_tag_store" => pure headerTagStoreBytes
    | "map_foreach" => pure foreachBytes
    | "mochi_mmap_u8" => pure u8Bytes
    | "mochi_mmap_size" => pure sizeBytes
    | "mochi_mmap_slice" => pure sliceEntryBytes
    | "mochi_mmap_model" => pure modelEntryBytes
    | "mochi_mmap_eq_prefix" => pure eqPrefixBytes
    | "mochi_mmap_eq_suffix" => pure eqSuffixBytes
    | "mochi_mmap_eq_false" => pure eqFalseBytes
    | "mochi_mmap_u64" => pure u64Bytes
    | "mochi_mmap_eq_call" | "slice_alloc_call" | "slice_memcpy_call" | "finalize_munmap_call" | "init_register_call" | "open_call" | "open_errno_call" | "open_once_call" | "stat_call" | "malloc_call" | "mmap_call" | "close_call" | "object_alloc_call" | "heartbeat_call" | "decode_error_call" | "error_free_call" => do
        let some dump := tailDump | throw (IO.userError "call bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        unless bytes.length == 5 && bytes.head? == some 0xe8 do
          throw (IO.userError "expected an E8 call and four displacement bytes")
        pure bytes
    | "mochi_mmap_u64_tail" | "mochi_mmap_slice_tail" | "mochi_mmap_model_tail"
      | "finalize_free_empty" | "finalize_free_nonempty" => do
        let some dump := tailDump | throw (IO.userError "tail bytes required")
        let bytes := (← IO.FS.readBinFile dump).toList
        unless bytes.length == 5 && bytes.head? == some 0xe9 do
          throw (IO.userError "expected an E9 jump and four displacement bytes")
        pure bytes
    | _ => throw (IO.userError s!"unknown symbol {symbol}")
  let rows : Array Row ← IO.ofExcept <| fromJson? (← IO.ofExcept <| Json.parse (← IO.FS.readFile path))
  if symbol == "mread_put_text" then
    let mutants ← IO.ofExcept (checkTextRows bytes rows)
    let mut index := 0
    for row in rows do
      let words := (row.text.splitOn " ").filter (· != "")
      let isNop := words.any (·.startsWith "nop") || words==["xchg","%ax,%ax"]
      let changed := {row with text := if isNop then "hlt" else "nop"}
      if (checkTextRows bytes (rows.set! index changed)).isOk then
        throw (IO.userError "text instruction mutation accepted")
      index := index+1
    let some bitIndex := rows.findIdx? (·.pc==6)
      | throw (IO.userError "BT row missing")
    let some bitRow := rows[bitIndex]?
      | throw (IO.userError "BT row missing")
    for changedText in ["bt $61,%rdi", "bt $62,%rsi", "bt $62,%edi", "btr $62,%rdi"] do
      if (checkTextRows bytes (rows.set! bitIndex {bitRow with text := changedText})).isOk then
        throw (IO.userError "BT operand mutation accepted")
    IO.println s!"{symbol}: 109 objdump boundaries, instruction ASTs and targets agree, {mutants} changed branch conditions rejected"
    IO.println "Rejected all 109 text instruction replacements and four BT operand mutations"
    return
  if symbol == "mread_put_slice" then
    let mutants ← IO.ofExcept (checkSliceRows bytes rows)
    IO.println s!"{symbol}: 204 selected objdump boundaries, instruction ASTs and targets agree, {mutants} changed branch conditions rejected"
    return
  if symbol == "mread_die3" || symbol == "mread_die" || symbol == "mread_damaged" then
    let mutants ← IO.ofExcept (checkErrorRows bytes rows)
    IO.println s!"{symbol}: {rows.size} objdump boundaries, instruction ASTs and syscall opcodes agree, {mutants} changed branch conditions rejected"
    return
  if symbol == "mread_span" then
    let mutants ← IO.ofExcept (checkSpanRows bytes rows)
    IO.println s!"{symbol}: {rows.size} objdump boundaries, instruction ASTs and targets agree; {mutants} changed branch conditions rejected"
    return
  if symbol == "mread_flush" || symbol == "mread_put_char" || symbol == "mread_put_string" || symbol == "mread_put_number" then
    let mutants ← IO.ofExcept (checkOutputRows bytes rows)
    IO.println s!"{symbol}: {rows.size} objdump boundaries, instruction ASTs and syscall opcodes agree; {mutants} changed branch conditions rejected"
    return
  if symbol == "mread_parse" then
    let mutants ← IO.ofExcept (checkParserRows bytes rows)
    IO.println s!"{symbol}: {rows.size} objdump boundaries, ASTs and branch targets agree; {mutants} changed branch conditions rejected"
    return
  if symbol == "mread_rows" || symbol == "mread_need_count" || symbol == "mread_line" then
    let mutants ← IO.ofExcept (checkReaderRows bytes rows)
    IO.println s!"{symbol}: {rows.size} objdump boundaries, instruction ASTs, and branch targets agree; {mutants} changed branch conditions rejected"
    return
  if symbol == "mread_memset" then
    let mutants ← IO.ofExcept (checkFillRows bytes rows)
    IO.println s!"{symbol}: {rows.size} objdump boundaries, instruction ASTs, and branch targets agree; {mutants} changed branch conditions rejected"
    return
  if symbol == "constructor_class_spill" then
    let some (decoded,[]) := Encoding.decodeConstructorStore bytes
      | throw (IO.userError "constructor qword store decoder rejected the quoted bytes")
    let #[row] := rows | throw (IO.userError "constructor qword store instruction count differs")
    IO.ofExcept (compareConstructorStore decoded row)
    IO.println s!"{symbol}: objdump boundary and qword store operands agree"
    return
  if symbol == "constructor_insert" || symbol == "constructor_load" || symbol == "class_vector_load" then
    let some (decoded,[]) := Encoding.decodeConstructorVector bytes
      | throw (IO.userError "constructor vector decoder rejected the quoted bytes")
    let #[row] := rows | throw (IO.userError "constructor vector instruction count differs")
    IO.ofExcept (compareConstructorVector decoded row)
    IO.println s!"{symbol}: objdump boundary and vector operands agree"
    return
  if symbol == "open_canary_load" || symbol == "open_canary_sub" then
    let some (decoded,[]) := Encoding.decodeG 0 0 bytes
      | throw (IO.userError "canary decoder rejected the quoted bytes")
    let #[row] := rows | throw (IO.userError "canary instruction count differs")
    IO.ofExcept (compareFs (0,decoded) row)
    IO.println s!"{symbol}: objdump boundary, FS segment and scalar operands agree"
    return
  if symbol == "slice_vmovq" || symbol == "slice_vpunpcklqdq" || symbol == "slice_vmovdqu" || symbol == "external_vex_store" || symbol == "external_class_move" then
    let some (decoded,[]) := Encoding.decodeVector bytes
      | throw (IO.userError "vector decoder rejected the quoted bytes")
    let #[row] := rows | throw (IO.userError "vector instruction count differs")
    IO.ofExcept (compareVector decoded row)
    IO.println s!"{symbol}: objdump boundary and vector operands agree"
    return
  if symbol == "slice_movq" || symbol == "slice_punpcklqdq" || symbol == "slice_movups" ||
      symbol == "external_map_move" || symbol == "external_unpack" || symbol == "external_legacy_store" then
    let some (decoded,[]) := Encoding.decodeLegacyVector bytes
      | throw (IO.userError "legacy vector decoder rejected the quoted bytes")
    let #[row] := rows | throw (IO.userError "legacy vector instruction count differs")
    IO.ofExcept (compareLegacyVector decoded row)
    IO.println s!"{symbol}: objdump boundary and legacy vector operands agree"
    return
  let epilogue := symbol == "open_epilogue_small" || symbol == "open_epilogue_large"
  let prologue := symbol == "open_prologue_small" || symbol == "open_prologue_large"
  let tlsOffset : Option Int64 := match symbol with
    | "open_epilogue_small" | "open_epilogue_large" => some 8
    | "open_prologue_small" | "open_prologue_large" => some 24
    | _ => none
  let tiny := symbol == "map_header_tiny_small" || symbol == "map_header_tiny_large"
  let some listing := (if tiny then Encoding.scanH 0 bytes.length 0 bytes
      else if epilogue || prologue then Encoding.scanG 0 bytes.length 0 bytes
      else Encoding.scanF bytes.length 0 bytes)
    | throw (IO.userError "decoder rejected the quoted bytes")
  unless rows.size == listing.length do throw (IO.userError "instruction count differs")
  let mut mutants := 0
  for (item, row) in listing.zip rows.toList do
    IO.ofExcept (if tlsOffset == some item.1 then compareFs item row else compareOne item row)
    if let .branch condition target := item.2.kind then
      for cc in [CondCode.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g] do
        if condition != some cc then
          let changed := (item.1, { item.2 with kind := .branch (some cc) target })
          if (compareOne changed row).isOk then
            throw (IO.userError s!"missed branch-condition mutant at {row.pc}")
          mutants := mutants + 1
  IO.println s!"{symbol}: {rows.size} objdump boundaries, instruction ASTs, and branch targets agree; {mutants} changed branch conditions rejected"
