import MochiMmap.ElfInput

namespace Mochi.Machine.Mmap.Elf
structure Section where
  name : Nat
  type : Nat
  flags : Nat
  va : Nat
  offset : Nat
  size : Nat
  link : Nat
  entrySize : Nat
  deriving DecidableEq, Repr

def sectionAt (word : Nat → Nat → Nat) (table index : Nat) : Section :=
  let o := table + 64 * index
  ⟨word o 4, word (o+4) 4, word (o+8) 8, word (o+16) 8,
    word (o+24) 8, word (o+32) 8, word (o+40) 4, word (o+56) 8⟩

def readSection (b : Input) (table index : Nat) : Section :=
  sectionAt b.word table index

def rangeOK (b : Input) (offset size : Nat) : Bool := offset + size ≤ b.size

def named (b : Input) (strings : Section) (name : Nat) (text : List UInt8) : Bool :=
  name + text.length < strings.size &&
    b.slice (strings.offset + name) (text.length + 1) == text ++ [0]

/-- Only conventional ELF64 little-endian x86-64 tables; extended indexes are
rejected. This checks tables/ranges and selected placement, not dynamic loading. -/
def headerOK (b : Input) : Bool :=
  64 ≤ b.size && b.size ≤ 2^64 && b.slice 0 7 == [127,69,76,70,2,1,1] &&
  (b.word 16 2 == 2 || b.word 16 2 == 3) && b.word 18 2 == 62 && b.word 20 4 == 1 &&
  b.word 52 2 == 64 && b.word 54 2 == 56 && b.word 58 2 == 64 &&
  0 < b.word 56 2 && 0 < b.word 60 2 && b.word 60 2 < 0xff00 &&
  b.word 62 2 < b.word 60 2 &&
  rangeOK b (b.word 32 8) (56 * b.word 56 2) &&
  rangeOK b (b.word 40 8) (64 * b.word 60 2)

structure Placement where
  fileOffset : Nat
  virtualAddress : Nat
  size : Nat
  textIndex : Nat
  textOffset : Nat
  textAddress : Nat
  textSize : Nat
  loadOffset : Nat
  loadAddress : Nat
  loadFileSize : Nat
  deriving DecidableEq, Repr

/-- The indexes are untrusted search hints. The checker follows the symbol's
section index and string-table links, checks names/types/bounds and independently
reconciles symbol -> section -> file with symbol -> PT_LOAD -> file. -/
def locateSymbol (b : Input) (symbolName : List UInt8)
    (symtabIndex symbolIndex loadIndex : Nat) : Option Placement := do
  if !headerOK b then none else do
    let shoff := b.word 40 8
    let shnum := b.word 60 2
    let symtab := readSection b shoff symtabIndex
    if symtabIndex ≥ shnum ∨ symtab.type ≠ 2 ∨ symtab.entrySize ≠ 24 ∨
        symtab.size % 24 ≠ 0 ∨ symbolIndex ≥ symtab.size / 24 ∨
        symtab.link ≥ shnum ∨ !rangeOK b symtab.offset symtab.size then none else do
      let strings := readSection b shoff symtab.link
      let names := readSection b shoff (b.word 62 2)
      let sym := symtab.offset + symbolIndex * 24
      let textIndex := b.word (sym+6) 2
      let va := b.word (sym+8) 8
      let size := b.word (sym+16) 8
      if strings.type ≠ 3 ∨ names.type ≠ 3 ∨
          !rangeOK b strings.offset strings.size ∨ !rangeOK b names.offset names.size ∨
          !named b strings (b.word sym 4) symbolName ∨
          (b.word (sym+4) 1 ≠ 0x02 ∧ b.word (sym+4) 1 ≠ 0x12) ∨ b.word (sym+5) 1 ≠ 0 ∨
          textIndex = 0 ∨ textIndex ≥ shnum ∨ loadIndex ≥ b.word 56 2 then none else do
        let text := readSection b shoff textIndex
        let ph := b.word 32 8 + 56 * loadIndex
        let loadOffset := b.word (ph+8) 8
        let loadAddress := b.word (ph+16) 8
        let loadFileSize := b.word (ph+32) 8
        let loadMemorySize := b.word (ph+40) 8
        let alignment := b.word (ph+48) 8
        let fileOffset := text.offset + (va - text.va)
        if text.type ≠ 1 ∨ text.flags % 8 ≠ 6 ∨
            !named b names text.name [46,116,101,120,116] ∨
            !rangeOK b text.offset text.size ∨ size = 0 ∨
            va < text.va ∨ va + size > text.va + text.size ∨
            b.word ph 4 ≠ 1 ∨ b.word (ph+4) 4 % 8 ≠ 5 ∨
            loadFileSize > loadMemorySize ∨ loadAddress+loadMemorySize > 2^64 ∨ !rangeOK b loadOffset loadFileSize ∨
            alignment ≠ 4096 ∨ loadOffset % alignment ≠ loadAddress % alignment ∨
            va < loadAddress ∨ va + size > loadAddress + loadFileSize ∨
            fileOffset ≠ loadOffset + (va - loadAddress) ∨
            !rangeOK b fileOffset size then none else
          some ⟨fileOffset, va, size, textIndex, text.offset, text.va, text.size,
            loadOffset, loadAddress, loadFileSize⟩


end Mochi.Machine.Mmap.Elf

namespace Mochi.Machine.Mmap.Elf

/-- A successful symbol lookup establishes bounded file bytes and matching
section/segment addresses. Search indexes supply no unchecked placement fact. -/
theorem locateSymbol_bounds (b : Input) (name : List UInt8) (symtab symbol load : Nat)
    (p : Placement) (h : locateSymbol b name symtab symbol load=some p) :
    headerOK b=true ∧ 0 < p.size ∧ p.fileOffset+p.size ≤ b.size ∧
    p.textOffset+p.textSize ≤ b.size ∧ p.textAddress ≤ p.virtualAddress ∧
    p.virtualAddress+p.size ≤ p.textAddress+p.textSize ∧
    p.fileOffset=p.textOffset+(p.virtualAddress-p.textAddress) ∧
    p.fileOffset=p.loadOffset+(p.virtualAddress-p.loadAddress) ∧
    p.loadAddress ≤ p.virtualAddress ∧
    p.virtualAddress+p.size ≤ p.loadAddress+p.loadFileSize ∧
    p.loadOffset+p.loadFileSize ≤ b.size ∧ p.loadAddress+p.loadFileSize ≤ 2^64 := by
  unfold locateSymbol at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst p
          simp_all [rangeOK]
          omega

end Mochi.Machine.Mmap.Elf

