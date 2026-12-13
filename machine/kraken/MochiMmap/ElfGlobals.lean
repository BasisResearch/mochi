import MochiMmap.ElfText
import MochiMmap.StoreWord

namespace Mochi.Machine.Mmap.Elf

/-- A sized zero-initialized object in a writable ELF load segment. -/
structure BssPlacement where
  address : Nat
  size : Nat
  sectionIndex : Nat
  sectionAddress : Nat
  sectionSize : Nat
  loadAddress : Nat
  loadFileSize : Nat
  loadMemorySize : Nat
  deriving DecidableEq, Repr

/-- Search indexes are checked against the same full ELF tables as code symbols. -/
def locateBss (b : Input) (symbolName : List UInt8)
    (symtabIndex symbolIndex loadIndex : Nat) : Option BssPlacement := do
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
      let sectionIndex := b.word (sym+6) 2
      let address := b.word (sym+8) 8
      let size := b.word (sym+16) 8
      if strings.type ≠ 3 ∨ names.type ≠ 3 ∨
          !rangeOK b strings.offset strings.size ∨ !rangeOK b names.offset names.size ∨
          !named b strings (b.word sym 4) symbolName ∨
          (b.word (sym+4) 1 ≠ 0x01 ∧ b.word (sym+4) 1 ≠ 0x11) ∨ b.word (sym+5) 1 ≠ 0 ∨
          sectionIndex = 0 ∨ sectionIndex ≥ shnum ∨ loadIndex ≥ b.word 56 2 then none else do
        let zeroSection := readSection b shoff sectionIndex
        let ph := b.word 32 8 + 56 * loadIndex
        let loadOffset := b.word (ph+8) 8
        let loadAddress := b.word (ph+16) 8
        let loadFileSize := b.word (ph+32) 8
        let loadMemorySize := b.word (ph+40) 8
        let alignment := b.word (ph+48) 8
        if zeroSection.type ≠ 8 ∨ zeroSection.flags % 8 ≠ 3 ∨
            !named b names zeroSection.name [46,98,115,115] ∨ size = 0 ∨
            address < zeroSection.va ∨ address+size > zeroSection.va+zeroSection.size ∨
            b.word ph 4 ≠ 1 ∨ b.word (ph+4) 4 % 8 ≠ 6 ∨
            loadFileSize > loadMemorySize ∨ loadAddress+loadMemorySize > 2^64 ∨
            !rangeOK b loadOffset loadFileSize ∨
            alignment ≠ 4096 ∨ loadOffset % alignment ≠ loadAddress % alignment ∨
            zeroSection.va < loadAddress+loadFileSize ∨ zeroSection.va+zeroSection.size > loadAddress+loadMemorySize
          then none else
          some ⟨address,size,sectionIndex,zeroSection.va,zeroSection.size,loadAddress,loadFileSize,loadMemorySize⟩

/-- The object's complete bytes belong to the segment's zero-fill range. -/
theorem locateBss_bounds (b : Input) (name : List UInt8) (symtab symbol load : Nat)
    (p : BssPlacement) (h : locateBss b name symtab symbol load = some p) :
    headerOK b = true ∧ 0 < p.size ∧ p.sectionAddress ≤ p.address ∧
    p.address+p.size ≤ p.sectionAddress+p.sectionSize ∧
    p.loadAddress+p.loadFileSize ≤ p.sectionAddress ∧
    p.sectionAddress+p.sectionSize ≤ p.loadAddress+p.loadMemorySize ∧
    p.loadAddress+p.loadMemorySize ≤ 2^64 := by
  unfold locateBss at h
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

/-- An explicit finite zero store realizes the checked global object's initial word. -/
def bssMemory (p : BssPlacement) (bias : Nat) (env : DataMem) : DataMem :=
  Mem.storeInt env (BitVec.ofNat 64 (bias+p.address)) p.size 0

theorem bss_object_loads (b : Input) (name : List UInt8) (symtab symbol load : Nat)
    (p : BssPlacement) (bias : Nat) (env : DataMem)
    (h : locateBss b name symtab symbol load = some p) :
    ∃ mem, Mem.loadInt mem (BitVec.ofNat 64 (bias+p.address)) p.size = some 0 := by
  have hb := locateBss_bounds b name symtab symbol load p h
  have hsize : p.size ≤ 2^64 := by omega
  refine ⟨bssMemory p bias env,?_⟩
  rw [bssMemory,Mem.loadInt_storeInt _ _ _ _ hsize,ofBytes_toBytes]
  simp


/-- Ordered bounded address windows remain disjoint under a common relocation. -/
theorem relocated_ranges_ne (bias left leftSize right rightSize i j : Nat)
    (hOrder : left+leftSize ≤ right) (hBound : right+rightSize ≤ 2^64)
    (hi : i < leftSize) (hj : j < rightSize) :
    BitVec.ofNat 64 (bias+left)+BitVec.ofNat 64 i ≠
      BitVec.ofNat 64 (bias+right)+BitVec.ofNat 64 j := by
  intro h
  have he : BitVec.ofNat 64 (bias)+BitVec.ofNat 64 (left+i) =
      BitVec.ofNat 64 (bias)+BitVec.ofNat 64 (right+j) := by
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h
  have hr : BitVec.ofNat 64 (left+i)+BitVec.ofNat 64 bias =
      BitVec.ofNat 64 (right+j)+BitVec.ofNat 64 bias := by
    simpa only [BitVec.add_comm] using he
  have hwords := (BitVec.add_left_inj (BitVec.ofNat 64 bias)).mp hr
  have hLeft : left+i < 2^64 := by omega
  have hRight : right+j < 2^64 := by omega
  have hn := congrArg BitVec.toNat hwords
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hLeft,Nat.mod_eq_of_lt hRight] at hn
  omega

/-- Initializing a later BSS object preserves the complete current code image. -/
theorem TextLoaded.store_bss (b : Input) (offset address size bias : Nat)
    (mem : DataMem) (p : BssPlacement)
    (hText : TextLoaded b offset address size bias mem)
    (hOrder : address+size ≤ p.address) (hBound : p.address+p.size ≤ 2^64) :
    TextLoaded b offset address size bias (bssMemory p bias mem) := by
  intro i hi
  change (Mem.storeInt mem (BitVec.ofNat 64 (bias+p.address)) p.size 0).get?
    (BitVec.ofNat 64 (bias+address+i)) = b.read (offset+i)
  apply Eq.trans (Mem.get?_storeInt_of_ne _ _ _ _ _ ?_) (hText i hi)
  intro j hj
  simpa only [BitVec.ofNat_add] using
    relocated_ranges_ne bias address size p.address p.size i j hOrder hBound hi hj

/-- Initializing a lower BSS object preserves a separate higher object's word. -/
theorem bss_memory_high_word (lower higher : BssPlacement) (bias : Nat) (mem : DataMem)
    (hOrder : lower.address+lower.size ≤ higher.address)
    (hBound : higher.address+higher.size ≤ 2^64) :
    Mem.loadInt (bssMemory lower bias mem) (BitVec.ofNat 64 (bias+higher.address)) higher.size =
      Mem.loadInt mem (BitVec.ofNat 64 (bias+higher.address)) higher.size := by
  apply Mem.loadInt_congr
  intro i hi
  apply Mem.get?_storeInt_of_ne
  intro j hj
  exact Ne.symm (relocated_ranges_ne bias lower.address lower.size higher.address higher.size
    j i hOrder hBound hj hi)

/-- One finite memory image contains the quoted code and both initial global words. -/
theorem text_bss_loads (b : Input) (offset address size bias : Nat) (env : DataMem)
    (lower higher : BssPlacement) (hFile : offset+size ≤ b.size) (hSize : b.size ≤ 2^64)
    (hCodeOrder : address+size ≤ lower.address)
    (hObjectOrder : lower.address+lower.size ≤ higher.address)
    (hBound : higher.address+higher.size ≤ 2^64) :
    ∃ mem, TextLoaded b offset address size bias mem ∧
      Mem.loadInt mem (BitVec.ofNat 64 (bias+lower.address)) lower.size = some 0 ∧
      Mem.loadInt mem (BitVec.ofNat 64 (bias+higher.address)) higher.size = some 0 := by
  let code := textMemory b offset address size bias env
  let initializedHigher := bssMemory higher bias code
  let initialized := bssMemory lower bias initializedHigher
  have hLowerBound : lower.address+lower.size ≤ 2^64 := by omega
  have hText := textMemory_loaded b offset address size bias env hFile hSize
  have hTextHigher := hText.store_bss b offset address size bias code higher
    (by omega) hBound
  have hTextBoth := hTextHigher.store_bss b offset address size bias initializedHigher lower
    hCodeOrder hLowerBound
  refine ⟨initialized,hTextBoth,?_,?_⟩
  · dsimp only [initialized,bssMemory]
    rw [Mem.loadInt_storeInt _ _ _ _ (by omega),ofBytes_toBytes]
    simp
  · dsimp only [initialized]
    rw [bss_memory_high_word lower higher bias initializedHigher hObjectOrder hBound]
    dsimp only [initializedHigher,bssMemory]
    rw [Mem.loadInt_storeInt _ _ _ _ (by omega),ofBytes_toBytes]
    simp

end Mochi.Machine.Mmap.Elf
