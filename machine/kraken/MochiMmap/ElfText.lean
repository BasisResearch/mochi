import MochiMmap.ElfSymbol
import MochiMmap.MapHeaderWords

namespace Mochi.Machine.Mmap.Elf

/-- The admitted ELF size is bounded independently of machine-word overflow. -/
theorem headerOK_size (b : Input) (h : headerOK b=true) : 64 ≤ b.size ∧ b.size ≤ 2^64 := by
  simp only [headerOK,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

/-- A finite store of the exact quoted text provides every current code byte. -/
theorem bytesAt_store (mem : DataMem) (address : BitVec 64) (bytes : List UInt8)
    (hsize : bytes.length ≤ 2^64) : BytesAt (Mem.storeBytes mem address bytes) address bytes := by
  have hload := Mem.loadBytes_storeBytes mem address bytes hsize
  intro i hi
  have h := get_of_load_bytes (Mem.storeBytes mem address bytes) address bytes bytes.length hload i hi
  simpa only [getElem!_pos bytes i hi,List.getElem?_eq_getElem hi] using h

/-- Current text memory keeps each bounded ELF byte at its relocated virtual
address. Loader permissions and dynamic symbol binding remain explicit inputs. -/
def TextLoaded (b : Input) (offset address size bias : Nat) (mem : DataMem) : Prop :=
  ∀ i, i < size → mem.get? (BitVec.ofNat 64 (bias+address+i))=b.read (offset+i)

def textMemory (b : Input) (offset address size bias : Nat) (env : DataMem) : DataMem :=
  Mem.storeBytes env (BitVec.ofNat 64 (bias+address)) (b.slice offset size)

/-- The bounded executable text relation has a concrete finite memory witness. -/
theorem textMemory_loaded (b : Input) (offset address size bias : Nat) (env : DataMem)
    (hbound : offset+size ≤ b.size) (hsize : b.size ≤ 2^64) :
    TextLoaded b offset address size bias (textMemory b offset address size bias env) := by
  have hlength : (b.slice offset size).length=size := by simp [Input.slice,byteSlice]
  have hc := bytesAt_store env (BitVec.ofNat 64 (bias+address)) (b.slice offset size) (by omega)
  intro i hi
  have hbyte := hc i (by omega)
  have hin : offset+i < b.size := by omega
  simpa [textMemory,Input.read,hin,Input.slice,byteSlice,hi,BitVec.ofNat_add,BitVec.add_assoc,Nat.add_assoc] using hbyte

/-- Every checked sized symbol gets its exact ELF bytes from the same current
text window. The file and virtual offsets follow from the checked metadata. -/
theorem symbol_loaded (b : Input) (name : List UInt8) (symtab symbol load : Nat)
    (p : Placement) (bias : Nat) (mem : DataMem)
    (hSymbol : locateSymbol b name symtab symbol load=some p)
    (hText : TextLoaded b p.textOffset p.textAddress p.textSize bias mem) :
    BytesAt mem (BitVec.ofNat 64 (bias+p.virtualAddress)) (b.slice p.fileOffset p.size) := by
  obtain ⟨_,_,hFile,_,hLower,hUpper,hOffset,_,_,_,_,_⟩ :=
    locateSymbol_bounds b name symtab symbol load p hSymbol
  intro i hi
  have hit : i < p.size := by simpa [Input.slice,byteSlice] using hi
  have hin : p.virtualAddress-p.textAddress+i < p.textSize := by omega
  have hbyte := hText (p.virtualAddress-p.textAddress+i) hin
  have hRead : p.textOffset+(p.virtualAddress-p.textAddress+i) < b.size := by omega
  have hAddress : bias+p.textAddress+(p.virtualAddress-p.textAddress+i)=bias+p.virtualAddress+i := by omega
  rw [hAddress] at hbyte
  simpa [Input.read,hRead,Input.slice,byteSlice,hit,BitVec.ofNat_add,BitVec.add_assoc,Nat.add_assoc,hOffset] using hbyte

/-- A checked symbol supplies every bounded instruction prefix directly
from the current text image and the same full ELF input. -/
theorem symbol_prefix_loaded (b : Input) (name : List UInt8) (symtab symbol load : Nat)
    (p : Placement) (bias count : Nat) (mem : DataMem)
    (hSymbol : locateSymbol b name symtab symbol load=some p)
    (hText : TextLoaded b p.textOffset p.textAddress p.textSize bias mem) (hCount : count ≤ p.size) :
    BytesAt mem (BitVec.ofNat 64 (bias+p.virtualAddress)) (b.slice p.fileOffset count) := by
  have hc := symbol_loaded b name symtab symbol load p bias mem hSymbol hText
  intro i hi
  have hit : i < count := by simpa [Input.slice,byteSlice] using hi
  have hfull : i < p.size := by omega
  have hbyte := hc i (by simpa [Input.slice,byteSlice] using hfull)
  simpa [Input.slice,byteSlice,hit,hfull] using hbyte

/-- Successful bounded symbol placement has an inhabited current code image.
This supplies the code portion of the later constructor loading obligation. -/
theorem symbol_loads (b : Input) (name : List UInt8) (symtab symbol load : Nat)
    (p : Placement) (bias : Nat) (env : DataMem)
    (hSymbol : locateSymbol b name symtab symbol load=some p) :
    ∃ mem, TextLoaded b p.textOffset p.textAddress p.textSize bias mem ∧
      BytesAt mem (BitVec.ofNat 64 (bias+p.virtualAddress)) (b.slice p.fileOffset p.size) := by
  have hb := locateSymbol_bounds b name symtab symbol load p hSymbol
  have hText := textMemory_loaded b p.textOffset p.textAddress p.textSize bias env hb.2.2.2.1
    (headerOK_size b hb.1).2
  exact ⟨textMemory b p.textOffset p.textAddress p.textSize bias env,hText,
    symbol_loaded b name symtab symbol load p bias _ hSymbol hText⟩

end Mochi.Machine.Mmap.Elf
