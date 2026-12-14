import MochiMread.ErrorDamagedProjection
import MochiMmap.ElfText

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Elf Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- A loaded bounded read-only ELF window supplies its exact quoted bytes. -/
theorem error_readonly_loaded (image : Input) (offset address count bias : Nat) (mem : DataMem)
    (loaded : TextLoaded image offset address count bias mem) (bounded : offset+count≤image.size) :
    BytesAt mem (BitVec.ofNat 64 (bias+address)) (image.slice offset count) := by
  intro i member
  have small : i<count := by simpa only [Input.slice,byteSlice,List.length_map,List.length_range] using member
  have fileBound : offset+i<image.size := by omega
  have byte := loaded i small
  simpa only [Input.read,fileBound,↓reduceIte,Input.slice,byteSlice,
    List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,
    small,↓reduceIte,Option.map_some,Option.getD_some,BitVec.ofNat_add,BitVec.add_assoc,Nat.add_assoc] using byte

/-- The checked read-only file range has a concrete finite RAM image. -/
theorem error_readonly_loads (image : Input) (offset address count bias : Nat) (env : DataMem)
    (bounded : offset+count≤image.size) (limit : image.size≤2^64) :
    ∃ mem, TextLoaded image offset address count bias mem ∧
      BytesAt mem (BitVec.ofNat 64 (bias+address)) (image.slice offset count) := by
  have loaded := textMemory_loaded image offset address count bias env bounded limit
  exact ⟨textMemory image offset address count bias env,loaded,
    error_readonly_loaded image offset address count bias _ loaded bounded⟩

end Mochi.Machine.Mread
