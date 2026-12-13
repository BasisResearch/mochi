import MochiMread.Bytes
import MochiMmap.Fetch
import MochiMmap.Rules

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
open Mochi.Machine.Mmap.Encoding

theorem read_word_fetch_load {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readWordBytes) :
    fetch mem base=some ⟨4,regular .W64 (.mov (reg .rax .W64)
      (.mem {base := some (.reg .rdi),idx := some ⟨.rsi,.W8⟩,disp := .int64 0}))⟩ := by
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetch_of_loaded_at code 0 (by decide) (by rfl)

theorem read_word_fetch_return {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readWordBytes) :
    fetch mem (base+4)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetch_of_loaded_at code 4 (by decide) (by rfl)

/-- The actual five-byte helper loads its little-endian word and returns to its caller. -/
theorem read_word_returns (d : MachineData) (base stop : Int64) (value : Int)
    (code : BytesAt d.dmem base.toBitVec readWordBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (readable : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec) 8=some value)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (UInt64.ofBitVec (BitVec.ofInt 64 value))) 2 ⟨d,base⟩ := by
  refine returns_step outside.1 (read_word_fetch_load base code) ?_
  simp_mmap
  simp [readable,Effects.All]
  refine returns_step outside.2 (read_word_fetch_return base code) ?_
  simp_mmap
  simp [returnWord,Effects.All,returns,U8Result]

end Mochi.Machine.Mread
