module

public import MochiMmap.U8Proof

@[expose] public section
namespace Mochi.Machine.Mmap

theorem u8_odd_returns (d : MachineData) (stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8)
    (hc : BytesAt d.dmem 0 u8Bytes) (hs : Outside stop)
    (hm : MapMemory d.dmem d.regs.rdi map payload size byte)
    (hodd : (d.regs.rsi.toBitVec.take 32 &&& 1#32) = 1#32)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (if (d.regs.rsi.toBitVec >>> 1).toNat < size.toNat then
      (byte (d.regs.rsi.toBitVec >>> 1)).toUInt64 else 0)) 28 ⟨d, 0⟩ := by
  have hsAt : OutsideAt 0 stop := by
    intro pc hp
    simpa using hs pc hp
  simpa using u8_odd_returns_at d 0 stop map payload size byte hc hsAt hm hodd hret

end Mochi.Machine.Mmap
