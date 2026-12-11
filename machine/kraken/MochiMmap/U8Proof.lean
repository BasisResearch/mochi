module

public import MochiMmap.U8At

@[expose] public section
namespace Mochi.Machine.Mmap

theorem u8_even_returns (d : MachineData) (stop : Int64)
    (hc : BytesAt d.dmem 0 u8Bytes) (hs : Outside stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7) 1 = some 254)
    (heven : (d.regs.rsi.toBitVec.take 32 &&& 1) = 0)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d 0) 28 ⟨d, 0⟩ := by
  have hsAt : OutsideAt 0 stop := by
    intro pc hp
    simpa using hs pc hp
  simpa using u8_even_returns_at d 0 stop hc hsAt htag heven hret

end Mochi.Machine.Mmap
