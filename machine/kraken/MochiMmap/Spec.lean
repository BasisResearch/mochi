import Mochi.Disk.Mmap

namespace Mochi.Machine.Mmap

theorem u8_body (m : Mochi.Disk.Mmap) (i : Nat) :
    m.u8 i = m.model[i]?.getD 0 := rfl

end Mochi.Machine.Mmap
