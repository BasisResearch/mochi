import MochiMmap.HeaderSnapshot
import MochiMmap.MapHeaderBulk
import MochiMmap.MapHeaderSmall
import MochiMmap.MapHeaderTiny

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The fetched bulk path saves the represented file bytes and retains all
resources needed by close, using readable file bytes and writable header RAM. -/
theorem header_qwords_copy_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (byte : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 57 →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderBulkBytes large))
    (hCodeOwned : ∀ i, i < 57 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hSourceOwned : ∀ i, i < d.regs.r12.toNat → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off < 57 → pc+.ofNat off ≠ stop)
    (hlo : 8 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 16)
    (hread : ∀ i, i < d.regs.r12.toNat → Mem.loadInt d.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 =
      some ((byte i).toNat : Int))
    (hstorage : ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt d.dmem ((d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 offset) width = some word)
    (cont : ∀ e : MachineData, HeaderCopyResult owned d byte e →
      runsWith execute stop post fuel ⟨e,mapHeaderBulkTarget large pc⟩) :
    runsWith execute stop post (fuel+15) ⟨d,pc⟩ := by
  let n := d.regs.r12.toNat
  let header := d.regs.r13.toBitVec+16#64
  let first := headerWindow byte 0 8
  let last := headerWindow byte (n-8) 8
  have hfirst : first.length=8 := header_window_length byte 0 8
  have hlast : last.length=8 := header_window_length byte (n-8) 8
  have hReadFirst : Mem.loadInt d.dmem d.regs.rax.toBitVec 8 = some (Int.ofBytes first) := by
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using header_window_load d.dmem d.regs.rax.toBitVec n 0 8 byte hread (by omega)
  have hReadLast : Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.r12.toBitVec-8#64) 8 = some (Int.ofBytes last) := by
    rw [header_source_suffix_address d.regs.rax.toBitVec d.regs.r12 8 hlo]
    exact header_window_load d.dmem d.regs.rax.toBitVec n (n-8) 8 byte hread (by omega)
  obtain ⟨oldFirst,hWriteFirst⟩ := hstorage 0 8 (by decide)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hWriteFirst
  obtain ⟨oldLast,hWriteLast⟩ := hstorage (n-8) 8 (by omega)
  have hLastAddress : d.regs.r13.toBitVec+d.regs.r12.toBitVec+8#64 = header+BitVec.ofNat 64 (n-8) :=
    header_suffix_address d.regs.r13.toBitVec d.regs.r12 8 hlo (by decide)
  refine map_header_bulk_loaded execute owned large fsBase d pc stop first last oldLast oldFirst fuel post
    hcode hc hCodeOwned (fun i hi => hSourceOwned i (by omega)) hseparate hs hlo hhi hfirst hlast
    hReadLast hReadFirst ?_ hWriteFirst ?_
  · simpa only [hLastAddress] using hWriteLast
  · intro e hregs hmem hvec
    refine cont e ⟨?_,?_,?_,?_,?_,?_,hvec,?_,?_⟩
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · rw [hmem]
      exact map_header_qword_memory_frame owned d.dmem header n first last hlo hhi hseparate
    · rw [hmem]
      apply map_header_qword_memory_bytes d.dmem header n first last byte hlo hhi hfirst hlast
      · intro i hi
        simpa only [Nat.zero_add] using header_window_get byte 0 8 i hi
      · exact fun i hi => header_window_get byte (n-8) 8 i hi

/-- The six fetched four-byte-copy instructions save each represented byte
of a four-through-seven-byte header, including the overlapping middle bytes. -/
theorem header_dwords_copy_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (byte : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 24 →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderSmallBytes large))
    (hCodeOwned : ∀ i, i < 24 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hSourceOwned : ∀ i, i < d.regs.r12.toNat → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off < 24 → pc+.ofNat off ≠ stop)
    (hlo : 4 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 7)
    (hread : ∀ i, i < d.regs.r12.toNat → Mem.loadInt d.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 =
      some ((byte i).toNat : Int))
    (hstorage : ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt d.dmem ((d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 offset) width = some word)
    (cont : ∀ e : MachineData, HeaderCopyResult owned d byte e →
      runsWith execute stop post fuel ⟨e,mapHeaderSmallTarget large pc⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  let n := d.regs.r12.toNat
  let header := d.regs.r13.toBitVec+16#64
  let first := headerWindow byte 0 4
  let last := headerWindow byte (n-4) 4
  have hfirst : first.length=4 := header_window_length byte 0 4
  have hlast : last.length=4 := header_window_length byte (n-4) 4
  have hReadFirst : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some (Int.ofBytes first) := by
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using
      header_window_load d.dmem d.regs.rax.toBitVec n 0 4 byte hread (by omega)
  have hReadLast : Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.r12.toBitVec-4#64) 4 = some (Int.ofBytes last) := by
    rw [header_source_suffix_address d.regs.rax.toBitVec d.regs.r12 4 hlo]
    exact header_window_load d.dmem d.regs.rax.toBitVec n (n-4) 4 byte hread (by omega)
  obtain ⟨oldFirst,hWriteFirst⟩ := hstorage 0 4 (by decide)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hWriteFirst
  obtain ⟨oldLast,hWriteLast⟩ := hstorage (n-4) 4 (by omega)
  have hLastAddress : d.regs.r13.toBitVec+d.regs.r12.toBitVec+12#64 = header+BitVec.ofNat 64 (n-4) :=
    header_suffix_address d.regs.r13.toBitVec d.regs.r12 4 hlo (by decide)
  refine map_header_small_loaded execute owned large fsBase d pc stop
    (Int.ofBytes first) (Int.ofBytes last) oldFirst oldLast fuel post hcode hc hCodeOwned ?_
    hseparate hs hlo hhi hReadFirst hReadLast hWriteFirst ?_ ?_
  · intro i hi
    rw [header_source_suffix_address d.regs.rax.toBitVec d.regs.r12 4 hlo,BitVec.add_assoc,←BitVec.ofNat_add]
    exact hSourceOwned (n-4+i) (by omega)
  · simpa only [hLastAddress] using hWriteLast
  · intro e hregs hmem hvec _ hframe
    have hmem' : e.dmem=mapHeaderDwordMemory d.dmem header n first last := by
      simpa only [hLastAddress,mapHeaderDwordMemory] using hmem
    refine cont e ⟨?_,?_,?_,?_,?_,?_,hvec,hframe,?_⟩
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · rw [hmem']
      apply map_header_dword_memory_bytes d.dmem header n first last byte hlo hhi hfirst hlast
      · intro i hi
        simpa only [Nat.zero_add] using header_window_get byte 0 4 i hi
      · exact fun i hi => header_window_get byte (n-4) 4 i hi

/-- The tiny path saves exactly its represented file bytes. The one-byte
case supplies no assumption about reading a nonexistent final halfword. -/
theorem header_tiny_copy_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (byte : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 37 →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchH fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderTinyBytes large))
    (hCodeOwned : ∀ i, i < 37 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hSourceOwned : ∀ i, i < d.regs.r12.toNat → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off < 37 → pc+.ofNat off ≠ stop)
    (hlo : 1 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 3)
    (hread : ∀ i, i < d.regs.r12.toNat → Mem.loadInt d.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 =
      some ((byte i).toNat : Int))
    (hstorage : ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt d.dmem ((d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 offset) width = some word)
    (cont : ∀ e : MachineData, HeaderCopyResult owned d byte e →
      runsWith execute stop post fuel ⟨e,mapHeaderTinyTarget large pc⟩) :
    runsWith execute stop post (fuel+8) ⟨d,pc⟩ := by
  let n := d.regs.r12.toNat
  let header := d.regs.r13.toBitVec+16#64
  let last := headerWindow byte (n-2) 2
  have hlast : last.length=2 := header_window_length byte (n-2) 2
  have hReadFirst : Mem.loadInt d.dmem d.regs.rax.toBitVec 1 = some ((byte 0).toNat : Int) := by
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using hread 0 hlo
  have hReadLast (hn1 : n ≠ 1) : Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+d.regs.r12.toBitVec-2#64) 2 = some (Int.ofBytes last) := by
    rw [header_source_suffix_address d.regs.rax.toBitVec d.regs.r12 2 (by omega)]
    exact header_window_load d.dmem d.regs.rax.toBitVec n (n-2) 2 byte hread (by omega)
  obtain ⟨oldFirst,hWriteFirst⟩ := hstorage 0 1 (by decide)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hWriteFirst
  have hLastAddress (hn1 : n ≠ 1) : d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64 =
      header+BitVec.ofNat 64 (n-2) :=
    header_suffix_address d.regs.r13.toBitVec d.regs.r12 2 (by omega) (by decide)
  obtain ⟨oldLast,hWriteLast⟩ : ∃ oldLast : Int, n ≠ 1 → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64) 2 = some oldLast := by
    by_cases hn1 : n=1
    · exact ⟨0,fun hn => False.elim (hn hn1)⟩
    · obtain ⟨oldLast,hslot⟩ := hstorage (n-2) 2 (by omega)
      exact ⟨oldLast,fun _ => by simpa only [hLastAddress hn1] using hslot⟩
  refine map_header_tiny_loaded execute owned large fsBase d pc stop
    ((byte 0).toNat : Int) (Int.ofBytes last) oldFirst oldLast fuel post hcode hc hCodeOwned ?_
    hseparate hs hlo hhi hReadFirst hReadLast hWriteFirst hWriteLast ?_
  · intro hn1 i hi
    rw [header_source_suffix_address d.regs.rax.toBitVec d.regs.r12 2 (by omega),BitVec.add_assoc,←BitVec.ofNat_add]
    exact hSourceOwned (n-2+i) (by omega)
  · intro e hregs hmem hvec hframe
    have hmem' : e.dmem=mapHeaderTinyMemory d.dmem header n (byte 0) last := by
      change e.dmem=(let copiedFirst := Mem.storeInt d.dmem header 1 (BitVec.ofInt 8 ((byte 0).toNat : Int)).toInt
                     if n=1 then copiedFirst else Mem.storeInt copiedFirst
                       (d.regs.r13.toBitVec+d.regs.r12.toBitVec+14#64) 2 (BitVec.ofInt 16 (Int.ofBytes last)).toInt) at hmem
      by_cases hn1 : n=1
      · simpa only [mapHeaderTinyMemory,hn1,↓reduceIte] using hmem
      · simpa only [mapHeaderTinyMemory,hn1,↓reduceIte,hLastAddress hn1] using hmem
    refine cont e ⟨?_,?_,?_,?_,?_,?_,hvec,hframe,?_⟩
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · simp only [hregs,mapHeaderBulkRegs]
    · rw [hmem']
      apply map_header_tiny_memory_bytes d.dmem header n (byte 0) last byte hlo hhi hlast rfl
      exact fun _ i hi => header_window_get byte (n-2) 2 i hi

end Mochi.Machine.Mmap
