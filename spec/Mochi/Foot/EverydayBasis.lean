import Mochi.Foot.BasisPacket
import Mochi.Foot.SnapshotJoinMemo
import Mochi.Foot.SnapshotRootMemo
import Mochi.Foot.LandTextCache
import Mochi.Foot.BasisTree

/-! Historical workspace creation also asks the status route for its basis.
Share that snapshot's exact roots, file graphs and bounded text answers inside
the existing child; keep the original complete packet and cache policy. -/
namespace Mochi.Foot.EverydayBasis
open Mochi Mochi.Impl Mochi.Impl.Fast

@[noinline] def reader (_boot : Option Nat) (tab : Option TabI) (cache : KeyCache) (R : Rd) (n : Nat) : Rd :=
  SnapshotRootMemo.snapshot (LandTextCache.reader tab (SnapshotJoinMemo.reader cache R)) n

theorem reader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (boot : Option Nat) (tab : Option TabI) (cache : KeyCache) (hc : cache.Valid R) (n : Nat) :
    reader boot tab cache R n = BasisPacket.basisReaderAt boot cache R n := by
  simp only [reader,SnapshotRootMemo.snapshot_eq,LandTextCache.reader_eq,
    SnapshotJoinMemo.reader_eq cache hl I hR hc,BasisPacket.basisReaderAt_eq hl I hR boot cache hc]

@[noinline] def produce (base : WorkspaceB) (saved : Option FlatBootReuse.SavedRows)
    (tab : Option TabI) (boot : Option Nat) (cache : KeyCache) (R : Rd) (n : Nat) (u : Unit) : ByteArray :=
  BasisPacket.produceRefs base saved tab
    (SnapshotRootMemo.snapshot (LandTextCache.reader tab (BasisTree.readerAt cache R n)) n) n u

theorem produce_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (base : WorkspaceB) (saved : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (boot : Option Nat) (cache : KeyCache) (hc : cache.Valid R) (n : Nat) (u : Unit) :
    produce base saved tab boot cache R n u =
      BasisPacket.produceRefs base saved tab (BasisPacket.basisReaderAt boot cache R n) n u := by
  simp only [produce,SnapshotRootMemo.snapshot_eq,LandTextCache.reader_eq,BasisTree.readerAt_eq,
    BasisPacket.basisReaderAt_eq hl I hR boot cache hc,BasisPacket.produceRefs,
    BasisTree.saved_eq hl I hR cache hc]

#print axioms reader_eq
#print axioms produce_eq
end Mochi.Foot.EverydayBasis
