import Mochi.Foot.TreeQueryFast
import Mochi.Foot.SnapshotJoinMemo
import Mochi.Foot.FlatBootReuse
import Mochi.Shell.TreeQueryFlat

/-! A saved prefix observes directory flattening, not unused tree pasts.
The existing checked query reader preserves that directory and all file reads. -/
namespace Mochi.Foot.PrefixQuery
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem known_paths (R : Rd) (c : Nat) :
    flatPathsRd (TreeQueryReader.known R) c = flatPathsRd R c := by
  unfold flatPathsRd readSnap TreeQueryReader.known
  split <;> simp_all

theorem paths_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (c : Nat) :
    flatPathsRd (TreeQueryReader.reader cache R) c = flatPathsRd R c := by
  rw [TreeQueryReader.reader_eq cache hl I hR hc]
  have he := congrArg FlatSaved.files (TreeReadMap.flatSaved
    (TreePastSafe.retain (TreePastIndex.index R)) (TreeQueryReader.known R)
    (TreePastSafe.valid (TreeQueryReader.known_safe I hR)) c)
  change flatPathsRd _ c = flatPathsRd _ c at he
  exact he.trans (known_paths R c)

theorem incremental_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option FlatSaved) (c : Nat) :
    flatPathsIncremental cache (TreeQueryReader.reader cache R) old c =
      flatPathsIncremental cache R old c := by
  have hf : flatParent cache (TreeQueryReader.reader cache R) = flatParent cache R := rfl
  simp only [flatPathsIncremental,hf,paths_eq hl I hR cache hc]

def build (cache : KeyCache) (R : Rd) (old : Option FlatBootReuse.SavedRows) (c : Nat) :
    FlatBootReuse.SavedRows :=
  let saved := old.map FlatBootReuse.saved
  let files := flatPathsIncremental cache (TreeQueryFast.reader cache R) saved c
  let tab := buildFlatDeltaFiles cache (SnapshotJoinMemo.reader cache R) (saved.map FlatSaved.tab) c (files.map Prod.fst)
  (c,flatSavedRows ⟨c,files,tab.m⟩)

theorem build_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old c) :
    build cache R old c = FlatBootReuse.build cache R old c := by
  simp only [build,FlatBootReuse.build,buildFlatSavedDeltaKeys,
    snapshotKeysReader_eq hl I hR cache hc,SnapshotJoinMemo.reader_eq cache hl I hR hc,
    TreeQueryFast.reader_eq,incremental_eq hl I hR cache hc,buildFlatSavedDelta]

#print axioms known_paths
#print axioms paths_eq
#print axioms incremental_eq
#print axioms build_eq
end Mochi.Foot.PrefixQuery
