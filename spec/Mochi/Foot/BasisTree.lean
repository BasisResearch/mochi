import Mochi.Foot.PrefixQuery
import Mochi.Foot.BasisPacket
import Mochi.Foot.SnapshotRootMemo
import Mochi.Foot.SnapshotDense

/-! The status basis observes the directory and line values, so it does not
need complete tree predecessor records. Reuse the proved directory query and
the shared line snapshots, preserving arbitrary saved rows and flat tables. -/
namespace Mochi.Foot.BasisTree
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge.HeadTree

theorem snap_keeps {g : Tree.Op → Tree.Op} {R : Rd} (V : TreeReadMap.Valid g R) (n : Nat) :
    Keeps (readSnap R n treePath).treeOps.toList g := by
  unfold readSnap
  split
  · exact V.2 n
  · exact ⟨V.1.id,V.1.raw,by intros a ha; cases ha⟩

theorem basisAt_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R) (n : Nat) :
    basisAt (TreeReadMap.reader g R) n = basisAt R n := by
  unfold basisAt
  change (if R.headIs == some n then _ else _) = _
  split
  · exact TreeReadMap.viewFiles g R R.head V.1
  · unfold basisRd
    rw [TreeReadMap.readSnap_map]
    exact TreeReadMap.viewFiles g R (readSnap R n) (snap_keeps V n)

theorem basisTab_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R) (tab : Option TabI) (n : Nat) :
    basisTab tab (TreeReadMap.reader g R) n = basisTab tab R n := by
  cases tab with
  | none => exact basisAt_map g R V n
  | some t =>
    unfold basisTab
    by_cases hc : (t.c == n) = true
    · simp only [hc,ite_true]
      have hget : (if (TreeReadMap.reader g R).headIs == some n then (TreeReadMap.reader g R).head
          else readSnap (TreeReadMap.reader g R) n) = TreeReadMap.get g (if R.headIs == some n then R.head else readSnap R n) := by
        change (if R.headIs == some n then _ else _) = _
        split
        · rfl
        · exact TreeReadMap.readSnap_map g R n
      have K : Keeps (((if R.headIs == some n then R.head else readSnap R n) treePath).treeOps.toList) g := by
        split
        · exact V.1
        · exact snap_keeps V n
      rw [hget]
      simp only [TreeReadMap.get_treeOps,flatten_map K,liveFiles_map K.id K.raw,
        TreeReadMap.get_fileKey,TreeReadMap.fileLines]
      rfl
    · simp only [hc,Bool.false_eq_true,ite_false]
      exact basisAt_map g R V n

theorem saved_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R) (saved tab n) :
    SavedBasis.basis saved tab (TreeReadMap.reader g R) n = SavedBasis.basis saved tab R n := by
  cases saved with
  | none => exact basisTab_map g R V tab n
  | some x =>
    rcases x with ⟨c,rows⟩
    unfold SavedBasis.basis
    rw [basisTab_map g R V tab n]
    rfl

theorem snap_known (R : Rd) (n : Nat) : readSnap (TreeQueryReader.known R) n = readSnap R n := by
  funext p
  unfold readSnap TreeQueryReader.known
  split <;> simp_all

theorem saved_known (R : Rd) (saved tab n) :
    SavedBasis.basis saved tab (TreeQueryReader.known R) n = SavedBasis.basis saved tab R n := by
  have hb : basisTab tab (TreeQueryReader.known R) n = basisTab tab R n := by
    unfold basisTab basisAt basisRd
    simp only [snap_known]
    rfl
  cases saved with
  | none => exact hb
  | some x =>
    rcases x with ⟨c,rows⟩
    unfold SavedBasis.basis
    rw [hb]
    rfl

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := TreeQueryFast.reader cache R
  let L := SnapshotJoinMemo.reader cache R
  {Q with snap := fun i p => match p with
    | [] => Q.snap i []
    | k::ks => if R.main.contains i then L.snap i (k::ks) else FRC.empty (k::ks)}

@[noinline] def readerAt (cache : KeyCache) (R : Rd) (n : Nat) : Rd :=
  let Q := reader cache R
  let schedule := SnapshotDense.schedule cache R n
  {Q with snap := fun i p => if i == n && R.main.contains i then match p with
    | [] => Q.snap i []
    | k::ks => FRC.lines (SnapshotDense.run cache R n schedule (k::ks)).value
    else Q.snap i p}

theorem readerAt_eq (cache : KeyCache) (R : Rd) (n : Nat) :
    readerAt cache R n = reader cache R := by
  have hs : (fun i p => if i == n && R.main.contains i then match p with
      | [] => (reader cache R).snap i []
      | k::ks => FRC.lines (SnapshotDense.run cache R n (SnapshotDense.schedule cache R n) (k::ks)).value
      else (reader cache R).snap i p) = (reader cache R).snap := by
    funext i p
    split
    · next h =>
      have hh : i = n ∧ R.main.contains i = true := by simpa using h
      have hi := hh.1
      have hm := hh.2
      cases p with
      | nil => rfl
      | cons k ks =>
        subst i
        simp only [SnapshotDense.run_schedule_eq,reader,SnapshotJoinMemo.reader,hm,ite_true]
    · rfl
  unfold readerAt
  dsimp only
  rw [hs]

theorem reader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : reader cache R = TreeQueryFast.reader cache R := by
  have hs : (fun i p => match p with
      | [] => (TreeQueryFast.reader cache R).snap i []
      | k::ks => if R.main.contains i then (SnapshotJoinMemo.reader cache R).snap i (k::ks) else FRC.empty (k::ks)) =
      (TreeQueryFast.reader cache R).snap := by
    funext i p
    cases p with
    | nil => rfl
    | cons k ks =>
      simp only [SnapshotJoinMemo.reader_eq cache hl I hR hc,TreeQueryFast.reader_eq,
        TreeQueryReader.reader_eq cache hl I hR hc,TreeReadMap.reader,TreeReadMap.get,TreeQueryReader.known]
  unfold reader
  dsimp only
  rw [hs]

theorem saved_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (saved tab n) :
    SavedBasis.basis saved tab (reader cache R) n = SavedBasis.basis saved tab R n := by
  rw [reader_eq hl I hR cache hc,TreeQueryFast.reader_eq,TreeQueryReader.reader_eq cache hl I hR hc]
  rw [saved_map _ _ (TreePastSafe.valid (TreeQueryReader.known_safe I hR)),saved_known]

#print axioms snap_keeps
#print axioms readerAt_eq
#print axioms basisAt_map
#print axioms basisTab_map
#print axioms saved_map
#print axioms snap_known
#print axioms saved_known
#print axioms reader_eq
#print axioms saved_eq
end Mochi.Foot.BasisTree
