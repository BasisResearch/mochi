import Mochi.Impl.Proof.BuiltSnap
import Mochi.Impl.Fast.DiffSame
import Mochi.Impl.Fast.Proof.DiffEq

/-!
# A file the snapshot leaves alone

`snapshot` says nothing at all about a kept file whose view lines are already
the workspace's text: the diff of a document against itself is empty
(`diffLines_same`), and the change's ops at that file's key are exactly that
diff (`SnapshotMain.flatMap_single` over the phases' `L`), so the key gets no
op. `snapshotU_untouched` is that fact for a landing on a conflicted base: the
file `P` answered for with the side the workspace holds is left exactly as the
base has it -- conflict, sides and all.
-/

namespace Mochi.Impl

open Mochi.Tree Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapList Mochi.Impl.SnapTree
  Mochi.Impl.SnapBuild Mochi.Impl.SnapMain

/-- **Diffing a document against its own text gives no ops** (`diffLinesF_same`
through `diffLinesF_eq'`). -/
theorem diffLines_same (base : List Nat) (old : List (Lines.OpId × Bytes)) (new : List Bytes)
    (next : Nat) (h : old.map (·.2) = new) : diffLines base old new next = ([], [], next) := by
  obtain ⟨h1, h2, h3⟩ := Fast.DiffProof.diffLinesF_eq' base old new next
  rw [Fast.diffLinesF_same old new next h] at h1 h2 h3
  have h1' : (diffLines base old new next).1.map (fun o => (o.id, o.raw)) = [] := by
    simpa using h1.symm
  have e1 : (diffLines base old new next).1 = [] := List.map_eq_nil_iff.1 h1'
  have e2 : (diffLines base old new next).2.1 = [] := by simpa using h2.symm
  have e3 : (diffLines base old new next).2.2 = next := h3.symm
  calc diffLines base old new next
      = ((diffLines base old new next).1, (diffLines base old new next).2.1,
          (diffLines base old new next).2.2) := rfl
    _ = ([], [], next) := by rw [e1, e2, e3]

/-- **A kept file already holding the workspace's text gets no op.** -/
theorem snapshot_silent {v : View} {next : Nat} (hv : v.OK next) {W : Workspace} (hW : W.WF)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String))
    {f : Tree.Inode} {p : List String} {ls : List (Nat × Bytes)} {bytes : Bytes}
    (hk : (f, p, true, some ls) ∈ sKept v W) (hw : W.lookup p = some bytes)
    (heq : ls.map (·.2) = splitLines bytes) :
    ((snapshot v W cid deps info next rd).change).opsAt (fileKey f) = [] := by
  have hd : DiffCorrect := @diffLines_correct
  obtain ⟨R, MX, L2, Lk, hB, hR, hP2, hM, hP3⟩ := phases hd hv hW
  have hT : TreeOps v next W R MX :=
    ⟨fun q hq => (hB.tn_ids q hq).1, hB.tn_nodup, hB.tn_past, hB.tn_saw, hR, hP2.shape, hM⟩
  have hL := L_nodup hv hT hP2 hP3
  -- our kept entry contributes a line-diff entry to `Lk`
  have hhas : hasL W (f, p, true, some ls) = true := by
    simp [hasL, hw]
  have hmem : f ∈ Lk.map (·.1) := by
    rw [hP3.lmap]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hk, hhas⟩)
  obtain ⟨e, he, hef⟩ := List.mem_map.1 hmem
  subst hef
  -- that entry's old lines are `ls` and its new lines the workspace's
  obtain ⟨k, hk', hke, hkl, b2, hb2, hnew⟩ := hP3.lent e he
  have hkf : k = (e.1, p, true, some ls) :=
    nodup_map_inj sKept_keys_nodup hk' hk hke.symm
  rw [hkf] at hkl hb2
  have hold : e.2.2.1 = ls := by injection hkl with hkl; exact hkl.symm
  have hb : b2 = bytes := by
    have h2 : W.lookup p = some b2 := hb2
    rw [hw] at h2
    injection h2 with h2
    exact h2.symm
  have hD : (D v e).1 = [] := by
    unfold D
    rw [hold, hnew, hb, diffLines_same _ _ _ _ heq]
  -- the ops at the key are exactly that entry's diff
  have hc : (snapshot v W cid deps info next rd).change =
      ⟨cid, deps, (sB3 v W next).edits, readKeys (sTops v) rd, info⟩ := by
    show (snapshot v W cid deps info next rd).change = _
    rw [snapshot_eq]
  have hmem' : e ∈ L2 ++ Lk := List.mem_append_right _ he
  have hlines : (((snapshot v W cid deps info next rd).change).opsAt (fileKey e.1) : List Lines.Op) =
      (L2 ++ Lk).flatMap (fun e' => if fileKey e'.1 = fileKey e.1 then (D v e').1 else []) := by
    rw [hc]; exact hB.lines "f" [toString e.1]
  show (((snapshot v W cid deps info next rd).change).opsAt (fileKey e.1) : List Lines.Op) = []
  rw [hlines, flatMap_single (fun e' => (D v e').1) hL hmem', hD]
  exact rfl

/-- **A landing leaves a file it answered for with the base's own side exactly
as the base has it**: the change says nothing at that file's key, so its lines
-- conflict, sides and all -- are the base's. -/
theorem snapshotU_untouched {P : Path → Option RC} {v : View} {next : Nat}
    (hv : (v.patch P).OK next) {W : Workspace} (hW : W.WF) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (rd : List (List String)) {f : Tree.Inode} {p : List String}
    {ls : List (Nat × Bytes)} {bytes : Bytes}
    (hk : (f, p, true, some ls) ∈ sKept (v.patch P) W) (hw : W.lookup p = some bytes)
    (heq : ls.map (·.2) = splitLines bytes) :
    ((snapshotU P v W cid deps info next rd).change).opsAt (fileKey f) = [] :=
  snapshot_silent hv hW cid deps info rd hk hw heq

/-- **The base's lines of a file left alone are the base's after the landing
too**: the change says nothing at that key, so applying it leaves whatever the
base has there -- a conflict and all its sides -- exactly as it was. This is
what `mochi conflicts` keeps reporting, byte for byte. -/
theorem snapshotU_lines_eq {P : Path → Option RC} {v : View} {next : Nat}
    (hv : (v.patch P).OK next) {W : Workspace} (hW : W.WF) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (rd : List (List String)) {f : Tree.Inode} {p : List String}
    {ls : List (Nat × Bytes)} {bytes : Bytes}
    (hk : (f, p, true, some ls) ∈ sKept (v.patch P) W) (hw : W.lookup p = some bytes)
    (heq : ls.map (·.2) = splitLines bytes) :
    ((v.apply (snapshotU P v W cid deps info next rd)).get (fileKey f)).asLines =
      (v.get (fileKey f)).asLines := by
  show (RC.apply (fileKey f)
    ((snapshotU P v W cid deps info next rd).change.opsAt (fileKey f)) (v.get (fileKey f))).asLines = _
  rw [snapshotU_untouched hv hW cid deps info rd hk hw heq]
  rfl

end Mochi.Impl
