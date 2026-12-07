import Mochi.Git.Proof.Resolve
import Mochi.Git.Proof.Export
import Mochi.Git.Proof.FastMaps

/-!
# The git ↔ Mochi lens: PutGet

The theorems about `Import.lean`'s definitions:

* `resolve_sound`: with a `Verified` store, a resolved tree encodes back to
  the hash it came from, its objects are exactly the store's bytes, and its
  directories are in git's order.
* `exportDir_toSnap`: the Mochi tree of a sorted node reads back, through
  `Tree.run … |>.live`, as the same node.
* `exportFast_eq`: the hash-map export that runs equals the export through
  the tree semantics.
* `put_get`, `put_get_commit`: PutGet. Exporting an imported tree gives
  git's root tree hash and only objects that are byte for byte in git's
  store.

Evidence before the proofs: `tools/mogi_repos.py` (`mogi import --check` on
real repositories).
-/

namespace Mochi.Git
open Tree

/-- Step 1's theorem: what `resolve` returns encodes to the hash it was
given, its objects are exactly bytes in the store, and its directories are
in git's order. -/
theorem resolve_sound {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {k : Nat} {h : Bytes} {es : List (String × Node)} (hr : resolve H fetch k h = .ok es) :
    (encodeNode H (.dir es)).1 = h ∧ (∀ p ∈ (encodeNode H (.dir es)).2, fetch p.1 = some p.2) ∧
    (Node.dir es).Sorted := by
  obtain ⟨h1, h2, h3, -⟩ := resolve_all hv k h es hr
  exact ⟨h1, h2, h3⟩

theorem exportFast_eq (s : Snap) (k : Nat) (p : Tree.Parent) : exportFast s k p = exportDir s k p := by
  have hc : (fun q => (childMap (liveMap s.ops) (dedup ∅ (s.ops.map Op.inode)))[q]?.getD []) =
      childrenIn s.tree (support s.ops) := by
    funext q
    rw [childMap_get]
    have : (fun f => (liveMap s.ops)[f]?) = s.tree := funext (liveMap_get s.ops)
    rw [this, dedup_eq]
    have : ∀ l : List Nat, l.filter (fun _ => true) = l := fun l => List.filter_eq_self.2 (by simp)
    simp [support, this]
  have hk : (fun f => (kindMap s.ops)[f]?) = kindOf s.ops := funext (kindMap_get s.ops)
  have hd : (fun f => (dataMap s.data)[f]?) = fun f => List.lookup f s.data :=
    funext (dataMap_get s.data)
  simp only [exportFast, exportDir]
  rw [hc, hk, hd]

/-- Step 2's theorem: a sorted directory read back from its Mochi tree is
itself. -/
theorem exportDir_toSnap {base k : Nat} {es : List (String × Node)}
    (hs : (Node.dir es).Sorted) (hd : (Node.dir es).depthLt k) :
    exportDir (toSnap base es) k .root = some es := by
  let R := opsEntries .root [] base es
  have hnd : (R.1.map Op.id).Nodup := by rw [opsEntries_ids]; exact List.nodup_range' ..
  have hmk : AllMk R.1 := fun x hx => by
    obtain ⟨q, n, kd, h, _⟩ := opsEntries_parents _ _ _ es x hx; exact ⟨q, n, kd, h⟩
  have hD : (R.2.1.map (·.1)).Nodup := (opsEntries_data _ _ _ es).nodup hnd
  have hch : childrenIn (toSnap base es).tree (support (toSnap base es).ops) =
      fun q => R.1.filterMap (sel q) := funext (childrenIn_eq hnd hmk)
  simp only [exportDir]
  rw [hch]
  exact export_of_match _ _ _ k es .root base
    (opsEntries_top _ _ _ es (by intro d hd; cases hd))
    (globEs R.1 R.2.1 hnd hD .root [] base es (by intro d hd; cases hd) (fun _ h => h) (fun _ h => h)
      (fun _ _ _ => rfl))
    hs hd

/-- PutGet: export after import gives back git's tree: the same root hash,
and every object it writes is the object git has under that hash. -/
theorem put_get {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {fuel : Nat} {h : Bytes} {s : Snap} (hi : importTree H fetch fuel h = .ok s) :
    ∃ objs, exportTree H fuel s = some (h, objs) ∧ ∀ p ∈ objs, fetch p.1 = some p.2 := by
  simp only [importTree] at hi
  cases hr : resolve H fetch fuel h with
  | error e => rw [hr] at hi; cases hi
  | ok es =>
    rw [hr] at hi; cases hi
    obtain ⟨h1, h2, h3, h4⟩ := resolve_all hv fuel h es hr
    refine ⟨(encodeNode H (.dir es)).2, ?_, h2⟩
    simp only [exportTree, exportFast_eq, exportDir_toSnap h3 h4, Option.map_some, ← h1]

/-- PutGet for a commit: the export of an imported commit's Mochi tree is
that commit's tree, and the commit itself re-encodes to its bytes. -/
theorem put_get_commit {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {fuel : Nat} {c : Bytes} {hd : Headed} {s : Snap}
    (hi : importCommit H fetch fuel c = .ok (hd, s)) :
    fetch c = some (Obj.commit hd).encode ∧
    ∃ t objs, hd.tree = some t ∧ exportTree H fuel s = some (t, objs) ∧
      ∀ p ∈ objs, fetch p.1 = some p.2 := by
  simp only [importCommit] at hi
  split at hi
  · rename_i b hb
    split at hi
    · rename_i hd' hdec
      split at hi
      · rename_i t ht
        cases hs : importTree H fetch fuel t with
        | error e => rw [hs] at hi; cases hi
        | ok s' =>
          rw [hs] at hi; cases hi
          refine ⟨by rw [encode_decode hdec]; exact hb, t, ?_⟩
          obtain ⟨objs, h1, h2⟩ := put_get hv hs
          exact ⟨objs, ht, h1, h2⟩
      · cases hi
    · cases hi
  · cases hi


#print axioms put_get
#print axioms put_get_commit

end Mochi.Git
