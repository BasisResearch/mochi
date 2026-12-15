import Mochi.Impl.Workspace

/-! # One key of a landing's snapshot

C27-R-spec-family. C1 (`resolve_keeps_decided`) and C2 (`land_lands_edits`) both need
the same thing and neither can be stated without it: that a landing's snapshot puts the
workspace's bytes AT ONE PATH on the view it lands against. `snapshot_correct`
(`Impl/Workspace.lean:90`) is the whole-workspace version -- the checkout of the
snapshotted view has exactly `W`'s members, with distinct keys -- and that is enough,
because membership of `(path, bytes)` pairs plus distinct keys is a per-key statement
already. This file does that extraction once so the two C's share it. -/
namespace Mochi.Impl
open Mochi

/-- A `lookup` answer is a member. Core's `lookup_eq_some_iff` decomposes the list
around the pair, which is all this needs. -/
theorem mem_of_lookup {W : Workspace} {p : List String} {bytes : Bytes}
    (h : W.lookup p = some bytes) : (p, bytes) ∈ W := by
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 h
  exact List.mem_append_right _ List.mem_cons_self

/-- An association list with distinct keys answers `lookup` with any member it has.
`List.lookup` matches on `a == k`, the QUERY against the key -- not an `if` -- which is
what the reduction below turns on. -/
theorem lookup_of_mem {W : Workspace} (hn : (W.map (·.1)).Nodup)
    {p : List String} {bytes : Bytes} (hm : (p, bytes) ∈ W) : W.lookup p = some bytes := by
  induction W with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hm with rfl | hm'
    · simp [List.lookup]
    · have hne : (p == x.1) = false := by
        refine beq_eq_false_iff_ne.2 fun hh => hn.1 ?_
        exact hh ▸ List.mem_map.2 ⟨(p, bytes), hm', rfl⟩
      simp only [List.lookup, hne]
      exact ih hn.2 hm'

/-- **One key of a landing's snapshot.** If the workspace holds `bytes` at `p`, then so
does the checkout of the view the landing produced. This is `snapshot_correct` read at
one key, and it is the lemma C1 and C2 are both stated over. -/
theorem snapshot_keeps_key {v : View} {next : Nat} (hv : v.OK next) {W : Workspace}
    (hW : W.WF) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (rd : List (List String)) (p : List String) (bytes : Bytes)
    (hp : W.lookup p = some bytes) :
    ∃ W', checkout (v.apply (snapshot v W cid deps info next rd)) = some W'
        ∧ W'.lookup p = some bytes := by
  obtain ⟨W', hco, hmem, hnd⟩ := snapshot_correct hv hW cid deps info rd
  exact ⟨W', hco, lookup_of_mem hnd ((hmem (p, bytes)).2 (mem_of_lookup hp))⟩

#print axioms lookup_of_mem
#print axioms mem_of_lookup
#print axioms snapshot_keeps_key
end Mochi.Impl
