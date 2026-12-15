import Mochi.Impl.Agent.CliProof
import Mochi.Remote.ResolveSides

/-! # C3 across both layers: a refresh keeps every edit at its path or in a side file

`Impl/Agent/CliProof.lean`'s `refresh_keeps_edits` says the planner half: at a path the
workspace holds bytes of its own at, which the view the sync runs against does not hold,
`mochi refresh` neither removes the file nor writes anything over it but bytes the workspace
itself holds there -- the six routes `tools/fuzz` found.

The other half is one layer up, in the client: `ResolveSides.add`/`addL` PREPENDS
`extras` to a refresh's reply ("save recovery data before any original workspace overwrite
can run"), and `extras` writes the workspace's own bytes at
`.mochi/conflicts/<name>.workspace-N` for every conflicted file. That is the route the
planner half cannot cover, because there the sync legitimately writes one side over the
working file.

Together they are the guarantee as the lead states it: **every edit is either kept at its
path or in a side file.** -/

namespace Mochi.Remote.RefreshKeeps

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Remote Mochi.Remote.ResolveSides

/-- Every path `extras` writes to is under `.mochi/conflicts`, so it is never a path of the
user's (whose paths `refreshActs` requires not to contain `.mochi`). -/
theorem ownPath_mochi (n : Nat) (p : List String) : (ownPath n p).contains ".mochi" = true := by
  simp only [ownPath, List.contains, List.cons_append, List.elem_cons, beq_self_eq_true,
    Bool.true_or]

/-- **The side half.** A conflicted file the workspace holds bytes at is written to
`.mochi/conflicts/<name>.workspace-N` before anything overwrites the working file. -/
theorem extrasL_keeps_edit (ws : String) (n : Nat) (files : Workspace) (st : Mochi.Impl.Fast.FState) (j : Bool)
    (p : List String) (bytes : Bytes) (hp : files.lookup p = some bytes)
    (hc : p ∈ (conflicts st).map (·.2)) :
    safeWrite (underDir (wsDir ws) (ownPath n p)) bytes ∈ extrasL ws n files st j := by
  have hne : (conflicts st).isEmpty = false := by
    cases h : conflicts st with
    | nil => rw [h] at hc; cases hc
    | cons a as => rfl
  unfold extrasL
  dsimp only
  rw [if_neg (by simp [hne])]
  exact List.mem_append_left _ (List.mem_append_right _ (own_contains _ n _ files p bytes hc hp))

/-- A path under `.mochi/conflicts`, which is where every file `extras` writes lives. -/
def UnderMochi (dir f : String) : Prop :=
  ∃ q : List String, f = underDir dir q ∧ q.contains ".mochi" = true

theorem own_write_mochi {dir : String} {n : Nat} {paths : List (List String)}
    {files : Workspace} {f : String} {b : Bytes}
    (h : Action.write f b ∈ own dir n paths files) : UnderMochi dir f := by
  obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 h
  cases hf : files.lookup q with
  | none => rw [hf] at hq; cases hq
  | some bytes =>
    rw [hf] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · cases hq
    · unfold safeWrite at hq
      split at hq
      · cases hq
      · cases hq
        exact ⟨ownPath n q, rfl, ownPath_mochi n q⟩

theorem sideWrites_write_mochi {st : Mochi.Impl.Fast.FState} {v : Mochi.Impl.Fast.FView} {dir : String}
    {fs : List (Nat × List String)} {f : String} {b : Bytes}
    (h : Action.write f b ∈ sideWrites st v dir fs) : UnderMochi dir f := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with hy | hy
  · cases hy
  · unfold safeWrite at hy
    split at hy
    · cases hy
    · cases hy
      exact ⟨".mochi" :: "conflicts" :: x.2.dropLast ++ [s!"{x.2.getLast?.getD ""}.{y.1}"], rfl, by
        simp only [List.contains, List.cons_append, List.elem_cons, beq_self_eq_true,
          Bool.true_or]⟩

/-- **`extras` writes only under `.mochi/conflicts`**, so with injectivity of `underDir` at a
user path it writes nothing over the file itself: the recovery copy never stands in for the
working file. -/
theorem extrasL_write_mochi {ws : String} {n : Nat} {files : Workspace}
    {st : Mochi.Impl.Fast.FState} {j : Bool} {f : String} {b : Bytes}
    (h : Action.write f b ∈ extrasL ws n files st j) : UnderMochi (wsDir ws) f := by
  unfold extrasL at h
  dsimp only at h
  split at h
  · cases h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact sideWrites_write_mochi h
      · exact own_write_mochi h
    · cases j <;> simp [say] at h

theorem sideWrites_noRm (st : Mochi.Impl.Fast.FState) (v : Mochi.Impl.Fast.FView)
    (dir : String) (fs : List (Nat × List String)) :
    (sideWrites st v dir fs).all noRm = true := by
  refine List.all_eq_true.2 fun a ha => ?_
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 ha
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · rfl
  · exact safeWrite_noRm _ _

theorem own_noRm (dir : String) (n : Nat) (paths : List (List String)) (files : Workspace) :
    (own dir n paths files).all noRm = true := by
  refine List.all_eq_true.2 fun a ha => ?_
  obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 ha
  cases hf : files.lookup q with
  | none => rw [hf] at hq; cases hq
  | some bytes =>
    rw [hf] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rfl
    · exact safeWrite_noRm _ _

/-- and it removes nothing. -/
theorem extrasL_noRm (ws : String) (n : Nat) (files : Workspace)
    (st : Mochi.Impl.Fast.FState) (j : Bool) :
    (extrasL ws n files st j).all noRm = true := by
  unfold extrasL
  dsimp only
  split
  · rfl
  · simp only [List.all_append, sideWrites_noRm, own_noRm, Bool.and_eq_true, Bool.true_and,
      and_true]
    cases j <;> simp [say, noRm]

set_option maxHeartbeats 1000000 in
/-- **C3 proper: every edit a refresh meets is kept at its path or in a side file.**

At a path the workspace holds bytes of its OWN at -- bytes that are not its base's checkout --
one of three things is true of `mochi refresh` as the client runs it (the planner's reply with
the client's recovery copies prepended):

1. those bytes are written to `.mochi/conflicts/<name>.workspace-N`, a side file: the route
   where the sync legitimately writes one side over the working file, and the copy is
   PREPENDED so it is saved before any overwrite runs; or
2. nothing removes the file and nothing writes over it but bytes the workspace itself holds
   there: all six routes `tools/fuzz` found (`main` removed the path; removed and re-created
   it with new bytes, the same bytes or as a binary; renamed it away and back; renamed only
   the case of its last component; turned it into a directory and back), each of which
   changes the KEY at the path so `recreated`/`dropView` take it out of the view before
   `keptEdits` runs; or
3. the workspace has no edits at all, which is the guard of the branch that moves such a
   workspace by sync -- there is no byte of the user's to keep.

`hcase` is the hypothesis that selects 1 from 2, and it is the census of the routes: either
`main` holds the path as a conflicted file, or the view the sync runs against does not hold
the path (discharged for the six routes by `dropView_lookup_none_of_mem` and
`dropView_lookup_none`). What is NOT claimed, and belongs to C2
(`land_lands_edits_core`): the path `main` edited under the SAME key, where the landing
merges the two and the merge is what is written.

`hinj` and `hbase` are injectivity of `underDir (wsDir ws) ·` at this path and that the file
is not the workspace's own base marker: the `Action` vocabulary names files by STRING, so
without them a write at another path with the same rendering could not be told apart. Both
hold of every path a directory walk produces. `hinj` is also what rules the recovery copies
out of case 2: they live under `.mochi/conflicts`, which a user path never does. -/
theorem refresh_keeps_edit_or_side (inp : Input) (j : Bool) (ws : String) (o l : Bytes)
    (st : Mochi.Impl.Fast.FState) (n h : ChangeId) (p : List String) (bytes : Bytes)
    (hb : Base.parse inp.base = some (.change n)) (hone : st.frontier = [h])
    (hp : inp.files.lookup p = some bytes) (hm : p.contains ".mochi" = false)
    (hedit : (fileAt (st.changeView n) p).map joinLines ≠ some bytes)
    (hinj : ∀ q, underDir (wsDir ws) q = underDir (wsDir ws) p → q = p)
    (hbase : underDir (wsDir ws) p ≠ baseFile (wsDir ws))
    (hcase : p ∈ (conflicts st).map (·.2)
      ∨ ∀ st2 : Mochi.Impl.Fast.FState,
        (dropView (viewFilesAny st2 st2.headView) inp.files
          (fun q => (fileAt (st.changeView n) q).map joinLines)
          (recreated ((st.changeView n).get treePath).treeOps.toList
            ((st2.headView).get treePath).treeOps.toList)).lookup p = none) :
    safeWrite (underDir (wsDir ws) (ownPath n p)) bytes
        ∈ extrasL ws n inp.files st j ++ refreshActs inp j ws o l st
      ∨ (underDir (wsDir ws) p
            ∉ rmtreesOf (extrasL ws n inp.files st j ++ refreshActs inp j ws o l st)
          ∧ ∀ b', Action.write (underDir (wsDir ws) p) b'
              ∈ extrasL ws n inp.files st j ++ refreshActs inp j ws o l st → (p, b') ∈ inp.files)
      ∨ mkWorkspace (inp.files.filter fun x => !x.1.contains ".mochi")
          = viewFilesAny st (st.changeView n) := by
  rcases hcase with hc | hgone
  · exact .inl (List.mem_append_left _ (extrasL_keeps_edit ws n inp.files st j p bytes hp hc))
  · rcases refresh_keeps_edits inp j ws o l st n h p bytes hb hone hp hm hedit hinj hbase hgone
      with ⟨hr, hw⟩ | hno
    · refine .inr (.inl ⟨?_, fun b' hb' => ?_⟩)
      · rw [rmtreesOf_append, rmtreesOf_nil_of_noRm (extrasL_noRm ws n inp.files st j),
          List.nil_append]
        exact hr
      · rcases List.mem_append.1 hb' with hx | hx
        · obtain ⟨q, hq, hqm⟩ := extrasL_write_mochi hx
          rw [hinj q hq.symm, hm] at hqm
          cases hqm
        · exact hw b' hx
    · exact .inr (.inr hno)

/-- The reply the client actually runs for a refresh is exactly the list the theorem above is
stated on: `addL` prepends the recovery copies to the planner's reply when the plan has not
failed. (`addL_eq`/`extrasL_eq` carry it to the byte-array client, `add`/`extras`.) -/
theorem addL_refresh_reply (ws : String) (j : Bool) (inp : Input) (n : ChangeId)
    (st : Mochi.Impl.Fast.FState) (pl : Plan) (acts : List Action)
    (hpl : pl.reply = .acts acts) (hf : ResolveAtomic.failed pl = false)
    (hb : Base.parse inp.base = some (.change n)) :
    (addL (.refresh ws j) inp.base inp.files (Thunk.pure (.ok st)) pl).reply
      = .acts (extrasL ws n inp.files st j ++ acts) := by
  unfold addL
  dsimp only
  rw [if_neg (by rw [hf]; simp), hb]
  exact prependReply_suffix pl _ acts hpl

end Mochi.Remote.RefreshKeeps
