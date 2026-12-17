import Mochi.Impl.Agent.LandModes

/-! # Land's A: the actions-to-bytes bridge

C27-R-spec-family. `LandMainLast.lean` proves the store half of land's A and
`LandRefusal.lean` the planner half; what separates them is that `load_append` is stated
over BYTES (`o ++ frames xs`) while the planner speaks in ACTIONS. This is that bridge. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- **The actions-to-bytes half of land's A's last bridge.** `load_append` is stated over
`o ++ frames xs`; the planner speaks in ACTIONS. Performing a snapshot batch appends the
object bytes to the objects file and the record bytes to the log, and touches nothing
else -- which is what lets the store lemmas in `LandMainLast.lean` meet the planner ones in
`LandRefusal.lean`. -/
theorem performAll_batch (o l a b m : Bytes) :
    (⟨o, l⟩ : Disk).performAll [.append objFile a, .append logFile b, .out m]
      = ⟨o ++ a, l ++ b⟩ := by
  simp [Disk.performAll, Disk.perform, objFile, logFile]



/-- `frames` of one payload is that payload's frame. -/
theorem frames_singleton (x : Bytes) : frames [x] = frame x := by
  simp [frames]

/-- A successful snapshot emits framed object and record payloads, not just
arbitrary append actions. -/
theorem doSnapshot_batch_frames {st s : FState} {W : Workspace}
    {on : Option ChangeId} {ag it : String} {rd : List (List String)}
    {acts : List Action} (h : st.doSnapshot W on ag it rd = .ok (s, acts)) :
    ∃ x recs m, acts = [.append objFile (frames [x]),
      .append logFile (writeRecords Codec.bytes recs), .out m] := by
  cases on with
  | none =>
    unfold FState.doSnapshot at h
    simp only [pure, Except.pure, bind, Except.bind, Option.isNone_none, ite_true] at h
    repeat' split at h
    all_goals first
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨_, he⟩ := h
         rw [← he]
         exact ⟨_, _, _, by rw [frames_singleton]; rfl⟩)
      | simp at h
  | some i =>
    unfold FState.doSnapshot at h
    simp only [pure, Except.pure, bind, Except.bind, Option.isNone_some,
      Bool.false_eq_true, ite_false] at h
    repeat' split at h
    all_goals first
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨_, he⟩ := h
         rw [← he]
         exact ⟨_, _, _, by rw [frames_singleton]; rfl⟩)
      | simp at h

/-- The framed batch performs exactly the byte append that `load_append` consumes.
This is an equality of loading results, including an extension that refuses; the
frame shape alone does not assert that the extension or report succeeds. -/
theorem doSnapshot_batch_load {st s : FState} {W : Workspace}
    {on : Option ChangeId} {ag it : String} {rd : List (List String)}
    {acts : List Action} {o l : Bytes}
    (hl : FState.load o l = .ok st)
    (h : st.doSnapshot W on ag it rd = .ok (s, acts)) :
    ∃ (x : Bytes) (recs : List (Record Cli.Hash)),
      FState.load ((⟨o, l⟩ : Disk).performAll acts).objs
          ((⟨o, l⟩ : Disk).performAll acts).log =
        st.extend [x] (recs.map (Record.codec Codec.bytes).enc) := by
  obtain ⟨x, recs, m, rfl⟩ := doSnapshot_batch_frames h
  refine ⟨x, recs, ?_⟩
  rw [performAll_batch]
  exact load_append hl [x] (recs.map (Record.codec Codec.bytes).enc)


#print axioms performAll_batch
#print axioms frames_singleton
#print axioms doSnapshot_batch_frames
#print axioms doSnapshot_batch_load
end Mochi.Impl.Agent
