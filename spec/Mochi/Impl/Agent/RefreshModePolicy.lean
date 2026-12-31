import Mochi.Impl.Agent.WsRemove
import Mochi.Impl.Fast.SnapshotFast

/-! Mode preservation for the complete client refresh, after the unchanged byte
planner. The exact C3 statement below was approved by Kiran, 2026-12-16,
and is recorded in spec/pinned. The behavior was fixed in1764; its statement
and implementation are unchanged by this approval.
The IO boundary supplies the observed files/modes, status of this same base and
the filesystem operations' usual adequacy; no premise assumes modes are preserved. -/
namespace Mochi.Impl.Agent.RefreshModePolicy
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Json

inductive Mode where
  | plain | exe | link
  deriving DecidableEq, Repr

structure File where
  bytes : ByteArray
  mode : Mode

def modeAt (modes : List (String × Mode)) (p : String) : Mode :=
  (modes.lookup p).getD .plain

def decodeModes (lines : List (String × String)) : List (String × Mode) :=
  lines.filterMap fun (k, p) =>
    if k == "exe" then some (p, .exe)
    else if k == "link" then some (p, .link) else none

def observed (ms : List (List String × Tree.Kind)) : List (String × Mode) :=
  ms.map fun (p, k) => (pathStr p, match k with | .exe => .exe | .link => .link | _ => .plain)

/-- Byte edits AND mode edits protect a path. New files are byte additions;
deletions are not resurrected, because only observed files can be captured. -/
def touched (base now : List (String × Mode)) (dirty : List String) (p : String) : Bool :=
  dirty.contains p || modeAt now p != modeAt base p

def capture (files : List (String × ByteArray)) (base now : List (String × Mode))
    (dirty : List String) : List (String × File) :=
  files.filterMap fun (p, b) =>
    if touched base now dirty p then some (p, ⟨b, modeAt now p⟩) else none

/-- Linear indexed implementation of the same capture, first occurrence wins. -/
def captureFast (files : List (String × ByteArray)) (base now : List (String × Mode))
    (dirty : List String) : List (String × File) :=
  let bm := firstMap base
  let nm := firstMap now
  let ds := Std.HashSet.ofList dirty
  files.filterMap fun (p, b) =>
    if ds.contains p || nm[p]?.getD .plain != bm[p]?.getD .plain then
      some (p, ⟨b, nm[p]?.getD .plain⟩) else none

theorem captureFast_eq (files : List (String × ByteArray)) (base now : List (String × Mode))
    (dirty : List String) : captureFast files base now dirty = capture files base now dirty := by
  unfold captureFast capture touched modeAt
  simp only [firstMap_get, Std.HashSet.contains_ofList]

/-- Every captured path has its observed bytes and mode, including a deliberate
plain mode (absence from the executable/link listing). -/
theorem capture_lookup (files : List (String × ByteArray)) (base now : List (String × Mode))
    (dirty : List String) (p : String) :
    (capture files base now dirty).lookup p =
      if touched base now dirty p then
        (files.lookup p).map (fun b => (⟨b, modeAt now p⟩ : File)) else none := by
  induction files with
  | nil => simp only [capture, List.filterMap_nil, List.lookup_nil]; split <;> rfl
  | cons x xs ih =>
    obtain ⟨q,b⟩ := x
    simp only [capture, List.filterMap_cons] at ih ⊢
    by_cases h : q = p
    · subst q
      cases ht : touched base now dirty p <;>
        simp only [ht, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
          List.lookup_cons, beq_self_eq_true, Option.map_some] at *
      · exact ih
    · have h1 : (q == p) = false := by simpa using h
      have h2 : (p == q) = false := by simpa using Ne.symm h
      cases ht : touched base now dirty q <;>
        simp only [ht, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
          List.lookup_cons, h1, h2] <;> exact ih

theorem mode_edit_touched (base now : List (String × Mode)) (dirty : List String) (p : String)
    (h : modeAt now p ≠ modeAt base p) : touched base now dirty p = true := by
  simp [touched, h]

theorem byte_edit_touched (base now : List (String × Mode)) (dirty : List String) (p : String)
    (h : p ∈ dirty) : touched base now dirty p = true := by
  simp [touched, h]

/-- Paths to apply: old nonplain modes, new nonplain modes, and protected files.
First order is retained, in linear time by the existing dedup theorem. -/
def paths (base next : List (String × Mode)) (kept : List (String × File)) : List String :=
  dedupH {} (base.map (·.1) ++ next.map (·.1) ++ kept.map (·.1))

theorem paths_eq (base next : List (String × Mode)) (kept : List (String × File)) :
    paths base next kept = (base.map (·.1) ++ next.map (·.1) ++ kept.map (·.1)).eraseDups :=
  dedupH_empty _

/-- The actual application loop includes EVERY protected observed file; this
is not merely a per-path policy that the loop might forget to call. -/
theorem captured_path_scheduled (files : List (String × ByteArray))
    (base now next : List (String × Mode)) (dirty : List String) (p : String) (b : ByteArray)
    (hp : files.lookup p = some b) (ht : touched base now dirty p = true) :
    p ∈ paths base next (captureFast files base now dirty) := by
  have hl : (captureFast files base now dirty).lookup p = some ⟨b, modeAt now p⟩ := by
    rw [captureFast_eq, capture_lookup, ht, hp]
    rfl
  have hs : ((captureFast files base now dirty).lookup p).isSome := by simp [hl]
  obtain ⟨q, hq, he⟩ := List.lookup_isSome_iff.mp hs
  have hm : p ∈ (captureFast files base now dirty).map (·.1) := by
    apply List.mem_map.mpr
    exact ⟨q, hq, (eq_of_beq he).symm⟩
  rw [paths_eq]
  simp only [List.mem_eraseDups, List.mem_append, hm, or_true]

inductive Op where
  | skip
  | setMode (m : Mode)
  | restore (f : File)
  | recover (f : File)

/-- The mode of a protected file that stays in place: the workspace's own if the
workspace changed it, else main's. -/
def settle (base main : Mode) (f : File) : Mode :=
  if f.mode == base then main else f.mode

theorem settle_edited {base main : Mode} {f : File} (h : f.mode ≠ base) :
    settle base main f = f.mode := by
  simp [settle, h]

theorem settle_unedited {base main : Mode} {f : File} (h : f.mode = base) :
    settle base main f = main := by
  simp [settle, h]

theorem settle_cases (base main : Mode) (f : File) :
    settle base main f = f.mode ∨ (f.mode = base ∧ settle base main f = main) := by
  unfold settle
  split
  · next h => exact .inr ⟨by simpa using h, rfl⟩
  · exact .inl rfl

/-- A blocked path includes a directory, an obstructing ancestor, or a post-file
whose bytes cannot be represented as the requested symlink target. -/
def plan (keep : Option File) (base main : Mode) (post : Option File) (blocked : Bool) : Op :=
  match keep with
  | some f => if blocked then .recover f else
      match post with | some _ => .setMode (settle base main f) | none => .restore f
  | none => if blocked then .skip else
      match post with | some _ => .setMode main | none => .skip

structure Result where
  original : Option File
  recovery : Option File

/-- Filesystem meaning of the four local operations. Link bytes mean the target,
never the bytes of the file pointed at. Mode application preserves those bytes. -/
def execute (op : Op) (post : Option File) : Result :=
  match op with
  | .skip => ⟨post, none⟩
  | .setMode m => ⟨post.map (fun f => {f with mode := m}), none⟩
  | .restore f => ⟨some f, none⟩
  | .recover f => ⟨post, some f⟩

theorem plan_some_irrelevant (keep : Option File) (base main : Mode) (a b : File) (blocked : Bool) :
    plan keep base main (some a) blocked = plan keep base main (some b) blocked := by
  cases keep <;> cases blocked <;> rfl

/-- Approved C3 mode clause. The original refreshed file keeps the observed mode,
or a recovery copy keeps the COMPLETE observed version. -/
def Keeps (f : File) (r : Result) : Prop :=
  (∃ g, r.original = some g ∧ g.mode = f.mode) ∨ r.recovery = some f

/-- An unedited mode may instead follow main. -/
def FollowsMain (base main : Mode) (f : File) (r : Result) : Prop :=
  f.mode = base ∧ ∃ g, r.original = some g ∧ g.mode = main

theorem plan_keeps (f : File) (base main : Mode) (post : Option File) (blocked : Bool) :
    Keeps f (execute (plan (some f) base main post blocked) post) ∨
      FollowsMain base main f (execute (plan (some f) base main post blocked) post) := by
  cases blocked <;> cases post <;> simp [plan, execute, Keeps, FollowsMain]
  exact settle_cases base main f

theorem plan_keeps_edited (f : File) (base main : Mode) (post : Option File) (blocked : Bool)
    (h : f.mode ≠ base) : Keeps f (execute (plan (some f) base main post blocked) post) := by
  cases blocked <;> cases post <;> simp [plan, execute, Keeps, settle_edited h]

theorem untouched_main (base main : Mode) (post : File) :
    execute (plan none base main (some post) false) (some post) =
      ⟨some {post with mode := main}, none⟩ := rfl

theorem mode_application_preserves_bytes (m : Mode) (post : File) :
    (execute (.setMode m) (some post)).original = some {post with mode := m} := rfl

/-- The full composed client model: capture BEFORE the ordinary byte refresh,
then apply this policy to its result. All byte-planner outcomes are quantified,
including removal and structural replacement, rather than assumed away. `next`
gives a path main no longer has its `base` mode, since main changed no mode there. -/
def finish (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) : Result :=
  execute (plan ((capture files base now dirty).lookup p) (modeAt base p) (modeAt next p) (post p) (blocked p)) (post p)

/-- C3 over modes for every protected path. The statement approved 2026-12-16
kept the observed mode of a byte edit even when only main had changed it, so
the next landing reverted main. Now such a mode may follow main. -/
theorem proposed_C3 (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) (b : ByteArray) (hp : files.lookup p = some b)
    (ht : touched base now dirty p = true) :
    Keeps ⟨b, modeAt now p⟩ (finish files base now next dirty post blocked p) ∨
      FollowsMain (modeAt base p) (modeAt next p) ⟨b, modeAt now p⟩
        (finish files base now next dirty post blocked p) := by
  unfold finish
  rw [capture_lookup, ht]
  simp only [↓reduceIte, hp, Option.map_some]
  exact plan_keeps _ _ _ _ _

/-- The controller used by the shell: indexed capture and first-wins lookups. -/
def finishFast (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) : Result :=
  execute (plan ((firstMap (captureFast files base now dirty))[p]?)
    ((firstMap base)[p]?.getD .plain) ((firstMap next)[p]?.getD .plain) (post p) (blocked p)) (post p)

theorem finishFast_eq (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool) (p : String) :
    finishFast files base now next dirty post blocked p = finish files base now next dirty post blocked p := by
  simp only [finishFast, captureFast_eq, firstMap_get, finish, modeAt]

/-- No edit-preservation hypothesis: an observed mode different from its own
recorded base is enough, irrespective of the byte planner's result. -/
theorem proposed_C3_mode_edit (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) (b : ByteArray) (hp : files.lookup p = some b)
    (hm : modeAt now p ≠ modeAt base p) :
    Keeps ⟨b, modeAt now p⟩ (finishFast files base now next dirty post blocked p) := by
  rw [finishFast_eq]
  unfold finish
  rw [capture_lookup, mode_edit_touched _ _ _ _ hm]
  simp only [↓reduceIte, hp, Option.map_some]
  exact plan_keeps_edited _ _ _ _ _ hm

/-- A byte-touched path keeps its observed mode, or follows main if that mode
was not itself edited. -/
theorem proposed_C3_byte_edit (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) (b : ByteArray) (hp : files.lookup p = some b) (hd : p ∈ dirty) :
    Keeps ⟨b, modeAt now p⟩ (finishFast files base now next dirty post blocked p) ∨
      FollowsMain (modeAt base p) (modeAt next p) ⟨b, modeAt now p⟩
        (finishFast files base now next dirty post blocked p) := by
  rw [finishFast_eq]
  exact proposed_C3 _ _ _ _ _ _ _ _ _ hp (byte_edit_touched _ _ _ _ hd)

/-- Main's mode or file type reaches a file with only byte edits, so its next
landing has no mode edit to report. -/
theorem byte_edit_follows_main (files : List (String × ByteArray)) (base now next : List (String × Mode))
    (dirty : List String) (post : String → Option File) (blocked : String → Bool)
    (p : String) (b : ByteArray) (g : File) (hp : files.lookup p = some b) (hd : p ∈ dirty)
    (hm : modeAt now p = modeAt base p)
    (hg : post p = some g) (hb : blocked p = false) :
    (finishFast files base now next dirty post blocked p).original =
      some { g with mode := modeAt next p } := by
  rw [finishFast_eq]
  unfold finish
  rw [capture_lookup, byte_edit_touched _ _ _ _ hd]
  simp only [↓reduceIte, hp, Option.map_some, hg, hb, plan, execute, Bool.false_eq_true]
  rw [settle_unedited hm]

/-- The 1752 counterexample, against the executable controller, for either old
nonplain mode. A successful unrelated byte refresh cannot restore that mode. -/
theorem fixture_drop (b : ByteArray) (old : Mode) (ho : old ≠ .plain) :
    Keeps ⟨b, .plain⟩ (finishFast [("edited", b)] [("edited", old)] []
      [("edited", old)] [] (fun _ => some ⟨b, .plain⟩) (fun _ => false) "edited") := by
  apply proposed_C3_mode_edit
  · rfl
  · simpa only [modeAt, List.lookup_nil, List.lookup_cons, beq_self_eq_true,
      ↓reduceIte, Option.getD_some, Option.getD_none] using Ne.symm ho

/-- The status seam reuses the existing status schema, not a new comparison. -/
def dirtyPaths (status : Option J) : List String :=
  WsRemove.paths status "changed" ++ WsRemove.paths status "added"

theorem dirtyPaths_value (ws : String) (n : ChangeId) (chg add rem conf : List (List String)) :
    dirtyPaths (some (WsRemove.value ws n (chg, add, rem) conf)) =
      chg.map pathStr ++ add.map pathStr := by
  simp [dirtyPaths, WsRemove.paths, WsRemove.value, Workspaces.field, List.lookup, Function.comp_def]

#print axioms proposed_C3
#print axioms proposed_C3_mode_edit
#print axioms proposed_C3_byte_edit
#print axioms byte_edit_follows_main
#print axioms finishFast_eq
end Mochi.Impl.Agent.RefreshModePolicy
