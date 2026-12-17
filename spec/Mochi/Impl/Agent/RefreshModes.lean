import Mochi.Impl.Agent.CheckoutModes

/-! C3 mode handoff: what refresh records about its new base.

These are the handed-off bookkeeping lemmas, not the claim that refresh preserves
uncommitted workspace mode edits. The latter is false on the current shell; see
C27-R-spec-C3-modes and tools/fuzz/regress/refresh_loses_local_modes.sh.
No existing statement or planner is changed. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- The two metadata actions emitted by the refresh marker, with the safe-write
protection discharged for a workspace directory. -/
theorem refreshMark_actions (ws : String) (tops : List Tree.Op) (m : Base) :
    refreshMark (wsDir ws) tops m =
      [Action.write (baseFile (wsDir ws)) m.render.toUTF8.toList,
       Action.write (modesFile (wsDir ws))
         (modesText tops ((liveFiles tops (lenientTree tops)).filter
           fun fp => !fp.2.contains ".mochi"))] := by
  unfold refreshMark
  dsimp only
  rw [(WorkspaceCheckout.safeWrite_metadata ws _).2.2.1,
      (WorkspaceCheckout.safeWrite_metadata ws _).2.2.2.2]

/-- The modes bytes are actually written, rather than only rendered. -/
theorem refresh_writes_modes (ws : String) (tops : List Tree.Op) (m : Base) :
    Action.write (modesFile (wsDir ws))
        (modesText tops ((liveFiles tops (lenientTree tops)).filter
          fun fp => !fp.2.contains ".mochi"))
      ∈ refreshMark (wsDir ws) tops m := by
  rw [refreshMark_actions]
  exact .tail _ (.head _)

/-- A live executable of the NEW BASE is named in the modes file refresh writes.
This says nothing about the workspace's own chmod edits. -/
theorem refreshMark_names_exe (ws : String) (tops : List Tree.Op) (m : Base)
    (f : Tree.Inode) (p : List String)
    (hlive : (f, p) ∈ liveFiles tops (lenientTree tops))
    (hmeta : p.contains ".mochi" = false) (hmode : TreeK.modeOf tops f = some .exe) :
    ∃ b pre post, Action.write (modesFile (wsDir ws)) b ∈ refreshMark (wsDir ws) tops m ∧
      b = pre ++ (s!"exe {pathStr p}\n").toUTF8.toList ++ post := by
  have hp : (f, p) ∈ (liveFiles tops (lenientTree tops)).filter
      (fun fp => !fp.2.contains ".mochi") := List.mem_filter.mpr ⟨hlive, by change (!p.contains ".mochi") = true; rw [hmeta]; rfl⟩
  obtain ⟨pre, post, heq⟩ := modesText_names_exe tops _ f p hp hmode
  exact ⟨_, pre, post, refresh_writes_modes ws tops m, heq⟩

/-- The same bookkeeping guarantee for a live symlink of the new base. -/
theorem refreshMark_names_link (ws : String) (tops : List Tree.Op) (m : Base)
    (f : Tree.Inode) (p : List String)
    (hlive : (f, p) ∈ liveFiles tops (lenientTree tops))
    (hmeta : p.contains ".mochi" = false) (hmode : TreeK.modeOf tops f = some .link) :
    ∃ b pre post, Action.write (modesFile (wsDir ws)) b ∈ refreshMark (wsDir ws) tops m ∧
      b = pre ++ (s!"link {pathStr p}\n").toUTF8.toList ++ post := by
  have hp : (f, p) ∈ (liveFiles tops (lenientTree tops)).filter
      (fun fp => !fp.2.contains ".mochi") := List.mem_filter.mpr ⟨hlive, by change (!p.contains ".mochi") = true; rw [hmeta]; rfl⟩
  obtain ⟨pre, post, heq⟩ := modesText_names_link tops _ f p hp hmode
  exact ⟨_, pre, post, refresh_writes_modes ws tops m, heq⟩

/-- At the WHOLE reference command, supplied current workspace modes do not affect
refresh at all. The shell also does not collect them for refresh. This is an
reason the base-action lemmas alone cannot prove C3, not a substitute for C3.
A fix could consume modes here or use a proved mode-preserving shell-side policy. -/
theorem refresh_ignores_workspace_modes (ws : String) (j : Bool) (inp : Input)
    (o l : Bytes) (st : FState) (a b : Option (List (List String × Tree.Kind))) :
    runAOn (.refresh ws j) { inp with modes := a } o l st =
      runAOn (.refresh ws j) { inp with modes := b } o l st := by
  rfl

end Mochi.Impl.Agent
