import Mochi.Impl.Agent.ExitsKnown
import Mochi.Impl.Agent.WorkspaceCheckout

/-! # C4 over modes: a checkout records the modes it checks out

C27-R-spec-family. Every intent cell of the family -- C2 (`land` lands the workspace's
edits), C3 (`refresh` loses no byte), C4 (`workspace new` matches its base) -- is stated
over BYTES. So a landing or a checkout that keeps every byte and drops an executable bit
satisfies all three and still loses what the user had.

That is not hypothetical. It happened twice on 1613 (C27-R-land-drops-modes): a chmod and
a new symlink lost on land, and a landed RENAME dropping a mode the file already had. Both
were caught by fuzz's arm, not by a theorem -- and the lead's property, "a checkout's exec
bits and symlinks match the merged mode state", held VACUOUSLY until then, because no
landing could set a mode at all. itemsc fixed both halves (`walkModes`, `modeStep`,
`Cmd.chmods`) and both fixtures are permanent gates; what was still missing is the
statement, so that the next mode-dropping path fails a proof rather than a fuzz arm.

This is the mode half of C4: every live file the view gives a mode is named in the
`.mochi/modes` the checkout writes, with its mode. A file whose mode two changes dispute
(`modeConflict`) is deliberately not named -- it checks out as a plain file and `mochi
conflicts` reports the dispute -- which is why the statement is over `TreeK.modeOf`
returning `some`, the merged state, rather than over any one change's op. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- An element's image is an infix of a `flatMap`. -/
theorem infix_flatMap {α β} (g : α → List β) {x : α} {l : List α} (h : x ∈ l) :
    ∃ pre post, l.flatMap g = pre ++ g x ++ post := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨[], as.flatMap g, by simp [List.flatMap_cons]⟩
    · obtain ⟨pre, post, hp⟩ := ih h
      exact ⟨g a ++ pre, post, by simp [List.flatMap_cons, hp, List.append_assoc]⟩

/-- **A checkout records the mode of every live file that has one.** The intent cells of
the family -- C2, C3, C4 -- are all stated over BYTES, so a landing or a checkout that
keeps every byte and drops an executable bit satisfies all three and still loses what the
user had. That is not hypothetical: it happened twice on 1613 (C27-R-land-drops-modes, a
chmod lost on land and a rename dropping a mode it already had), and fuzz caught both,
not a theorem. This is the mode half of C4. -/
theorem modesText_names_exe (ops : List Tree.Op) (files : List (Tree.Inode × List String))
    (f : Tree.Inode) (p : List String) (h : (f, p) ∈ files)
    (hm : TreeK.modeOf ops f = some .exe) :
    ∃ pre post, modesText ops files
      = pre ++ (s!"exe {pathStr p}\n").toUTF8.toList ++ post := by
  have hdef : modesText ops files = files.flatMap (fun fp =>
      match TreeK.modeOf ops fp.1 with
      | some .exe => (s!"exe {pathStr fp.2}\n").toUTF8.toList
      | some .link => (s!"link {pathStr fp.2}\n").toUTF8.toList
      | _ => []) := rfl
  obtain ⟨pre, post, hp⟩ := infix_flatMap
    (fun (fp : Tree.Inode × List String) =>
      match TreeK.modeOf ops fp.1 with
      | some .exe => (s!"exe {pathStr fp.2}\n").toUTF8.toList
      | some .link => (s!"link {pathStr fp.2}\n").toUTF8.toList
      | _ => []) h
  refine ⟨pre, post, ?_⟩
  rw [hdef, hp, hm]



/-- The same for a symlink: a live file the view says is a link is named as one. -/
theorem modesText_names_link (ops : List Tree.Op) (files : List (Tree.Inode × List String))
    (f : Tree.Inode) (p : List String) (h : (f, p) ∈ files)
    (hm : TreeK.modeOf ops f = some .link) :
    ∃ pre post, modesText ops files
      = pre ++ (s!"link {pathStr p}\n").toUTF8.toList ++ post := by
  have hdef : modesText ops files = files.flatMap (fun fp =>
      match TreeK.modeOf ops fp.1 with
      | some .exe => (s!"exe {pathStr fp.2}\n").toUTF8.toList
      | some .link => (s!"link {pathStr fp.2}\n").toUTF8.toList
      | _ => []) := rfl
  obtain ⟨pre, post, hp⟩ := infix_flatMap
    (fun (fp : Tree.Inode × List String) =>
      match TreeK.modeOf ops fp.1 with
      | some .exe => (s!"exe {pathStr fp.2}\n").toUTF8.toList
      | some .link => (s!"link {pathStr fp.2}\n").toUTF8.toList
      | _ => []) h
  exact ⟨pre, post, by rw [hdef, hp, hm]⟩

/-- **And the checkout really writes that file.** So the two together say what C4 should
have said about modes all along: a workspace checked out from a view carries, in
`.mochi/modes`, a line for every live file the view gives a mode. -/
theorem checkout_writes_modes (now : Nat) (json : Bool) (name : String) (st : FState)
    (v : FView) (marker : Base) :
    Action.write (modesFile (wsDir name))
        (modesText ((v.get treePath).treeOps.toList)
          ((liveFiles ((v.get treePath).treeOps.toList)
              (lenientTree ((v.get treePath).treeOps.toList))).filter
            fun x => !x.2.contains ".mochi"))
      ∈ checkoutActs now json name st v (wsDir name) marker := by
  have hm := (Mochi.Impl.Agent.WorkspaceCheckout.safeWrite_metadata name
    (modesText ((v.get treePath).treeOps.toList)
      ((liveFiles ((v.get treePath).treeOps.toList)
          (lenientTree ((v.get treePath).treeOps.toList))).filter
        fun x => !x.2.contains ".mochi"))).2.2.2.2
  simp only [checkoutActs]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  rw [← hm]
  simp


#print axioms infix_flatMap
#print axioms modesText_names_exe
#print axioms modesText_names_link
#print axioms checkout_writes_modes
end Mochi.Impl.Agent
