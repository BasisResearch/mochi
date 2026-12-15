import Mochi.Impl.Agent.ReplyEffect
import Mochi.Facts.FromEnv

/-! # Refusing a command aimed at the wrong project

C27-R-cross-project-land. A workspace made against one project and then given another
project's `--remote` landed its whole tree into that project: exit 0, "flags: clean", and
the target's `main` replaced by the source's content, its own files removed. With two
projects served from one box (mochi beside cove) a single mistyped or mis-defaulted
`--remote` replaced a whole project's main and reported it as clean.

The client already had what it needed to refuse: the workspace records the project it was
made from, and nothing compared that with the target. This is the comparison, as a pure
function so the refusal can be proved to have no effect.

**Two levels, in this order.** A workspace made by a client that asks the server who it is
records that identity, and identity decides. A workspace made before that -- the ones
already on disk -- has only the URL it was made from, so the URL decides. When neither
side has anything to compare, the command runs: that is the old behaviour, and it is what
a purely local store (no `--remote` at all) must keep doing.

The URL comparison is deliberately the WEAKER rule and it can say "different" about one
project reachable two ways (`127.0.0.1:8080` and a domain). That is why the refusal names
the override: a false refusal must be something the agent can get past without editing
workspace metadata by hand. An identity match always wins over a URL difference, so a
client that records identity never sees that false positive. -/
namespace Mochi.Impl.Agent.ProjectGuard
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json

/-- **The project's identity, derived from its own store**: the hash of its first
change's object, read from the first `submit` record of the log and rendered as hex. It
cannot be mistyped because nobody types it, it needs no configuration, and it never
changes, because change 1 never changes (`projectId_stable`). -/
def projectId (l : Bytes) : Option String :=
  match (readRecords Codec.bytes l).1 with
  | some rs => rs.findSome? fun r => match r with | .submit h => some (Facts.hexStr h) | _ => none
  | none => none

/-- **A project's id does not change as the project grows.** This is what makes it usable
as an identity: the id a workspace recorded when it was made is the id the server still
reports a thousand landings later. -/
theorem projectId_stable (rs rs' : List (Record Cli.Hash))
    (h : projectId (writeRecords Codec.bytes rs) ≠ none) :
    projectId (writeRecords Codec.bytes (rs ++ rs'))
      = projectId (writeRecords Codec.bytes rs) := by
  simp only [projectId, readRecords_write, List.findSome?_append] at h ⊢
  rcases Option.ne_none_iff_exists.1 h with ⟨x, hx⟩
  rw [← hx]
  rfl

/-- What the workspace records about where it came from. `project` is the server's own
identity (`ws/NAME/.mochi/project`); `url` is the URL it was made from
(`ws/NAME/.mochi/remote`), which every workspace has. -/
structure Mark where
  project : Option String
  url : Option String
  deriving DecidableEq

/-- What this invocation is aimed at: the identity the target server reports now, and the
`--remote` it was given. -/
structure Aim where
  project : Option String
  url : Option String
  deriving DecidableEq

/-- **Is this command aimed at a different project than the workspace belongs to?**
Identity first, URL only as the fallback, and silence means allow. -/
def mismatch (m : Mark) (a : Aim) : Bool :=
  match m.project, a.project with
  | some p, some q => p != q
  | _, _ =>
    match m.url, a.url with
    | some u, some v => u != v
    | _, _ => false

/-- An identity match wins over any URL difference: the same project reachable at two
URLs is not a mismatch once both sides know who the project is. -/
theorem identity_match_allows (m : Mark) (a : Aim) (p : String)
    (hm : m.project = some p) (ha : a.project = some p) : mismatch m a = false := by
  simp [mismatch, hm, ha]

/-- With nothing recorded on either side the command runs, which is what a local store
with no `--remote` must keep doing. -/
theorem nothing_recorded_allows (m : Mark) (a : Aim)
    (hm : m.project = none) (hu : m.url = none) : mismatch m a = false := by
  simp [mismatch, hm, hu]

def message (ws : String) (m : Mark) (a : Aim) : String :=
  "refused: workspace " ++ ws ++ " belongs to " ++
  (match m.project, m.url with
   | some p, _ => "project " ++ p
   | none, some u => u
   | none, none => "no recorded project") ++
  ", and this command is aimed at " ++
  (match a.project, a.url with
   | some q, _ => "project " ++ q
   | none, some v => v
   | none, none => "no project") ++
  ". Writing this workspace into another project would replace that project's main with " ++
  "this one's tree, and reading it against another project answers about the wrong tree. " ++
  "Nothing was changed. Use a workspace made against the target, or pass " ++
  "--project-override if the two really are the same project reached two ways.\n"

/-- The refusal: the reply alone, and the exit code A counts as a refusal. -/
def refusal (json : Bool) (ws : String) (m : Mark) (a : Aim) : List Action :=
  failA json (message ws m a)

/-- The guard around a command's actions. `k` is what the command would have done. -/
def command (json : Bool) (ws : String) (m : Mark) (a : Aim) (k : List Action) : List Action :=
  if mismatch m a then refusal json ws m a else k

/-- **A, for the cross-project refusal: it changes nothing.** No store append, no
workspace write, no removal, no event -- the reply and its exit code only. -/
theorem refusal_has_no_effect (json : Bool) (ws : String) (m : Mark) (a : Aim)
    (k : List Action) (h : mismatch m a = true) :
    NoEffect (command json ws m a k) := by
  simp only [command, h, ↓reduceIte, refusal]
  exact noEffect_of_replyOnly (failA_replyOnly _ _)

/-- And its exit is one A recognises as a refusal, so the schema's own theorem applies. -/
theorem refusal_exit (json : Bool) (ws : String) (m : Mark) (a : Aim) (k : List Action)
    (h : mismatch m a = true) :
    exitOf (command json ws m a k) = some exitFailed ∧ refusalCode exitFailed = true := by
  simp only [command, h, ↓reduceIte, refusal]
  refine ⟨?_, by decide⟩
  cases json <;> simp [failA, exitOf]

/-- **No regression when the projects agree**: the command is byte-identical to the
unguarded one, so nothing that works today changes. -/
theorem passes_unchanged (json : Bool) (ws : String) (m : Mark) (a : Aim) (k : List Action)
    (h : mismatch m a = false) : command json ws m a k = k := by
  simp [command, h]

#print axioms projectId
#print axioms projectId_stable
#print axioms mismatch
#print axioms identity_match_allows
#print axioms nothing_recorded_allows
#print axioms refusal_has_no_effect
#print axioms refusal_exit
#print axioms passes_unchanged
end Mochi.Impl.Agent.ProjectGuard
