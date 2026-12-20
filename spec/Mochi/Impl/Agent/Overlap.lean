import Mochi.Impl.Agent.RefreshModePolicy
import Mochi.Impl.Agent.BaseFiles

/-! # Overlap warnings: which other open workspaces touch what I touch

Kensa's ask (3): when two open workspaces have unlanded edits to the same file, both agents
should hear about it at `workspace new` or `mochi land` rather than discover it as a conflict
at the second landing. L367 (`kensa-bufseg-fix`) and L374 (`kensa-core`) collided in x64
`Isa.lean`, `BufSeg.lean` and `Prod.lean`.

WHAT A FOOTPRINT IS, AND WHY IT IS PATHS. An entry is one workspace's claim on one path, as
of a moment. The paths come from the workspace's own status -- `RefreshModePolicy.dirtyPaths`,
the changed and added files, which is the BYTE-LEVEL dirty set -- and deliberately not from
the ops a planner emitted: an accepted empty plan on an unchanged file still emits ops
(`churn`, Kiran's DiffPlans brief), so a footprint read from ops would warn two agents about
a file neither of them changed.

Paths, not declarations, for a reason that is not laziness: two equally-longest alignments of
the same edit can delete different line identities (`provenance`: `[A,A] -> [A]` deletes id 8
or id 7 depending on the alignment the planner picks), so any overlap keyed on line ids can
differ between two clients, or across a planner change, for identical files. A path is the
same under every alignment. Declaration granularity needs a pinned alignment or a comparison
keyed on content ranges, and belongs with the decl read/write-set work.

WHERE THEY LIVE. `.mochi-footprints` beside the store, owned by the daemon exactly as
`.mochi-flags` is, and never published: agents learn about overlaps from the daemon's reply,
so a private project does not leak who is editing what through the forge's files.
-/

namespace Mochi.Impl.Agent.Overlap

open Mochi.Impl.Cli Mochi.Impl.Agent

/-- One workspace's claim on one path, as of `seen` (milliseconds). -/
structure Entry where
  ws : String
  seen : Nat
  path : String
  deriving Repr, DecidableEq, BEq

/-- A workspace name the file's format can carry: no space (the separator) and no newline. -/
def okWs (w : String) : Bool := !w.any (fun c => c == ' ' || c == '\n') && !w.isEmpty

/-- A path the file's format can carry: no newline. Spaces are fine -- a path is the rest of
its line, so `spec/My File.lean` round trips. -/
def okPath (p : String) : Bool := !p.any (· == '\n') && !p.isEmpty

def Entry.ok (e : Entry) : Bool := okWs e.ws && okPath e.path

def line (e : Entry) : String := s!"f {e.ws} {e.seen} {e.path}"

def lineOf (s : String) : Option Entry :=
  match s.splitOn " " with
  | "f" :: w :: a :: rest =>
    if rest.isEmpty then none else
    match a.toNat? with
    | none => none
    | some seen => some ⟨w, seen, " ".intercalate rest⟩
  | _ => none

def header : String := "mochi-footprints 1"

def render (es : List Entry) : String :=
  header ++ "\n" ++ String.join (es.map fun e => line e ++ "\n")

def parse (t : String) : Option (List Entry) :=
  match t.splitOn "\n" with
  | h :: rest => if h != header then none else (rest.filter (· != "")).mapM lineOf
  | [] => none

/-- **The warning**: for each OTHER workspace, the paths it has claimed that I have too, in
the order its entries appear, without repeats. -/
def predictConflict (me : String) (mine : List String) (es : List Entry) :
    List (String × List String) :=
  let hits := es.filter fun e => e.ws != me && mine.contains e.path
  (hits.map (·.ws)).eraseDups.map fun w =>
    (w, ((hits.filter (·.ws == w)).map (·.path)).eraseDups)

/-! ## What the warning promises -/

/-- A reported path is one of MINE, and the workspace it is reported under really claimed
it: the warning never invents an overlap. -/
theorem predict_sound (me : String) (mine : List String) (es : List Entry)
    (w : String) (ps : List String) (h : (w, ps) ∈ predictConflict me mine es)
    (p : String) (hp : p ∈ ps) : p ∈ mine ∧ ∃ e ∈ es, e.ws = w ∧ e.path = p := by
  simp only [predictConflict, List.mem_map] at h
  obtain ⟨w', _, hw⟩ := h
  cases hw
  simp only [List.mem_eraseDups, List.mem_map, List.mem_filter] at hp
  obtain ⟨e, ⟨he, hwe⟩, hep⟩ := hp
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at he
  obtain ⟨hes, _, hmine⟩ := he
  subst hep
  exact ⟨by simpa using hmine, e, hes, by simpa using hwe, rfl⟩

/-- Nothing is reported for a workspace that claims none of my paths. -/
theorem predict_disjoint (me : String) (mine : List String) (es : List Entry)
    (h : ∀ e ∈ es, e.ws = me ∨ e.path ∉ mine) : predictConflict me mine es = [] := by
  have hnil : es.filter (fun e => e.ws != me && decide (e.path ∈ mine)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro e he
    rcases h e he with hm | hp
    · simp [hm]
    · simp only [Bool.and_eq_true, not_and, bne_iff_ne, ne_eq, decide_eq_true_eq]
      intro _
      exact hp
  have hc : (fun (e : Entry) => e.ws != me && mine.contains e.path)
      = (fun e => e.ws != me && decide (e.path ∈ mine)) := by
    funext e; simp [List.contains_iff_mem]
  simp [predictConflict, hc, hnil]

/-- My own workspace is never reported back to me. -/
theorem predict_not_me (me : String) (mine : List String) (es : List Entry)
    (w : String) (ps : List String) (h : (w, ps) ∈ predictConflict me mine es) : w ≠ me := by
  simp only [predictConflict, List.mem_map] at h
  obtain ⟨w', hw', hw⟩ := h
  cases hw
  simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true,
    bne_iff_ne, ne_eq] at hw'
  obtain ⟨e, ⟨_, hne, _⟩, rfl⟩ := hw'
  simpa using hne

/-! ## The file round trips

Checked the way `Wire.lean` checks the wire and `Mochid.saveKept` checks the flags table:
samples that must read back as themselves, and -- in the shell -- a write that is refused
unless `parse (render es) = some es` for the very table being written. A path with spaces, a
dotted path and a deep path are all here because the format gives the path the rest of its
line, which is the only part of it that could go wrong. -/
def samples : List (List Entry) :=
  [[],
   [⟨"kensa-bufseg-fix", 1734500000, "spec/BufSeg.lean"⟩],
   [⟨"kensa-bufseg-fix", 1734500000, "spec/x64/Isa.lean"⟩,
    ⟨"kensa-core", 1734500123, "spec/x64/Isa.lean"⟩,
    ⟨"kensa-core", 1734500123, "spec/My File.lean"⟩,
    ⟨"w", 0, "a.txt"⟩]]

#guard samples.all fun es => parse (render es) == some es
#guard samples.all fun es => es.all (fun e => lineOf (line e) == some e)

/-! ## A request's own footprint

Every agent request carries the workspace's files and its base (`Req.agent cmd inp`), so the
daemon can take a footprint on `status`, `refresh` or `land` alike without anything new on the
wire. The paths are `wsDiff`'s changed and added -- the same two lists `workspace status`
reports, which `footOf_eq_status` states -- so a warning can never disagree with the status
the same agent is shown. Removed paths are deliberately not claimed: deleting a file does not
contend for its content.

THE QUIET-EDITOR GAP, stated rather than papered over: a workspace acquires a footprint only
when its agent runs one of those commands. An agent that checks out, edits, and runs nothing
is invisible to the warning until it does. The warning therefore says what it knows ("as of
its last report"), and is a warning, never a refusal. -/
def footOf (ws : String) (now : Nat) (mine base : List (List String × Bytes)) : List Entry :=
  let (chg, add, _) := wsDiff mine base
  (chg ++ add).map fun p => ⟨wsId ws, now, pathStr p⟩

/-- **The footprint is what `status` reports.** Both sides are `wsDiff`'s changed and added
of the same two workspaces, so the warning and the status cannot disagree. -/
theorem footOf_eq_status (ws : String) (now : Nat) (mine base : List (List String × Bytes)) :
    (footOf ws now mine base).map (·.path)
      = ((wsDiff mine base).1 ++ (wsDiff mine base).2.1).map pathStr := by
  simp [footOf, List.map_map, Function.comp_def]

/-- Replace one workspace's claims, keeping every other workspace's, so a table is rewritten
by the workspace that reported and by nobody else. -/
def replace (es : List Entry) (ws : String) (fresh : List Entry) : List Entry :=
  es.filter (fun e => e.ws != wsId ws) ++ fresh

theorem replace_keeps_others (es : List Entry) (ws : String) (fresh : List Entry)
    (e : Entry) (h : e ∈ es) (hne : e.ws ≠ wsId ws) : e ∈ replace es ws fresh := by
  simp only [replace, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
  exact Or.inl ⟨h, hne⟩

/-! ## What the agent is told -/

/-- One line per other workspace, naming up to `cap` of the paths you both have. -/
def warnLines (cap : Nat) (overlaps : List (String × List String)) : List String :=
  overlaps.map fun (w, ps) =>
    let shown := ps.take cap
    let more := ps.length - shown.length
    let names := ", ".intercalate shown
    if more == 0 then s!"note: {w} has unlanded edits to {names} (as of its last report)"
    else s!"note: {w} has unlanded edits to {names} and {more} more (as of its last report)"

theorem warnLines_none (cap : Nat) : warnLines cap [] = [] := rfl

end Mochi.Impl.Agent.Overlap
