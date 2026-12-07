import Mochi.Spec.History

/-!
# Read sets from the kernel's record of file opens

`tools/linux/mochi-reads` (fanotify) writes one line per open or read of a path
under a root: `<pid> <o|r> <f|d> <absolute path>`. `readSet root mochiPids log`
is the read set of the workspace at `root`: the workspace-relative path of every
file (`f`) that some process other than `mochi` itself opened or read, without
`.mochi`/`.git` internals, each once.

It over-approximates what the agent's change depends on (a file opened only to
write it counts as read), which can only add stale flags, never hide one.

Proved: a path is in the read set iff some line of the log is a file event of a
process not in `mochiPids`, under `root`, outside the internals, with that
relative path (`mem_readSet`).
-/

namespace Mochi.Impl.ReadCapture

open Mochi (Path)

/-- One line of the capture log. -/
structure Event where
  pid : Nat
  kind : Char     -- 'o' opened, 'r' read
  ftype : Char    -- 'f' file, 'd' directory
  path : String

def parseLine (l : String) : Option Event :=
  match l.splitOn " " with
  | pid :: kind :: ft :: rest =>
    match pid.toNat?, kind.toList, ft.toList with
    | some n, [k], [t] => some ⟨n, k, t, " ".intercalate rest⟩
    | _, _, _ => none
  | _ => none

/-- The workspace-relative components of `p` if it is strictly under `root`. -/
def relative (root p : String) : Option Path :=
  if (root ++ "/").isPrefixOf p then
    let comps := ((p.drop (root.length + 1)).toString.splitOn "/").filter (· ≠ "")
    if comps = [] then none else some comps
  else none

/-- Version-control internals, never part of a read set. -/
def internal (q : Path) : Bool :=
  match q with
  | c :: _ => c == ".git" || (".mochi".isPrefixOf c)
  | [] => true

/-- The path an event contributes, if any. -/
def contrib (root : String) (mochiPids : List Nat) (e : Event) : Option Path :=
  if e.ftype = 'f' ∧ e.pid ∉ mochiPids then
    match relative root e.path with
    | some q => if internal q then none else some q
    | none => none
  else none

def readSet (root : String) (mochiPids : List Nat) (log : String) : List Path :=
  ((log.splitOn "\n").filterMap parseLine |>.filterMap (contrib root mochiPids)).eraseDups

theorem mem_eraseDups {α} [BEq α] [LawfulBEq α] {l : List α} {a : α} : a ∈ l.eraseDups ↔ a ∈ l := by
  simp

/-- The read set is exactly the paths some log line contributes. -/
theorem mem_readSet {root : String} {pids : List Nat} {log : String} {q : Path} :
    q ∈ readSet root pids log ↔
      ∃ l ∈ log.splitOn "\n", ∃ e, parseLine l = some e ∧ contrib root pids e = some q := by
  simp only [readSet, mem_eraseDups, List.mem_filterMap]
  exact ⟨fun ⟨e, ⟨l, hl, hp⟩, hc⟩ => ⟨l, hl, e, hp, hc⟩, fun ⟨l, hl, e, hp, hc⟩ => ⟨e, ⟨l, hl, hp⟩, hc⟩⟩

/-- And every path in it is a file, opened by a process other than `mochi`, under the root,
outside the internals. -/
theorem readSet_sound {root : String} {pids : List Nat} {log : String} {q : Path}
    (h : q ∈ readSet root pids log) :
    ∃ e : Event, e.ftype = 'f' ∧ e.pid ∉ pids ∧ relative root e.path = some q ∧ internal q = false := by
  obtain ⟨_, _, e, _, hc⟩ := mem_readSet.1 h
  refine ⟨e, ?_⟩
  unfold contrib at hc
  split at hc
  · rename_i hf
    split at hc
    · rename_i q' hr
      split at hc
      · cases hc
      · rename_i hi
        cases hc
        exact ⟨hf.1, hf.2, hr, by simpa using hi⟩
    · cases hc
  · cases hc

end Mochi.Impl.ReadCapture
