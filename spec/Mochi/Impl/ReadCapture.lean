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

A landing uses `sliceReadSet`: `readSet` of only the lines after the
workspace's start mark and before the landing's barrier. Proved: it is exactly
the paths read in that slice (`mem_sliceReadSet`), the slice is the unique one
the marks determine (`slice_isSlice`, `isSlice_unique`), and it is contained in
the whole-log read set (`sliceReadSet_sub`). Brute-forced first:
`tools/read_slice_check.py`.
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

/-! ## The slice of one landing (read-slice)

A workspace's reads for a landing are those after its start mark and before
the landing's barrier, not the whole log. The marks are log lines of `mochi`'s
own opens: `workspace new` writes `.mochi/created` (and records it in
`.mochi/start`); a landing that lands records its barrier there
(`Agent.checkoutActs`, `Agent.landWith`). So a reused workspace or one that
lands twice no longer carries reads already accounted for. -/

/-- The parsed log. -/
def events (log : String) : List Event := (log.splitOn "\n").filterMap parseLine

/-- `e` is `mochi`'s open of the file `m` (workspace-relative) under `root`. -/
def isMark (root : String) (mochiPids : List Nat) (m : String) (e : Event) : Bool :=
  e.ftype == 'f' && decide (e.pid ∈ mochiPids) && e.path == root ++ "/" ++ m

/-- The events strictly after the last start mark (all of them if there is none
or no start) among those strictly before the first barrier mark. -/
def slice (root : String) (mochiPids : List Nat) (start : Option String) (barrier : String)
    (es : List Event) : List Event :=
  let t := es.takeWhile fun e => !isMark root mochiPids barrier e
  match start with
  | none => t
  | some m => (t.reverse.takeWhile fun e => !isMark root mochiPids m e).reverse

/-- The read set of one landing: `readSet` of the slice. -/
def sliceReadSet (root : String) (mochiPids : List Nat) (start : Option String) (barrier log : String) :
    List Path :=
  ((slice root mochiPids start barrier (events log)).filterMap (contrib root mochiPids)).eraseDups

/-- The slice, declaratively: `es = pre ++ s ++ post`, where `post` begins at the
first barrier mark (or is empty, if there is none), and `pre` ends at the last
start mark before it (or is empty, if there is none). -/
def IsSlice (B S : Event → Bool) (es s : List Event) : Prop :=
  ∃ pre post, es = pre ++ s ++ post ∧ (∀ e ∈ pre ++ s, B e = false) ∧
    (post = [] ∨ ∃ b r, post = b :: r ∧ B b = true) ∧
    (∀ e ∈ s, S e = false) ∧ (pre = [] ∨ ∃ p, pre.getLast? = some p ∧ S p = true)

/-- The start predicate: no start means nothing is a start mark. -/
def startMark (root : String) (mochiPids : List Nat) : Option String → Event → Bool
  | none, _ => false
  | some m, e => isMark root mochiPids m e

theorem takeWhile_eq_of {α} {p : α → Bool} {a b : List α} (ha : ∀ x ∈ a, p x = true)
    (hb : b = [] ∨ ∃ h t, b = h :: t ∧ p h = false) : (a ++ b).takeWhile p = a := by
  induction a with
  | nil => rcases hb with rfl | ⟨h, t, rfl, hh⟩ <;> simp [*]
  | cons x a ih =>
    simp only [List.cons_append, List.takeWhile, ha x (by simp)]
    rw [ih fun y hy => ha y (by simp [hy])]

theorem takeWhile_true' {α} (l : List α) : l.takeWhile (fun _ => true) = l := by
  simpa using takeWhile_eq_of (p := fun _ => true) (a := l) (b := []) (fun _ _ => rfl) (.inl rfl)

theorem of_mem_takeWhile {α} {p : α → Bool} {l : List α} {x : α} (h : x ∈ l.takeWhile p) : p x = true :=
  List.all_eq_true.1 List.all_takeWhile x h

theorem slice_eq (root : String) (pids : List Nat) (start : Option String) (barrier : String)
    (es : List Event) :
    slice root pids start barrier es =
      ((es.takeWhile fun e => !isMark root pids barrier e).reverse.takeWhile
        fun e => !startMark root pids start e).reverse := by
  cases start with
  | none => simp [slice, startMark, takeWhile_true']
  | some m => simp [slice, startMark]

/-- `slice` is the slice. -/
theorem slice_isSlice (root : String) (pids : List Nat) (start : Option String) (barrier : String)
    (es : List Event) :
    IsSlice (isMark root pids barrier) (startMark root pids start) es (slice root pids start barrier es) := by
  rw [slice_eq]
  generalize hB : (fun e => !isMark root pids barrier e) = nB
  generalize hS : (fun e => !startMark root pids start e) = nS
  let t := es.takeWhile nB
  let r := t.reverse
  refine ⟨(r.dropWhile nS).reverse, es.dropWhile nB, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := List.takeWhile_append_dropWhile (p := nB) (l := es)
    have h2 := List.takeWhile_append_dropWhile (p := nS) (l := r)
    have : t = (r.dropWhile nS).reverse ++ (r.takeWhile nS).reverse := by
      rw [← List.reverse_append, h2]; simp [r]
    rw [← this]; exact h1.symm
  · intro e he
    have : e ∈ t := by
      have h2 := List.takeWhile_append_dropWhile (p := nS) (l := r)
      have ht : t = ((r.takeWhile nS) ++ (r.dropWhile nS)).reverse := by rw [h2]; simp [r]
      rw [ht, List.reverse_append]
      simpa [or_comm] using he
    have := of_mem_takeWhile this
    subst hB; simpa using this
  · cases h : es.dropWhile nB with
    | nil => exact .inl rfl
    | cons b r' =>
      refine .inr ⟨b, r', rfl, ?_⟩
      have := List.head_dropWhile_not nB (l := es) (by simp [h])
      subst hB; simpa [h] using this
  · intro e he
    have := of_mem_takeWhile (List.mem_reverse.1 he)
    subst hS; simpa using this
  · cases h : r.dropWhile nS with
    | nil => exact .inl (by simp)
    | cons p r' =>
      refine .inr ⟨p, by simp [List.getLast?_reverse], ?_⟩
      have := List.head_dropWhile_not nS (l := r) (by simp [h])
      subst hS; simpa [h] using this

/-- And the only one: the slice is determined by the marks. -/
theorem isSlice_unique {B S : Event → Bool} {es s : List Event} (h : IsSlice B S es s) :
    s = ((es.takeWhile fun e => !B e).reverse.takeWhile fun e => !S e).reverse := by
  obtain ⟨pre, post, rfl, hB, hpost, hS, hpre⟩ := h
  have h1 : (pre ++ s ++ post).takeWhile (fun e => !B e) = pre ++ s :=
    takeWhile_eq_of (fun x hx => by simp [hB x hx])
      (by rcases hpost with rfl | ⟨b, r, rfl, hb⟩ <;> simp [*])
  have h2 : (s.reverse ++ pre.reverse).takeWhile (fun e => !S e) = s.reverse :=
    takeWhile_eq_of (fun x hx => by simp [hS x (List.mem_reverse.1 hx)])
      (by
        rcases hpre with rfl | ⟨p, hp, hsp⟩
        · simp
        · refine .inr ⟨p, (pre.reverse.drop 1), ?_, by simp [hsp]⟩
          rw [List.getLast?_eq_head?_reverse] at hp
          cases hr : pre.reverse with
          | nil => simp [hr] at hp
          | cons x t => simp [hr] at hp; simp [hp])
  rw [h1, List.reverse_append, h2, List.reverse_reverse]

/-- The read set of a landing is exactly the paths read in its slice (sound:
each path read there is in it; precise: nothing else is). -/
theorem mem_sliceReadSet {root : String} {pids : List Nat} {start : Option String} {barrier log : String}
    {q : Path} :
    q ∈ sliceReadSet root pids start barrier log ↔
      ∃ s, IsSlice (isMark root pids barrier) (startMark root pids start) (events log) s ∧
        ∃ e ∈ s, contrib root pids e = some q := by
  constructor
  · intro h
    simp only [sliceReadSet, mem_eraseDups, List.mem_filterMap] at h
    exact ⟨_, slice_isSlice .., h⟩
  · rintro ⟨s, hs, he⟩
    have := isSlice_unique hs
    rw [← slice_eq] at this
    subst this
    simpa [sliceReadSet, List.mem_filterMap] using he

/-- Every path in it is a file opened, between the marks, by a process other
than `mochi`, under the root, outside the internals. -/
theorem sliceReadSet_sound {root : String} {pids : List Nat} {start : Option String} {barrier log : String}
    {q : Path} (h : q ∈ sliceReadSet root pids start barrier log) :
    ∃ e ∈ slice root pids start barrier (events log),
      e.ftype = 'f' ∧ e.pid ∉ pids ∧ relative root e.path = some q ∧ internal q = false := by
  simp only [sliceReadSet, mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨e, he, hc⟩ := h
  refine ⟨e, he, ?_⟩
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

/-- It only drops reads: it is contained in the whole-log `readSet`. -/
theorem sliceReadSet_sub {root : String} {pids : List Nat} {start : Option String} {barrier log : String}
    {q : Path} (h : q ∈ sliceReadSet root pids start barrier log) : q ∈ readSet root pids log := by
  simp only [sliceReadSet, mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨e, he, hc⟩ := h
  have he' : e ∈ events log := by
    rw [slice_eq] at he
    exact List.takeWhile_subset _ (List.mem_reverse.1 (List.takeWhile_subset _ (List.mem_reverse.1 he)))
  simp only [events, List.mem_filterMap] at he'
  obtain ⟨l, hl, hp⟩ := he'
  exact mem_readSet.2 ⟨l, hl, e, hp, hc⟩

end Mochi.Impl.ReadCapture
