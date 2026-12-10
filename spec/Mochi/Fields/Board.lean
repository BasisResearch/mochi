import Mochi.Fields.Merge3

/-!
# C15d: the typed per-task merge of `coord/tasks.json`

The board is a JSON list of task objects written as
`json.dumps(d, indent=1, ensure_ascii=False) + "\n"`. Concurrent board edits by
different agents are the most common line conflict on Mochi's `main` (C27-P2:
several heads), though they rarely touch the same task. Read as fields, they
merge per task and per field, as C15c does for `lake-manifest.json`.

* **Reading** (`readBoard`): the file is split into tasks and each task into
  (field name, value) by the board's layout, keeping each value's raw text. It
  is kept only if printing it back gives the same bytes (`readBoard_print`), so
  the merge never changes how a value is written. A file in another layout is
  not read, and the lines merge stands.
* **Fields** (`fsOf`): key `[id]` is the task's presence; key `[id, name]` is
  the raw text of that field's value. The merge is C15c's three-way merge
  (`Merge3.docOf_hist3`): at each key, main's value where main changed it from
  the landing's base, else the workspace's. Both sides changing one key to
  different values is a conflict (`boardMerge_conflict`, `boardMerge_conflict_of`).
* **Order** (`mergeSeq`): the merged order of the surviving tasks (and of each
  task's fields) keeps main's order and the workspace's order as sublists
  (`mergeSeq_sub`, `mergeSeq_mem`), with main's items first at a shared place.
  If the two orders disagree (a side moved something), the merge declines.

`boardMerge_merged`: a merged board reads back as itself, its fields are the
three-way merge at every key, and it keeps both sides' task orders.

Brute force first: `tools/board_merge_check.py` (random boards and concurrent
edits by two agents, against an oracle on parsed JSON; mutants must fail).
-/

namespace Mochi.Fields.Board

open Mochi.Fields

/-- A task: its id's raw text, and its fields (name's raw text, value's raw text). -/
abbrev Task := String × List (String × String)
abbrev Board := List Task

/-! ## Printing and reading -/

def printTask (t : Task) : String :=
  " {\n" ++ ",\n".intercalate (t.2.map fun (n, v) => "  " ++ n ++ ": " ++ v) ++ "\n }"

/-- The board's bytes, as `json.dumps(d, indent=1, ensure_ascii=False) + "\n"` writes them. -/
def printBoard (b : Board) : String :=
  if b.isEmpty then "[]\n" else "[\n" ++ ",\n".intercalate (b.map printTask) ++ "\n]\n"

/-- The rest of a JSON string after its opening quote: (the string up to and
including its closing quote, what follows). -/
def scanStr : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: r => some (['"'], r)
  | '\\' :: c :: r => (scanStr r).map fun (s, t) => ('\\' :: c :: s, t)
  | c :: r => (scanStr r).map fun (s, t) => (c :: s, t)

/-- A field's first line `  "NAME": VALUE`: (name's raw text, the value's first line). -/
def fieldLine (l : String) : Option (String × String) :=
  match l.toList with
  | ' ' :: ' ' :: '"' :: r => do
    let (s, t) ← scanStr r
    match t with
    | ':' :: ' ' :: v => some (String.ofList ('"' :: s), String.ofList v)
    | _ => none
  | _ => none

/-- A value written on one line, as `json.dumps` writes a scalar or an empty
container: one string, a number, a literal, `[]` or `{}` (a separating comma
allowed after it). -/
def oneLine (v : String) : Bool :=
  let v := if v.endsWith "," then (v.dropEnd 1).toString else v
  match v.toList with
  | '"' :: r => match scanStr r with | some (_, []) => true | _ => false
  | _ => v == "true" || v == "false" || v == "null" || v == "[]" || v == "{}" ||
      (!v.isEmpty && v.all fun c => c.isDigit || c == '-' || c == '.' || c == 'e' || c == 'E' || c == '+')

/-- A value's first line opens a container that continues on the next lines. -/
def opens (v : String) : Bool := v.endsWith "[" || v.endsWith "{"

/-- A line that closes a field's container. -/
def closes (l : String) : Bool := l == "  ]" || l == "  ]," || l == "  }" || l == "  },"

/-- The tasks of the lines between `[` and `]`, each as its fields' (name, text
with the separating comma still on). `cur` is the task being read and whether
its last field's container is still open. -/
def splitTasks : List String → Option (List (List (String × String))) :=
  go [] none
where
  go (acc : List (List (String × String))) (cur : Option (List (String × String) × Bool)) :
      List String → Option (List (List (String × String)))
    | [] => if cur.isSome then none else some acc.reverse
    | l :: ls =>
      match cur with
      | none => if l == " {" then go acc (some ([], false)) ls else none
      | some (fs, false) =>
        if l == " }" || l == " }," then go (fs.reverse :: acc) none ls
        else match fieldLine l with
          | some (n, v) =>
            if opens v then go acc (some ((n, v) :: fs, true)) ls
            else if oneLine v then go acc (some ((n, v) :: fs, false)) ls
            else none
          | none => none
      | some (fs, true) =>
        match fs with
        | (n, v) :: rest =>
          if closes l then go acc (some ((n, v ++ "\n" ++ l) :: rest, false)) ls
          else if l.startsWith "   " then go acc (some ((n, v ++ "\n" ++ l) :: rest, true)) ls
          else none
        | [] => none

/-- Drop the separating commas: every field but the last ends with one. -/
def dropCommas : List (String × String) → Option (List (String × String))
  | [] => some []
  | [f] => some [f]
  | (n, v) :: f :: fs =>
    if v.endsWith "," then (dropCommas (f :: fs)).map ((n, (v.dropEnd 1).toString) :: ·) else none

def taskOf (fs : List (String × String)) : Option Task := do
  let fs ← dropCommas fs
  match fs.filter (·.1 == "\"id\"") with
  | [(_, i)] => some (i, fs)
  | _ => none

def namesNodup (b : Board) : Bool :=
  (b.map (·.1)).eraseDups.length == b.length &&
    b.all fun t => (t.2.map (·.1)).eraseDups.length == t.2.length

/-- The tasks of the board's bytes, by its layout (not yet checked). -/
def rawBoard (s : String) : Option Board :=
  if s == "[]\n" then some [] else do
    let ls := s.splitOn "\n"
    if ls.head? != some "[" || ls.getLast? != some "" || (ls.dropLast).getLast? != some "]" then none
    else
      let ts ← splitTasks ((ls.drop 1).dropLast.dropLast)
      ts.mapM taskOf

/-- The typed reading of the board's bytes: `none` unless it prints back as
the same bytes, with distinct ids and distinct field names per task. -/
def readBoard (s : String) : Option Board :=
  (rawBoard s).bind fun b => if printBoard b == s && namesNodup b then some b else none

/-- **A read board prints back as the bytes it was read from.** -/
theorem readBoard_print {s : String} {b : Board} (h : readBoard s = some b) : printBoard b = s := by
  unfold readBoard at h
  obtain ⟨b', -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1
  · cases h

/-! ## Fields -/

/-- The board's fields: `[id]` (presence) and `[id, name]` (the value's text). -/
def fsOf (b : Board) : Fs :=
  b.flatMap fun (i, fs) => ([i], "") :: fs.map fun (n, v) => ([i, n], v)

/-! ## Orders -/

/-- Main's order `h` and the workspace's `n`, merged: both kept as sublists,
main's first at a shared place; `none` if they disagree. -/
def mergeSeq : List String → List String → Option (List String)
  | [], n => some n
  | x :: h, [] => some (x :: h)
  | x :: h, y :: n =>
    if x = y then (mergeSeq h n).map (x :: ·)
    else if !(y :: n).contains x then (mergeSeq h (y :: n)).map (x :: ·)
    else if !(x :: h).contains y then (mergeSeq (x :: h) n).map (y :: ·)
    else none
termination_by h n => h.length + n.length

theorem mergeSeq_sub : ∀ {h n out : List String}, mergeSeq h n = some out →
    h.Sublist out ∧ n.Sublist out
  | [], n, out, e => by
    rw [mergeSeq] at e; cases e; exact ⟨List.nil_sublist _, List.Sublist.refl _⟩
  | x :: h, [], out, e => by
    rw [mergeSeq] at e; cases e; exact ⟨List.Sublist.refl _, List.nil_sublist _⟩
  | x :: h, y :: n, out, e => by
    rw [mergeSeq] at e
    split at e
    · rename_i hxy
      subst hxy
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨h1, h2⟩ := mergeSeq_sub hr
      exact ⟨h1.cons_cons _, h2.cons_cons _⟩
    · split at e
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨h1, h2⟩ := mergeSeq_sub hr
        exact ⟨h1.cons_cons _, h2.cons _⟩
      · split at e
        · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
          obtain ⟨h1, h2⟩ := mergeSeq_sub hr
          exact ⟨h1.cons _, h2.cons_cons _⟩
        · cases e
termination_by h n => h.length + n.length

theorem mergeSeq_mem : ∀ {h n out : List String}, mergeSeq h n = some out →
    ∀ z, z ∈ out ↔ z ∈ h ∨ z ∈ n
  | [], n, out, e => by
    rw [mergeSeq] at e; cases e; simp
  | x :: h, [], out, e => by
    rw [mergeSeq] at e; cases e; simp
  | x :: h, y :: n, out, e => by
    rw [mergeSeq] at e
    split at e
    · rename_i hxy
      subst hxy
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
      intro z
      have := mergeSeq_mem hr z
      simp only [List.mem_cons] at this ⊢
      grind
    · split at e
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
        intro z
        have := mergeSeq_mem hr z
        simp only [List.mem_cons] at this ⊢
        grind
      · split at e
        · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
          intro z
          have := mergeSeq_mem hr z
          simp only [List.mem_cons] at this ⊢
          grind
        · cases e
termination_by h n => h.length + n.length

/-! ## The merge -/

/-- What the typed merge of a board says. -/
inductive Verdict where
  | merged (out : Board)
  | conflict (ks : List Key)
  | declined
deriving Inhabited

/-- Both sides changed key `k`, to different values. -/
def bothB (b h n : Fs) (k : Key) : Bool :=
  dOf h k != dOf b k && dOf n k != dOf b k && dOf h k != dOf n k

/-- The three-way merge at a key: main's value where main changed it, else the workspace's. -/
def m3 (b h n : Fs) (k : Key) : Option Val := if dOf h k != dOf b k then dOf h k else dOf n k

/-- **The typed merge of a board**: base `b`, main `h`, workspace `n`. -/
def boardMerge (b h n : Board) : Verdict :=
  let fb := fsOf b; let fh := fsOf h; let fn := fsOf n
  let ks := keys3 fb fh fn
  let conf := ks.filter (bothB fb fh fn)
  if !conf.isEmpty then .conflict conf else
  let m := m3 fb fh fn
  let alive := fun (i : String) => (m [i]).isSome
  match mergeSeq ((h.map (·.1)).filter alive) ((n.map (·.1)).filter alive) with
  | none => .declined
  | some ids =>
    let names := fun (s : Board) (i : String) =>
      (((s.lookup i).getD []).map (·.1)).filter fun x => (m [i, x]).isSome
    match ids.mapM (fun i => (mergeSeq (names h i) (names n i)).map fun fo =>
        ((i, fo.filterMap fun x => (m [i, x]).map (x, ·)) : Task)) with
    | none => .declined
    | some out =>
      if (ks ++ keyList (fsOf out)).all (fun k => dOf (fsOf out) k == m k) &&
          readBoard (printBoard out) == some out
      then .merged out else .declined

/-- The typed merge of three board texts (`declined` if one does not read). -/
def boardMergeText (b h n : String) : Verdict :=
  match readBoard b, readBoard h, readBoard n with
  | some b, some h, some n => boardMerge b h n
  | _, _, _ => .declined

theorem lookup_mem_keyList : ∀ {fs : Fs} {k : Key} {v : Val}, fs.lookup k = some v → k ∈ keyList fs
  | [], _, _, h => by simp at h
  | (a, x) :: fs, k, v, h => by
    by_cases he : k = a
    · subst he; exact mem_keyList.2 ⟨(k, x), List.mem_cons_self .., rfl⟩
    · have : fs.lookup k = some v := by
        simpa [List.lookup, show (k == a) = false from by simpa using he] using h
      obtain ⟨e, he', hk⟩ := mem_keyList.1 (lookup_mem_keyList this)
      exact mem_keyList.2 ⟨e, List.mem_cons_of_mem _ he', hk⟩

theorem dOf_none_of_not_mem {fs : Fs} {k : Key} (hk : k ∉ keyList fs) : dOf fs k = none := by
  unfold dOf
  cases hl : fs.lookup k with
  | none => rfl
  | some v => exact absurd (lookup_mem_keyList hl) hk

theorem keys3_cover {b h n : Fs} {k : Key} (hk : k ∉ keys3 b h n) :
    dOf b k = none ∧ dOf h k = none ∧ dOf n k = none := by
  unfold keys3 at hk
  have nb : k ∉ keyList b := fun hm => hk (by
    obtain ⟨e, he, rfl⟩ := mem_keyList.1 hm
    exact mem_keyList.2 ⟨e, by simp [he], rfl⟩)
  have nh : k ∉ keyList h := fun hm => hk (by
    obtain ⟨e, he, rfl⟩ := mem_keyList.1 hm
    exact mem_keyList.2 ⟨e, by simp [he], rfl⟩)
  have nn : k ∉ keyList n := fun hm => hk (by
    obtain ⟨e, he, rfl⟩ := mem_keyList.1 hm
    exact mem_keyList.2 ⟨e, by simp [he], rfl⟩)
  exact ⟨dOf_none_of_not_mem nb, dOf_none_of_not_mem nh, dOf_none_of_not_mem nn⟩

theorem m3_eq_docOf (b h n : Fs) (k : Key) : m3 b h n k = docOf (hist3 b h n) k := by
  rw [Merge3.docOf_hist3]
  unfold m3
  by_cases hc : dOf h k = dOf b k
  · simp [hc]
  · simp [hc]

theorem mapM_fst_eq {f : String → Option Task} (hf : ∀ i t, f i = some t → t.1 = i) :
    ∀ {is : List String} {out : Board}, is.mapM f = some out → out.map (·.1) = is
  | [], out, h => by simp at h; subst h; rfl
  | i :: is, out, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, rest, hr, rfl⟩ := h
    simp only [List.map_cons, hf i t ht, mapM_fst_eq hf hr]

/-- **A merged board** reads back as itself; at every key its fields are the
three-way merge, which is the fields kind's merge of the two sides' edits
(`docOf (hist3 …)`); and it keeps main's and the workspace's orders of the
surviving tasks. -/
theorem boardMerge_merged {b h n out : Board} (e : boardMerge b h n = .merged out) :
    readBoard (printBoard out) = some out ∧
    (∀ k, dOf (fsOf out) k = docOf (hist3 (fsOf b) (fsOf h) (fsOf n)) k) ∧
    let alive := fun (i : String) => (docOf (hist3 (fsOf b) (fsOf h) (fsOf n)) [i]).isSome
    ((h.map (·.1)).filter alive).Sublist (out.map (·.1)) ∧
      ((n.map (·.1)).filter alive).Sublist (out.map (·.1)) := by
  unfold boardMerge at e
  simp only at e
  split at e
  · cases e
  · split at e
    · cases e
    · rename_i ids hids
      split at e
      · cases e
      · rename_i out' hout
        split at e
        · rename_i hc
          have he := Verdict.merged.inj e
          subst he
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
          obtain ⟨hall, hrd⟩ := hc
          have hdoc : ∀ k, dOf (fsOf out') k = m3 (fsOf b) (fsOf h) (fsOf n) k := by
            intro k
            by_cases hk : k ∈ keys3 (fsOf b) (fsOf h) (fsOf n) ++ keyList (fsOf out')
            · exact hall k hk
            · simp only [List.mem_append, not_or] at hk
              obtain ⟨n1, n2, n3⟩ := keys3_cover hk.1
              rw [dOf_none_of_not_mem hk.2]
              unfold m3; simp [n1, n2, n3]
          -- the ids are the merged order
          have hmap : out'.map (·.1) = ids := mapM_fst_eq (fun i t ht => by
            obtain ⟨fo, -, rfl⟩ := Option.map_eq_some_iff.1 ht; rfl) hout
          refine ⟨hrd, fun k => (hdoc k).trans (m3_eq_docOf _ _ _ k), ?_⟩
          simp only
          have halive : (fun i => (docOf (hist3 (fsOf b) (fsOf h) (fsOf n)) [i]).isSome) =
              (fun i => (m3 (fsOf b) (fsOf h) (fsOf n) [i]).isSome) := by
            funext i; rw [m3_eq_docOf]
          rw [halive, hmap]
          exact mergeSeq_sub hids
        · cases e

/-- **A conflict is only where both sides changed a field, differently.** -/
theorem boardMerge_conflict {b h n : Board} {ks : List Key} (e : boardMerge b h n = .conflict ks) :
    ks ≠ [] ∧ ∀ k ∈ ks, dOf (fsOf h) k ≠ dOf (fsOf b) k ∧ dOf (fsOf n) k ≠ dOf (fsOf b) k ∧
      dOf (fsOf h) k ≠ dOf (fsOf n) k := by
  unfold boardMerge at e
  simp only at e
  split at e
  · rename_i hc
    cases e
    refine ⟨by simpa using hc, fun k hk => ?_⟩
    have := (List.mem_filter.1 hk).2
    simp only [bothB, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · split at e
    · cases e
    · split at e
      · cases e
      · split at e <;> cases e

/-- **Every field both sides changed, differently, is reported.** -/
theorem boardMerge_conflict_of {b h n : Board} {k : Key}
    (h1 : dOf (fsOf h) k ≠ dOf (fsOf b) k) (h2 : dOf (fsOf n) k ≠ dOf (fsOf b) k)
    (h3 : dOf (fsOf h) k ≠ dOf (fsOf n) k) :
    ∃ ks, boardMerge b h n = .conflict ks ∧ k ∈ ks := by
  have hk : k ∈ keys3 (fsOf b) (fsOf h) (fsOf n) := by
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨n1, n2, -⟩ := keys3_cover hn
    exact h1 (n2.trans n1.symm)
  have hm : k ∈ (keys3 (fsOf b) (fsOf h) (fsOf n)).filter (bothB (fsOf b) (fsOf h) (fsOf n)) :=
    List.mem_filter.2 ⟨hk, by simp [bothB, h1, h2, h3]⟩
  refine ⟨_, ?_, hm⟩
  unfold boardMerge
  simp only
  have : ((keys3 (fsOf b) (fsOf h) (fsOf n)).filter (bothB (fsOf b) (fsOf h) (fsOf n))).isEmpty = false := by
    cases hl : (keys3 (fsOf b) (fsOf h) (fsOf n)).filter (bothB (fsOf b) (fsOf h) (fsOf n)) with
    | nil => rw [hl] at hm; cases hm
    | cons _ _ => rfl
  simp [this]

/-! ## Two appends to one text field (C15d-D1 (B))

The lead's choice: when both sides changed a field only by appending to the
base's text, the field merges as the base, then main's addition, then the
workspace's; any other edit of one field on both sides still conflicts. On the
raw text of a JSON string this is: the base's text without its closing quote is a
prefix of both sides' (escapes are per character, so the additions split at a
character), and the merge is that prefix, main's addition, the workspace's
addition and the closing quote. The merged board is read back as every merge is,
so the result is checked to be one JSON string. -/

/-- The merge of two appends to the string whose raw text is `b`. -/
def appendL (b h n : List Char) : Option (List Char) :=
  if b.head? == some '"' && b.getLast? == some '"' && h.getLast? == some '"' &&
      n.getLast? == some '"' && b.dropLast.isPrefixOf h.dropLast && b.dropLast.isPrefixOf n.dropLast &&
      h.dropLast != b.dropLast && n.dropLast != b.dropLast
  then some (h.dropLast ++ n.dropLast.drop b.dropLast.length ++ ['"']) else none

def appendM (b h n : Option Val) : Option Val :=
  match b, h, n with
  | some b, some h, some n => (appendL b.toList h.toList n.toList).map String.ofList
  | _, _, _ => none

theorem eq_dropLast_append {c : Char} : ∀ {l : List Char}, l.getLast? = some c → l = l.dropLast ++ [c]
  | [], h => by simp at h
  | [x], h => by simp at h; simp [h]
  | x :: y :: l, h => by
    have ih := eq_dropLast_append (l := y :: l) (by simpa [List.getLast?_cons_cons] using h)
    rw [List.dropLast_cons_cons, List.cons_append, ← ih]

/-- **The merged field starts with the base and has both additions, main's first.** -/
theorem appendL_spec {b h n v : List Char} (e : appendL b h n = some v) :
    ∃ B hs ns, b = B ++ ['"'] ∧ h = B ++ hs ++ ['"'] ∧ n = B ++ ns ++ ['"'] ∧ hs ≠ [] ∧ ns ≠ [] ∧
      v = B ++ hs ++ ns ++ ['"'] := by
  unfold appendL at e
  split at e
  · rename_i hc
    cases e
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.isPrefixOf_iff_prefix] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨-, hb⟩, hh⟩, hn⟩, ph⟩, pn⟩, nh⟩, nn⟩ := hc
    obtain ⟨hs, ehs⟩ := ph
    obtain ⟨ns, ens⟩ := pn
    refine ⟨b.dropLast, hs, ns, eq_dropLast_append hb, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ehs]; exact eq_dropLast_append hh
    · rw [ens]; exact eq_dropLast_append hn
    · rintro rfl; exact nh (by rw [← ehs]; simp)
    · rintro rfl; exact nn (by rw [← ens]; simp)
    · rw [← ehs, ← ens]; simp
  · cases e

/-- The field at `k` after both merges: the append merge where both sides changed it. -/
def fixA (b h n : Fs) (k : Key) : Option Val :=
  if bothB b h n k then appendM (dOf b k) (dOf h k) (dOf n k) else m3 b h n k

/-- **The typed merge of a board, with two appends to one field merged** (C15d-D1 (B)). -/
def boardMergeA (b h n : Board) : Verdict :=
  let fb := fsOf b; let fh := fsOf h; let fn := fsOf n
  let ks := keys3 fb fh fn
  let conf := ks.filter fun k => bothB fb fh fn k && (appendM (dOf fb k) (dOf fh k) (dOf fn k)).isNone
  if !conf.isEmpty then .conflict conf else
  let m := fixA fb fh fn
  let alive := fun (i : String) => (m [i]).isSome
  match mergeSeq ((h.map (·.1)).filter alive) ((n.map (·.1)).filter alive) with
  | none => .declined
  | some ids =>
    let names := fun (s : Board) (i : String) =>
      (((s.lookup i).getD []).map (·.1)).filter fun x => (m [i, x]).isSome
    match ids.mapM (fun i => (mergeSeq (names h i) (names n i)).map fun fo =>
        ((i, fo.filterMap fun x => (m [i, x]).map (x, ·)) : Task)) with
    | none => .declined
    | some out =>
      if (ks ++ keyList (fsOf out)).all (fun k => dOf (fsOf out) k == m k) &&
          readBoard (printBoard out) == some out
      then .merged out else .declined

def boardMergeAText (b h n : String) : Verdict :=
  match readBoard b, readBoard h, readBoard n with
  | some b, some h, some n => boardMergeA b h n
  | _, _, _ => .declined

/-- **A merged board, with appends**: it reads back as itself; at a key both
sides changed, its field is the append merge (`appendL_spec`), which exists;
at every other key it is the fields kind's merge (`docOf (hist3 …)`); and it
keeps main's and the workspace's orders of the surviving tasks. -/
theorem boardMergeA_merged {b h n out : Board} (e : boardMergeA b h n = .merged out) :
    readBoard (printBoard out) = some out ∧
    (∀ k, bothB (fsOf b) (fsOf h) (fsOf n) k = true →
      (appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k)).isSome ∧
      dOf (fsOf out) k = appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k)) ∧
    (∀ k, bothB (fsOf b) (fsOf h) (fsOf n) k = false →
      dOf (fsOf out) k = docOf (hist3 (fsOf b) (fsOf h) (fsOf n)) k) ∧
    let alive := fun (i : String) => (fixA (fsOf b) (fsOf h) (fsOf n) [i]).isSome
    ((h.map (·.1)).filter alive).Sublist (out.map (·.1)) ∧
      ((n.map (·.1)).filter alive).Sublist (out.map (·.1)) := by
  unfold boardMergeA at e
  simp only at e
  split at e
  · cases e
  · rename_i hconf
    split at e
    · cases e
    · rename_i ids hids
      split at e
      · cases e
      · rename_i out' hout
        split at e
        · rename_i hc
          have he := Verdict.merged.inj e
          subst he
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
          obtain ⟨hall, hrd⟩ := hc
          have hdoc : ∀ k, dOf (fsOf out') k = fixA (fsOf b) (fsOf h) (fsOf n) k := by
            intro k
            by_cases hk : k ∈ keys3 (fsOf b) (fsOf h) (fsOf n) ++ keyList (fsOf out')
            · exact hall k hk
            · simp only [List.mem_append, not_or] at hk
              obtain ⟨n1, n2, n3⟩ := keys3_cover hk.1
              rw [dOf_none_of_not_mem hk.2]
              unfold fixA bothB m3; simp [n1, n2, n3]
          -- a key both sides changed has an append merge (else it would conflict)
          have happ : ∀ k, bothB (fsOf b) (fsOf h) (fsOf n) k = true →
              (appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k)).isSome := by
            intro k hb
            have hk : k ∈ keys3 (fsOf b) (fsOf h) (fsOf n) := by
              refine Classical.byContradiction fun hn => ?_
              obtain ⟨n1, n2, n3⟩ := keys3_cover hn
              simp [bothB, n1, n2, n3] at hb
            cases ha : appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k) with
            | some _ => rfl
            | none =>
              exfalso
              have hm : k ∈ (keys3 (fsOf b) (fsOf h) (fsOf n)).filter fun k =>
                  bothB (fsOf b) (fsOf h) (fsOf n) k &&
                    (appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k)).isNone :=
                List.mem_filter.2 ⟨hk, by simp [hb, ha]⟩
              apply hconf
              cases hl : (keys3 (fsOf b) (fsOf h) (fsOf n)).filter fun k =>
                  bothB (fsOf b) (fsOf h) (fsOf n) k &&
                    (appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k)).isNone with
              | nil => rw [hl] at hm; cases hm
              | cons _ _ => rfl
          have hmap : out'.map (·.1) = ids := mapM_fst_eq (fun i t ht => by
            obtain ⟨fo, -, rfl⟩ := Option.map_eq_some_iff.1 ht; rfl) hout
          refine ⟨hrd, fun k hb => ⟨happ k hb, by rw [hdoc]; unfold fixA; simp [hb]⟩,
            fun k hb => by rw [hdoc, ← m3_eq_docOf]; unfold fixA; simp [hb], ?_⟩
          simp only
          rw [hmap]
          exact mergeSeq_sub hids
        · cases e

/-- **A conflict, with appends, is a field both sides changed, differently, and
not by two appends.** -/
theorem boardMergeA_conflict {b h n : Board} {ks : List Key} (e : boardMergeA b h n = .conflict ks) :
    ks ≠ [] ∧ ∀ k ∈ ks, dOf (fsOf h) k ≠ dOf (fsOf b) k ∧ dOf (fsOf n) k ≠ dOf (fsOf b) k ∧
      dOf (fsOf h) k ≠ dOf (fsOf n) k ∧ appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k) = none := by
  unfold boardMergeA at e
  simp only at e
  split at e
  · rename_i hc
    cases e
    refine ⟨by simpa using hc, fun k hk => ?_⟩
    have := (List.mem_filter.1 hk).2
    simp only [bothB, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · split at e
    · cases e
    · split at e
      · cases e
      · split at e <;> cases e

/-- **Any other edit of one field on both sides is reported.** -/
theorem boardMergeA_conflict_of {b h n : Board} {k : Key}
    (h1 : dOf (fsOf h) k ≠ dOf (fsOf b) k) (h2 : dOf (fsOf n) k ≠ dOf (fsOf b) k)
    (h3 : dOf (fsOf h) k ≠ dOf (fsOf n) k)
    (h4 : appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k) = none) :
    ∃ ks, boardMergeA b h n = .conflict ks ∧ k ∈ ks := by
  have hk : k ∈ keys3 (fsOf b) (fsOf h) (fsOf n) := by
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨n1, n2, -⟩ := keys3_cover hn
    exact h1 (n2.trans n1.symm)
  let P := fun k => bothB (fsOf b) (fsOf h) (fsOf n) k &&
    (appendM (dOf (fsOf b) k) (dOf (fsOf h) k) (dOf (fsOf n) k)).isNone
  have hm : k ∈ (keys3 (fsOf b) (fsOf h) (fsOf n)).filter P :=
    List.mem_filter.2 ⟨hk, by simp [P, bothB, h1, h2, h3, h4]⟩
  refine ⟨_, ?_, hm⟩
  unfold boardMergeA
  simp only
  have : ((keys3 (fsOf b) (fsOf h) (fsOf n)).filter P).isEmpty = false := by
    cases hl : (keys3 (fsOf b) (fsOf h) (fsOf n)).filter P with
    | nil => rw [hl] at hm; cases hm
    | cons _ _ => rfl
  simp only [P] at this
  simp [this] <;> rfl

/-! ## Checks -/

def dumpsA : String :=
  "[\n {\n  \"id\": \"A\",\n  \"state\": \"todo\",\n  \"dep\": [\n   \"x\"\n  ],\n  \"detail\": \"a\"\n },\n" ++
  " {\n  \"id\": \"B\",\n  \"state\": \"todo\",\n  \"crit\": false\n }\n]\n"

#guard (readBoard dumpsA).isSome
#guard (readBoard dumpsA).map printBoard == some dumpsA
#guard readBoard "[]\n" == some []
-- another layout is not read
#guard readBoard "[{\"id\": \"A\"}]\n" == none
#guard readBoard (dumpsA.replace "  \"state\"" "    \"state\"") == none
-- a duplicated id is not read
#guard readBoard ("[\n {\n  \"id\": \"A\"\n },\n {\n  \"id\": \"A\"\n }\n]\n") == none

def mainA : String := dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a | main\""
def mineB : String := dumpsA.replace "\"crit\": false" "\"crit\": true"
def mineA : String := dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a | mine\""
def mineNew : String := dumpsA.replace " },\n {\n  \"id\": \"B\"" " },\n {\n  \"id\": \"N\",\n  \"state\": \"todo\"\n },\n {\n  \"id\": \"B\""
def mainNew : String := dumpsA.replace " },\n {\n  \"id\": \"B\"" " },\n {\n  \"id\": \"M\",\n  \"state\": \"decide\"\n },\n {\n  \"id\": \"B\""

def mergedTxt (v : Verdict) : Option String := match v with | .merged o => some (printBoard o) | _ => none
def isConflict (v : Verdict) : Bool := match v with | .conflict _ => true | _ => false

-- different tasks: clean, both edits kept
#guard mergedTxt (boardMergeText dumpsA mainA mineB) ==
  some ((dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a | main\"").replace "\"crit\": false" "\"crit\": true")
-- the same field to different values: a conflict on that field only
#guard (match boardMergeText dumpsA mainA mineA with
  | .conflict ks => ks == [["\"A\"", "\"detail\""]] | _ => false)
-- two new tasks at the same place: both, main's first
#guard mergedTxt (boardMergeText dumpsA mainNew mineNew) ==
  some (dumpsA.replace " },\n {\n  \"id\": \"B\""
    " },\n {\n  \"id\": \"M\",\n  \"state\": \"decide\"\n },\n {\n  \"id\": \"N\",\n  \"state\": \"todo\"\n },\n {\n  \"id\": \"B\"")
-- the same edit on both sides: clean
#guard mergedTxt (boardMergeText dumpsA mainA mainA) == some mainA
-- a task deleted on main and edited in the workspace: not merged
def mainDelB : String := "[\n {\n  \"id\": \"A\",\n  \"state\": \"todo\",\n  \"dep\": [\n   \"x\"\n  ],\n  \"detail\": \"a\"\n }\n]\n"
#guard (match boardMergeText dumpsA mainDelB mineB with | .merged _ => false | _ => true)

-- C15d-D1 (B): two appends to one field merge, main's first
def mineA2 : String := dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a | mine\""
#guard mergedTxt (boardMergeAText dumpsA mainA mineA2) ==
  some (dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a | main | mine\"")
-- an escape in an addition stays whole
#guard mergedTxt (boardMergeAText dumpsA (dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a\\\"q\\\"\"")
    (dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a\\\\\"")) ==
  some (dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"a\\\"q\\\"\\\\\"")
-- a rewrite on one side and an append on the other still conflict
#guard isConflict (boardMergeAText dumpsA (dumpsA.replace "\"detail\": \"a\"" "\"detail\": \"z\"") mineA2)
-- a non-string field changed on both sides still conflicts
#guard isConflict (boardMergeAText dumpsA (dumpsA.replace "\"crit\": false" "\"crit\": true")
  (dumpsA.replace "\"crit\": false" "\"crit\": null"))
-- without appends, the merge is unchanged
#guard mergedTxt (boardMergeAText dumpsA mainNew mineNew) == mergedTxt (boardMergeText dumpsA mainNew mineNew)

end Mochi.Fields.Board
