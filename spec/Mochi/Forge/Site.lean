import Mochi.Forge.Fast
import Mochi.Impl.Agent.Cli

/-!
# C16: `mochi forge site`, everything the forge viewer shows

`docs/forge-ui-plan.md`. One answer for the viewer (and, through mochid,
C18, for live clients), computed from one load. The viewer renders it and
computes nothing: every field is a forge query with its specification here
or in `Forge/Fast.lean`.

GitHub parity:
* `bundle`: changes, files, conflicts and every live file's blame
  (`Fast.answerIx_eq`). The blame lines carry the text, so the README, the
  tree and the file view need nothing more.
* `historyOf`: per file, the landed changes that wrote it, in landing order
  (`mem_historyOf`).
* `diffOf`: per change and file it wrote, the lines of the change's own
  snapshot of the file, kept, added or removed (`diffOf_added`,
  `diffOf_removed`: added lines are the ones the change inserts, removed
  lines the ones it deletes). The order is the snapshot's serial order
  (`placeRun`), a display order.

Only Mochi:
* `landings`: every landing, in landing order, with the flags the landing
  engine recorded (`landings_sound`: `FlagsOK` when it landed) and the
  changes it had not seen that wrote what it read (`Engine.staleBy`).
* conflicts with every side (`Agent.sides`, `sides_sound`).
* `declsOf`: the declarations of `main`'s Lean files with what they use
  (`mem_declUses`: Lean's name resolution, `Search.Resolves`) and whether they
  use `sorry`.
* the obligation queue with holders (`Agent.queue`, `Agent/Queue.lean`).
* `progress`: per top-level directory, theorems, definitions and `sorry`s;
  and the declarations of the unverified shell (`spec/Main.lean`,
  `spec/Mogi.lean`, the TCB).

The answer is one JSON object (`siteJ`), and a client parses back exactly it
(`Json.parse_enc`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Fast (OwnerIx ownerIx answerIx)

/-! ## History -/

/-- The landed changes that wrote file `f`, in landing order. -/
def historyOf (S : List (Change R)) (M : List ChangeId) (f : Nat) : List ChangeId :=
  M.filter fun i => ((S.find? (·.id == i)).map fun c => decide (fileKey f ∈ c.writes)).getD false

theorem mem_historyOf {S : List (Change R)} {M : List ChangeId} {f i : Nat} (h : i ∈ historyOf S M f) :
    i ∈ M ∧ ∃ c ∈ S, c.id = i ∧ fileKey f ∈ c.writes := by
  unfold historyOf at h
  obtain ⟨hm, hw⟩ := List.mem_filter.1 h
  refine ⟨hm, ?_⟩
  cases hc : S.find? (·.id == i) with
  | none => rw [hc] at hw; cases hw
  | some c =>
    rw [hc] at hw
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at hw
    exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, hw⟩

/-! ## Diffs -/

inductive LineKind where
  | kept | added | removed
  deriving DecidableEq

def LineKind.name : LineKind → String
  | .kept => "kept" | .added => "added" | .removed => "removed"

/-- Change `c` inserts line `x` at key `p`. -/
def insB (c : Change R) (p : Path) (x : Nat) : Bool := (lopsAt c p).any fun o => o.id == x && isIns o

/-- Change `c` deletes line `x` at key `p`. -/
def delB (c : Change R) (p : Path) (x : Nat) : Bool := (lopsAt c p).any fun o => o.raw == .del x

/-- The lines change `c` inserts and deletes at key `p`, as sets. -/
def insSet (c : Change R) (p : Path) : Std.HashSet Nat :=
  ((lopsAt c p).filterMap fun o => if isIns o then some o.id else none).foldl (·.insert ·) {}

def delSet (c : Change R) (p : Path) : Std.HashSet Nat :=
  ((lopsAt c p).filterMap fun o => match o.raw with | .del x => some x | _ => none).foldl (·.insert ·) {}

theorem mem_fold_insert (l : List Nat) (x : Nat) : ∀ (s : Std.HashSet Nat), (l.foldl (·.insert ·) s).contains x = true → x ∈ l ∨ s.contains x = true := by
  induction l with
  | nil => intro s h; exact .inr h
  | cons y l ih =>
    intro s h
    rcases ih _ h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [Std.HashSet.contains_insert] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · exact .inr h

theorem insSet_sound {c : Change R} {p : Path} {x : Nat} (h : (insSet c p).contains x = true) : insB c p x = true := by
  rcases mem_fold_insert _ x _ h with h | h
  · obtain ⟨o, ho, hx⟩ := List.mem_filterMap.1 h
    unfold insB
    rw [List.any_eq_true]
    refine ⟨o, ho, ?_⟩
    split at hx
    · next hi => simp only [Option.some.injEq] at hx; simp [hx, hi]
    · cases hx
  · simp at h

theorem delSet_sound {c : Change R} {p : Path} {x : Nat} (h : (delSet c p).contains x = true) : delB c p x = true := by
  rcases mem_fold_insert _ x _ h with h | h
  · obtain ⟨o, ho, hx⟩ := List.mem_filterMap.1 h
    unfold delB
    rw [List.any_eq_true]
    refine ⟨o, ho, ?_⟩
    split at hx
    · next y hr => simp only [Option.some.injEq] at hx; subst hx; simp [hr]
    · cases hx
  · simp at h

/-- The lines of `c`'s own snapshot of file `f` (its past and itself), in
serial order, labelled: added by `c`, removed by `c`, or kept (live, from its
past). Lines already dead before `c` are left out. -/
def diffOf (S : List (Change R)) (c : Change R) (f : Nat) : Option (List (Nat × LineKind)) := do
  let p := fileKey f
  let past := S.filter fun d => d.id == c.id || reachB (depPairs S) c.id d.id
  let ops : List Lines.Op := past.flatMap fun d => lopsAt d p
  let st ← LinesS.placeRun ops []
  let ins := insSet c p
  let dels := delSet c p
  pure (st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none)

theorem diffOf_added {S : List (Change R)} {c : Change R} {f x : Nat} {ls : List (Nat × LineKind)}
    (h : diffOf S c f = some ls) (hx : (x, .added) ∈ ls) : insB c (fileKey f) x = true := by
  unfold diffOf at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · next st _ =>
    simp only [pure, Option.some.injEq] at h
    subst h
    obtain ⟨⟨y, live⟩, -, hy⟩ := List.mem_filterMap.1 hx
    by_cases hi : (insSet c (fileKey f)).contains y = true
    · simp only [hi, ↓reduceIte] at hy
      split at hy
      · simp only [Option.some.injEq, Prod.mk.injEq] at hy; exact hy.1 ▸ insSet_sound hi
      · cases hy
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hy
      split at hy
      · simp at hy
      · split at hy <;> simp at hy

theorem diffOf_removed {S : List (Change R)} {c : Change R} {f x : Nat} {ls : List (Nat × LineKind)}
    (h : diffOf S c f = some ls) (hx : (x, .removed) ∈ ls) : delB c (fileKey f) x = true := by
  unfold diffOf at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · next st _ =>
    simp only [pure, Option.some.injEq] at h
    subst h
    obtain ⟨⟨y, live⟩, -, hy⟩ := List.mem_filterMap.1 hx
    by_cases hi : (insSet c (fileKey f)).contains y = true
    · simp only [hi, ↓reduceIte] at hy
      split at hy <;> simp at hy
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hy
      split at hy
      · next hd => simp only [Option.some.injEq, Prod.mk.injEq] at hy; exact hy.1 ▸ delSet_sound hd
      · split at hy <;> simp at hy

/-! ## Landings -/

/-- Every landing in the replayed op log, with its flags. -/
def landings (s : IS) : List (ChangeId × List Flag) :=
  (List.range s.version).filterMap fun k => match s.log[k]? with
    | some e => match e.op with
      | .land i fs => some (i, fs)
      | _ => none
    | none => none

theorem landings_mem {is : IS} {s : State repoB} (H : Indexed.Rel is s) {i : ChangeId} {fs : List Flag}
    (h : (i, fs) ∈ landings is) : ∃ k, ∃ hk : k < s.log.length, s.log[k].op = .land i fs := by
  unfold landings at h
  obtain ⟨k, hk, he⟩ := List.mem_filterMap.1 h
  rw [List.mem_range, H.version] at hk
  obtain ⟨e, hke, hop, -⟩ := H.log k hk
  rw [hke] at he
  simp only at he
  split at he
  · next i' fs' hop' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨k, hk, hop ▸ hop'⟩
  · cases he

/-- **Every landing's flags were the spec's when it landed** (`FlagsOK` on
`main` as it was just before, with the store then). -/
theorem landings_sound {S : List (Change R)} {M : List ChangeId} {is : IS} (h : replay S M = .ok is)
    {i : ChangeId} {fs : List Flag} (hf : (i, fs) ∈ landings is) :
    ∃ c ∈ S, c.id = i ∧ ∃ S', S' <+: S ∧ c ∈ S' ∧ ∃ M', FlagsOK (⟨S', M'⟩ : Mochi.Repo R) c fs := by
  obtain ⟨s, H, I, E, hs, hm, -⟩ := replay_ok h
  obtain ⟨k, hk, hop⟩ := landings_mem H hf
  have hk' : k < s.abs.log.length := by simpa [State.abs] using hk
  have hop' : s.abs.log[k].op = .land i fs := by simp [State.abs, hop]
  obtain ⟨c, hc, hci, j, hj, S', hS', hcS, hok⟩ := Forge.Engine.recorded_flags gate.toExec E k hk' i fs hop'
  exact ⟨c, hs ▸ hc, hci, S', hs ▸ hS', hcS, _, hok⟩

/-! ## Conflict sides -/

theorem sides_sound {st : FState} {f : Tree.Inode} {i : ChangeId} {b : Bytes} (h : (i, b) ∈ sides st f) :
    ∃ c ∈ storeOf st, c.id = i ∧ c.id ∈ mainOf st ∧ fileKey f ∈ c.writes := by
  unfold sides at h
  obtain ⟨j, hj, hx⟩ := List.mem_filterMap.1 h
  obtain ⟨ls, -, hx⟩ := Option.map_eq_some_iff.1 hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  have hj := (List.mem_filter.1 hj).1
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj
  obtain ⟨hc, hw⟩ := List.mem_filter.1 hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨c, hc, rfl, hw.1, hw.2⟩

/-! ## Declarations -/

/-- A declaration of `main`, with the declarations it uses. -/
structure DeclRow where
  decl : Search.Decl
  hasSorry : Bool
  uses : List Search.Name

/-- With C9's index (`Search.Index.build`): the uses of declaration `i` are
`ix.uses i` (`Search.mem_uses`). -/
def declsOf (src : Search.Source) : List DeclRow :=
  let ix := Search.Index.build src
  let ds := src.decls
  (List.range ds.length).filterMap fun i => ds[i]?.map fun d =>
    ⟨d, decide (Search.HasSorry d), (ix.uses i).filterMap fun j => ds[j]?.map (·.name)⟩

/-- Each listed use is a `Search.Uses` edge (Lean's name resolution). -/
theorem mem_declUses {src : Search.Source} {r : DeclRow} (hr : r ∈ declsOf src) {n : Search.Name}
    (hn : n ∈ r.uses) : ∃ i j, src.decls[i]? = some r.decl ∧ Search.Uses src i j ∧
      (src.decls[j]?.map (·.name)) = some n := by
  unfold declsOf at hr
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hr
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨j, hj, hn⟩ := List.mem_filterMap.1 hn
  exact ⟨i, j, hd, (Search.mem_uses src i j).1 hj, hn⟩

/-! ## Progress -/

/-- The group of a path: its first two components, three under `spec/Mochi`. -/
def dirKey (p : List String) : List String :=
  if p.take 2 == ["spec", "Mochi"] then p.take 3 else p.take 2

def isThm (d : Search.Decl) : Bool := d.kind == "theorem" || d.kind == "lemma"

/-- Per top-level directory: (directory, theorems, other declarations, declarations using `sorry`). -/
def progress (rows : List DeclRow) : List (String × Nat × Nat × Nat) :=
  let dirs := (rows.map fun r => (dirKey r.decl.path).foldl (fun a b => if a.isEmpty then b else a ++ "/" ++ b) "").eraseDups
  dirs.map fun dir =>
    let rs := rows.filter fun r => (dirKey r.decl.path).foldl (fun a b => if a.isEmpty then b else a ++ "/" ++ b) "" == dir
    (dir, (rs.filter (isThm ·.decl)).length, (rs.filter (!isThm ·.decl)).length, (rs.filter (·.hasSorry)).length)

/-- The unverified shell (the TCB): its files' declarations. Superseded by `tcbShell`, which
reads the list from `docs/TCB.md`. -/
def shellFiles : List (List String) := [["spec", "Main.lean"], ["spec", "Mogi.lean"]]

/-- Where the trusted base is listed. -/
def tcbDoc : List String := ["docs", "TCB.md"]

def lineStr (b : Bytes) : String := (String.ofList (b.map fun x => Char.ofNat x.toNat)).trimAscii.toString

/-- The entries of the first fenced block opened by a line "```tcb-files": its non-blank lines
not starting with `#`, up to the closing fence. -/
def tcbEntries (ls : List String) : List String :=
  ((ls.dropWhile (· != "```tcb-files")).drop 1).takeWhile (· != "```") |>.filter fun l =>
    !l.isEmpty && !l.startsWith "#"

/-- A file matches an entry: the same path, or under the entry's directory (ending in `/`). -/
def tcbMatch (e : String) (p : List String) : Bool :=
  if e.endsWith "/" then
    let d := (e.splitOn "/").filter (!·.isEmpty)
    p.take d.length == d && p.length > d.length
  else p == e.splitOn "/"

/-- Lines as `wc -l` counts them: an empty last line (after the final newline) is not one. -/
def lineCount (ls : List (Nat × Bytes)) : Nat :=
  match ls.getLast? with
  | some (_, b) => if b.isEmpty then ls.length - 1 else ls.length
  | none => 0

/-- The trusted base's files on `main`: every file of `files` that an entry of `docs/TCB.md`'s
`tcb-files` block names, in entry order, each once, with its line count. -/
def tcbFiles (files : List Search.File) : List (List String × Nat) :=
  match files.find? (·.1 == tcbDoc) with
  | none => []
  | some (_, lines) =>
    let es := tcbEntries (lines.map fun (_, b) => lineStr b)
    let hits := es.flatMap fun e => (files.filter fun f => tcbMatch e f.1).map fun f => (f.1, lineCount f.2)
    hits.foldl (fun acc h => if acc.any (·.1 == h.1) then acc else acc ++ [h]) []

def strsJ (p : List String) : J := .arr (p.map .str)
def nameJ (n : Search.Name) : J := .str (".".intercalate n)
def flagJ (f : Flag) : J := .str (flagName f)

/-- The shell rows of the Proofs tab: each trusted file with its lines and declarations. -/
def tcbShell (src : Search.Source) (rows : List DeclRow) : List J :=
  (tcbFiles src.files).map fun (p, n) => J.obj [("path", strsJ p), ("lines", .num n),
    ("decls", .num (rows.filter (·.decl.path == p)).length)]

/-! ## The answer -/

def lineTextOf (st : FState) (x : Nat) : String := Api.lineText (fun y => st.texts[y]?.map (·.toList)) x

/-- `mochi forge site`. -/
def siteJ (st : FState) : J :=
  let src := srcOfF st
  let S := storeOf st
  let M := mainOf st
  let bundle := Wire.toJ (answerIx src (ownerIx src) .bundle)
  let liveFiles := (files src).getD []
  let hist := liveFiles.map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("changes", .arr ((historyOf S M f).map .num))]
  let diffs := (S.filter fun c => decide (c.id ∈ M)).map fun c =>
    J.obj [("change", .num c.id), ("files", .arr (((Agent.keys c).filterMap fun k => match k with
      | ["f", n] => n.toNat?.bind fun f => (diffOf S c f).map fun ls =>
          J.obj [("inode", .num f), ("path", match Api.pathOf src f with | some p => strsJ p | none => .null),
            ("lines", .arr (ls.map fun (x, k) => J.obj [("id", .num x), ("kind", .str k.name),
              ("text", .str (lineTextOf st x))]))]
      | _ => none)))]
  let tl := match replay S M with
    | .error _ => J.null
    | .ok is => .arr ((landings is).map fun (i, fs) =>
      let before := M.takeWhile (· != i)
      let c? := S.find? (·.id == i)
      J.obj [("change", .num i), ("flags", .arr (fs.map flagJ)),
        ("reads", .arr ((c?.map (·.reads)).getD [] |>.map fun p => .str (showKey src p))),
        ("stale", match c? with
          | some c => .arr ((staleBy S before c).map fun (j, ps) => J.obj [("change", .num j),
              ("paths", .arr (ps.map fun p => .str (showKey src p)))])
          | none => .arr [])])
  let sideJ := (conflictFiles st).map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("sides", .arr ((sides st f).map fun (i, b) => J.obj [("change", .num i),
      ("text", .str (Api.lineText (fun _ => some b) 0))]))]
  let rows := declsOf (Search.fastSource st st.headView)
  let declsJ := rows.map fun r => J.obj [("name", nameJ r.decl.name), ("kind", .str r.decl.kind),
    ("path", strsJ r.decl.path), ("line", .num r.decl.line), ("sorry", .bool r.hasSorry),
    ("uses", .arr (r.uses.map nameJ))]
  let obl := (queue st).map fun (k, d, h) => J.obj [("id", .str k), ("decl", .str d.id),
    ("path", strsJ d.path), ("line", .num d.line), ("holder", holderJ h)]
  let prog := (progress rows).map fun (dir, t, o, s) => J.obj [("dir", .str dir), ("theorems", .num t),
    ("other", .num o), ("sorry", .num s)]
  let shell := tcbShell (Search.fastSource st st.headView) rows
  .obj [("bundle", bundle), ("history", .arr hist), ("diffs", .arr diffs), ("landings", tl),
    ("conflictSides", .arr sideJ), ("decls", .arr declsJ), ("obligations", .arr obl),
    ("progress", .obj [("dirs", .arr prog), ("shell", .arr shell)])]

/-- What `mochi forge site` prints for a loaded state. -/
def serveSite (st : FState) : List Action := [say (String.ofList ((siteJ st).enc ++ ['\n']))]

/-- `mochi forge site` through the checkpoint path (as `Fast.serveC`). -/
def serveSiteC (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => (serveSite st).map .act

/-- A client parses back exactly the answer. -/
theorem site_parses (st : FState) : parse (siteJ st).enc = some (siteJ st) := parse_enc _

end Mochi.Forge.Site
