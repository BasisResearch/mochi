import Mochi.Fields.Resolve
import Mochi.Fields.Merge3

/-!
# C15c (b2): the client's typed follow-up resolve

C15c-D1 (b2), chosen by the lead on 2026-12-10; route (A) of C15c-D2. When a
text-mode `mochi land --remote` is flagged only for line conflicts on typed
files (`lean-toolchain`, `lake-manifest.json`) and every side of each such file
reads to the same fields as the workspace's own (identical bumps, the conflict
C15c is about), the client resolves it as an agent would by hand: `refresh`,
write its own files back, `resolve F<n>… L<c>`. The server is not changed.
The shell (`Main.lean`, `typedFollowUp`) sends the requests and writes the
planned files; this file is the pure part.

* Sides route (in use): `worthAsking`, `textConflicts`, `landedChange` read
  the text reply; a temporary checkout of `main` writes every side under
  `.mochi/conflicts/`; `planSides` keeps the workspace's own bytes when they and
  every side read to the same fields. `planSides_spec`: exactly the conflicted
  paths are written, each with the workspace's own bytes, which read to the same
  document as every side. `planSides_merge`: for any two sides and any base,
  the field merge (`docOf (hist3 …)`) is the written file's document
  (`Merge3.docOf_hist3_same`).
* Reply route (for C15c-D2 (B)): `landOf`, `fileIds`, `plan`, with
  `plan_paths`, `plan_reads`, `plan_mine`, works from the landing's JSON reply
  (`field_merged`), which handles any clean field merge, not only identical
  sides. It needs the server's retried reply to carry the field report
  (C15c-R2); until then the shell does not use it.
-/

namespace Mochi.Fields.ResolvePlan

open Mochi.Forge.Json Mochi.Impl.Agent Mochi.Fields Mochi.Fields.Resolve

/-! ## Reading replies -/

def get (j : J) (k : String) : Option J :=
  match j with
  | .obj kvs => kvs.lookup k
  | _ => none

def strOf : J → Option String
  | .str s => some s
  | _ => none

def arrOf : Option J → Option (List J)
  | some (.arr xs) => some xs
  | _ => none

def emptyArr (j : J) (k : String) : Bool :=
  match get j k with
  | some (.arr []) => true
  | _ => false

def pathOf (s : String) : List String := s.splitOn "/"

def isTyped (s : String) : Bool := (typedKind (pathOf s)).isSome || isBoard (pathOf s)

/-- The paths a text land reply says merge cleanly by field (`field merge: P …`, C15d). -/
def textMerges (out : String) : List String :=
  (out.splitOn "\n").filterMap fun l =>
    if l.startsWith "field merge: " && l.endsWith " merges cleanly by field" then
      some (((l.drop 13).toString.dropEnd 24).toString) else none

/-- The conflicted paths a text land reply lists (`conflicted: P`). -/
def textConflicts (out : String) : List String :=
  (out.splitOn "\n").filterMap fun l =>
    if l.startsWith "conflicted: " then some (l.drop 12).toString else none

/-- Worth fetching the JSON reply: some conflicts, all on typed paths. -/
def worthAsking (out : String) : Bool :=
  let cs := textConflicts out
  !cs.isEmpty && cs.all isTyped

/-- What the client needs from a qualifying land reply. -/
structure Land where
  change : Nat
  conflicts : List String
  texts : List (List String × String)
  deriving DecidableEq, Repr

def parseJ (s : String) : Option J := parse s.trimAscii.toString.toList

/-- A land JSON reply that the typed follow-up may resolve. -/
def landOf (j : J) : Option Land := do
  let .num c ← get j "change" | none
  let flags ← arrOf (get j "flags")
  guard (flags.map strOf == [some "conflicted"])
  let cs ← (← arrOf (get j "conflicts")).mapM strOf
  guard (!cs.isEmpty && cs.all isTyped)
  guard (["stale", "field_conflicts", "field_unparsed", "decl_stale", "dropped", "tree_conflicts"].all
    (emptyArr j))
  let .bool true ← (get j "gate").bind (get · "ok") | none
  let ms ← arrOf (get j "field_merged")
  let texts ← ms.mapM fun m => do
    let p ← (get m "path").bind strOf
    let t ← (get m "text").bind strOf
    pure (pathOf p, t)
  pure ⟨c, cs, texts⟩

/-- The open file items of `mochi conflicts --json` at the given paths: exactly
one per path, in the paths' order. -/
def fileIds (j : J) (ps : List String) : Option (List String) := do
  let items ← arrOf (get j "items")
  let files := items.filterMap fun it =>
    match (get it "kind").bind strOf, (get it "open"), (get it "path").bind strOf,
        (get it "id").bind strOf with
    | some "file", some (.bool true), some p, some i => some (p, i)
    | _, _, _, _ => none
  ps.mapM fun p =>
    match files.filter (·.1 == p) with
    | [(_, i)] => some i
    | _ => none

/-! ## What to write -/

/-- Two field lists denote the same document. -/
def sameDoc (a b : Fs) : Bool := (a.map (·.1) ++ b.map (·.1)).all fun k => a.lookup k == b.lookup k

theorem sameDoc_dOf {a b : Fs} (h : sameDoc a b = true) : dOf a = dOf b := by
  funext k
  unfold dOf
  by_cases hk : k ∈ a.map (·.1) ++ b.map (·.1)
  · simpa using (List.all_eq_true.1 h) k hk
  · simp only [List.mem_append, not_or] at hk
    rw [lookup_none hk.1, lookup_none hk.2]

/-- The bytes to write at `p`: the workspace's own when they read to the same
fields as the merged bytes `b`, else `b`; nothing if `b` does not read back. -/
def choose (p : List String) (mine : Option (List UInt8)) (b : List UInt8) : Option (List UInt8) :=
  match typedFields p b with
  | none => none
  | some fb =>
    match mine with
    | some m =>
      match typedFields p m with
      | some fm => if sameDoc fm fb then some m else some b
      | none => some b
    | none => some b

/-- The files the follow-up writes, given the workspace's files as it landed. -/
def plan (l : Land) (files : List (List String × List UInt8)) : Option (List (List String × List UInt8)) := do
  let w ← resolution (l.conflicts.map pathOf) l.texts
  w.mapM fun x => (choose x.1 (files.lookup x.1) x.2).map (x.1, ·)

/-- The ids the follow-up resolves: the file items, then the landing. -/
def resolveIds (l : Land) (fids : List String) : List String := fids ++ [s!"L{l.change}"]

theorem mapM_fst {w : List (List String × List UInt8)} {f : List String → List UInt8 → Option (List UInt8)}
    {w' : List (List String × List UInt8)} (h : w.mapM (fun x => (f x.1 x.2).map (x.1, ·)) = some w') :
    w'.map (·.1) = w.map (·.1) ∧ ∀ q ∈ w', ∃ b, (q.1, b) ∈ w ∧ f q.1 b = some q.2 := by
  induction w generalizing w' with
  | nil => simp at h; subst h; simp
  | cons e w ih =>
    obtain ⟨p, b⟩ := e
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, ⟨y, hy, rfl⟩, rest, hr, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hr
    refine ⟨by simp [h1], ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨b, by simp, hy⟩
    · obtain ⟨b', hb', hf⟩ := h2 q hq
      exact ⟨b', List.mem_cons_of_mem _ hb', hf⟩

/-- **Exactly the conflicted paths are written.** -/
theorem plan_paths {l : Land} {files} {w'} (h : plan l files = some w') :
    w'.map (·.1) = l.conflicts.map pathOf := by
  unfold plan at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, hm⟩ := h
  rw [(mapM_fst (f := fun p b => choose p (files.lookup p) b) hm).1, resolution_paths hw]

/-- **Each written file reads back to the merged text's fields.** It reads,
as the landing reads typed files, to the same document as the text the reply
offered for that path. -/
theorem plan_reads {l : Land} {files} {w'} (h : plan l files = some w') {p : List String} {b : List UInt8}
    (hm : (p, b) ∈ w') :
    ∃ t, l.texts.lookup p = some t ∧ ∃ fs ft, typedFields p b = some fs ∧
      typedFields p (bytesOf t) = some ft ∧ dOf fs = dOf ft := by
  unfold plan at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, hmap⟩ := h
  obtain ⟨b₀, hb₀, hc⟩ := (mapM_fst (f := fun p b => choose p (files.lookup p) b) hmap).2 (p, b) hm
  obtain ⟨t, ht, rfl⟩ := resolution_text hw hb₀
  refine ⟨t, ht, ?_⟩
  unfold choose at hc
  cases hft : typedFields p (bytesOf t) with
  | none => rw [hft] at hc; cases hc
  | some ft =>
    rw [hft] at hc
    simp only at hc
    cases hmine : files.lookup p with
    | none => rw [hmine] at hc; cases hc; exact ⟨ft, ft, by simp_all, by simp_all, rfl⟩
    | some m =>
      rw [hmine] at hc
      simp only at hc
      cases hfm : typedFields p m with
      | none => rw [hfm] at hc; cases hc; exact ⟨ft, ft, by simp_all, by simp_all, rfl⟩
      | some fm =>
        rw [hfm] at hc
        simp only at hc
        by_cases hs : sameDoc fm ft = true
        · simp only [hs, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨fm, ft, by simp_all, by simp_all, sameDoc_dOf hs⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨ft, ft, by simp_all, by simp_all, rfl⟩

/-- **The workspace's own bytes are kept** where they already read to the
merged fields (an identical bump keeps Lake's layout). -/
theorem plan_mine {l : Land} {files} {w'} (h : plan l files = some w') {p : List String} {b : List UInt8}
    (hm : (p, b) ∈ w') {m : List UInt8} (hmine : files.lookup p = some m)
    {t : String} (ht : l.texts.lookup p = some t) {fm ft : Fs}
    (hfm : typedFields p m = some fm) (hft : typedFields p (bytesOf t) = some ft)
    (hs : sameDoc fm ft = true) : b = m := by
  unfold plan at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, hmap⟩ := h
  obtain ⟨b₀, hb₀, hc⟩ := (mapM_fst (f := fun p b => choose p (files.lookup p) b) hmap).2 (p, b) hm
  obtain ⟨t', ht', rfl⟩ := resolution_text hw hb₀
  rw [ht] at ht'; cases ht'
  unfold choose at hc
  simp only [hft, hmine, hfm, hs, ↓reduceIte, Option.some.injEq] at hc
  exact hc.symm

/-! ## Checks -/

#guard textConflicts "change 3 landed\nflags: conflicted\nconflicted: lake-manifest.json\n--- x\n" ==
  ["lake-manifest.json"]
#guard worthAsking "flags: conflicted\nconflicted: lake-manifest.json\nconflicted: sub/lean-toolchain\n"
-- C15d: the board is typed; the reply's field-merge lines
#guard worthAsking "flags: conflicted\nconflicted: coord/tasks.json\n"
#guard !isTyped "tasks.json" && !isTyped "other/tasks.json"
#guard textMerges "change 9 landed\nfield merge: coord/tasks.json merges cleanly by field\nflags: conflicted\n" ==
  ["coord/tasks.json"]
#guard textMerges "field merge: coord/tasks.json\n" == []
#guard !worthAsking "flags: conflicted\nconflicted: lake-manifest.json\nconflicted: A.lean\n"
#guard !worthAsking "flags: stale\n"

private def reply (flags : String) (extra : String := "") : Option J := parseJ <|
  "{\"ok\":true,\"workspace\":\"two\",\"change\":3,\"flags\":[" ++ flags ++ "],\"stale\":[]," ++
  "\"conflicts\":[\"lake-manifest.json\"],\"decl_stale\":[],\"dropped\":[],\"tree_conflicts\":[]," ++
  "\"gate\":{\"how\":\"off\",\"ok\":true},\"field_conflicts\":[" ++ extra ++ "],\"field_unparsed\":[]," ++
  "\"field_merged\":[{\"path\":\"lake-manifest.json\",\"text\":\"{}\"}],\"exit\":3}"

#guard (reply "\"conflicted\"").bind landOf == some ⟨3, ["lake-manifest.json"], [(["lake-manifest.json"], "{}")]⟩
#guard (reply "\"conflicted\",\"stale\"").bind landOf == none
#guard (reply "\"conflicted\"" "{\"path\":\"lake-manifest.json\"}").bind landOf == none

#guard ((parseJ ("{\"ok\":true,\"items\":[{\"id\":\"F4\",\"kind\":\"file\",\"path\":\"lake-manifest.json\",\"open\":true}," ++
  "{\"id\":\"L3\",\"kind\":\"landing\",\"open\":true}]}")).bind (fileIds · ["lake-manifest.json"])) == some ["F4"]
#guard ((parseJ "{\"items\":[]}").bind (fileIds · ["lake-manifest.json"])) == none

-- an identical toolchain bump keeps the workspace's bytes; a different layout of the same
-- fields is kept too; a text that does not read back plans nothing
#guard plan ⟨3, ["lean-toolchain"], [(["lean-toolchain"], "leanprover/lean4:v4.35.0\n")]⟩
    [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.35.0\n\n")] ==
  some [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.35.0\n\n")]
#guard plan ⟨3, ["lean-toolchain"], [(["lean-toolchain"], "leanprover/lean4:v4.35.0\n")]⟩
    [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.36.0\n")] ==
  some [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.35.0\n")]
#guard plan ⟨3, ["lake-manifest.json"], [(["lake-manifest.json"], "not json")]⟩ [] == none
#guard plan ⟨3, ["lake-manifest.json"], []⟩ [] == none

/-! ## From the conflict's sides (C15c-D2 (A))

The server's retried reply carries no field report (C15c-R2), so in text mode
the client reads the conflict's sides instead: a checkout on `main` writes every
side of a conflicted file under `.mochi/conflicts/`. When every side of each
conflicted typed file reads to the same fields as the workspace's own file
(identical bumps), the field merge is that document whatever the base
(`docOf_hist3_same`), and the client writes its own bytes. -/

/-- The landed change a text reply names (`change N landed`). -/
def landedChange (out : String) : Option Nat :=
  (out.splitOn "\n").findSome? fun l =>
    if l.startsWith "change " && l.endsWith " landed" then
      ((l.drop 7).toString.splitOn " ").head?.bind String.toNat?
    else none

/-- One conflicted path: the workspace's own bytes, when they and every side
(at least one) read to the same fields. -/
def sideOne (mine : List (List String × List UInt8)) (sides : List (List String × List (List UInt8)))
    (c : String) : Option (List String × List UInt8) :=
  match mine.lookup (pathOf c) with
  | none => none
  | some m =>
    match typedFields (pathOf c) m with
    | none => none
    | some fm =>
      match sides.lookup (pathOf c) with
      | none => none
      | some ss =>
        if !ss.isEmpty && ss.all (fun sb => (typedFields (pathOf c) sb).any (sameDoc · fm))
        then some (pathOf c, m) else none

/-- The files to write for the conflicted paths `cs`, all typed. -/
def planSides (cs : List String) (mine : List (List String × List UInt8))
    (sides : List (List String × List (List UInt8))) : Option (List (List String × List UInt8)) :=
  if cs.isEmpty || !cs.all isTyped then none else cs.mapM (sideOne mine sides)

/-- What one path's plan guarantees. -/
def SideOK (mine : List (List String × List UInt8)) (sides : List (List String × List (List UInt8)))
    (q : List String × List UInt8) : Prop :=
  ∃ fm, mine.lookup q.1 = some q.2 ∧ typedFields q.1 q.2 = some fm ∧
    ∃ ss, sides.lookup q.1 = some ss ∧ ss ≠ [] ∧
      ∀ sb ∈ ss, ∃ fs, typedFields q.1 sb = some fs ∧ dOf fs = dOf fm

theorem sideOne_spec {mine sides c q} (h : sideOne mine sides c = some q) :
    q.1 = pathOf c ∧ SideOK mine sides q := by
  unfold sideOne at h
  split at h
  · cases h
  · rename_i m hm
    split at h
    · cases h
    · rename_i fm hfm
      split at h
      · cases h
      · rename_i ss hss
        split at h
        · rename_i hg
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true] at hg
          refine ⟨rfl, fm, hm, hfm, ss, hss, hg.1, fun sb hsb => ?_⟩
          have := hg.2 sb hsb
          cases hf : typedFields (pathOf c) sb with
          | none => rw [hf] at this; cases this
          | some fs =>
            rw [hf] at this
            exact ⟨fs, rfl, sameDoc_dOf (by simpa using this)⟩
        · cases h

theorem mapM_sideOne {mine sides} : ∀ {cs : List String} {w},
    cs.mapM (sideOne mine sides) = some w →
    w.map (·.1) = cs.map pathOf ∧ ∀ q ∈ w, SideOK mine sides q
  | [], w, h => by simp at h; subst h; simp
  | c :: cs, w, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rest, hr, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_sideOne hr
    obtain ⟨e, ok⟩ := sideOne_spec hx
    refine ⟨by simp [h1, e], ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ok
    · exact h2 q hq

theorem planSides_spec {cs mine sides w} (h : planSides cs mine sides = some w) :
    w.map (·.1) = cs.map pathOf ∧ ∀ q ∈ w, SideOK mine sides q := by
  unfold planSides at h
  split at h
  · cases h
  · exact mapM_sideOne h

/-- **What a sides resolution writes is the field merge.** For a written file
and any two of its sides, whatever the base, the field merge of the two sides
is the written file's document. -/
theorem planSides_merge {cs mine sides w} (h : planSides cs mine sides = some w) {q} (hq : q ∈ w)
    {s₁ s₂ : List UInt8} {ss} (hss : sides.lookup q.1 = some ss) (h₁ : s₁ ∈ ss) (h₂ : s₂ ∈ ss)
    (fb : Fs) : ∃ fm f₁ f₂, typedFields q.1 q.2 = some fm ∧ typedFields q.1 s₁ = some f₁ ∧
      typedFields q.1 s₂ = some f₂ ∧ docOf (hist3 fb f₁ f₂) = dOf fm := by
  obtain ⟨fm, -, hfm, ss', hss', -, hall⟩ := (planSides_spec h).2 q hq
  rw [hss] at hss'; cases hss'
  obtain ⟨f₁, hf₁, he₁⟩ := hall s₁ h₁
  obtain ⟨f₂, hf₂, he₂⟩ := hall s₂ h₂
  exact ⟨fm, f₁, f₂, hfm, hf₁, hf₂, by rw [Merge3.docOf_hist3_same fb f₁ f₂ (he₁.trans he₂.symm), he₁]⟩

#guard landedChange "change 3 submitted\nchange 3 landed\nflags: conflicted\n" == some 3
#guard landedChange "flags: clean\n" == none
#guard planSides ["lean-toolchain"] [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.37.0\n")]
    [(["lean-toolchain"], [bytesOf "leanprover/lean4:v4.37.0\n", bytesOf "leanprover/lean4:v4.37.0\n\n"])] ==
  some [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.37.0\n")]
#guard planSides ["lean-toolchain"] [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.37.0\n")]
    [(["lean-toolchain"], [bytesOf "leanprover/lean4:v4.37.0\n", bytesOf "leanprover/lean4:v4.36.0\n"])] == none
#guard planSides ["lean-toolchain"] [(["lean-toolchain"], bytesOf "leanprover/lean4:v4.37.0\n")]
    [(["lean-toolchain"], [])] == none
#guard planSides ["A.lean"] [(["A.lean"], bytesOf "x")] [(["A.lean"], [bytesOf "x"])] == none

end Mochi.Fields.ResolvePlan
