import Mochi.Forge.SiteF
import Mochi.Remote.SearchG

/-!
# C16: `mochi forge site` without rescanning each change's edits

`siteJF` still asks `fileKey f ∈ c.writes` once per live file and landed change (`historyOf`)
and `lopsAt d p` once per change, file and change in its past (`diffOf`); both scan the whole
edit list of the change asked about. `siteJG` makes each change's written paths a hash set once
(`wMap`, first change with an id wins, as in `List.find?`) and groups each store change's line
ops by path once (`groupF`, `groupF_get`), paired with the change so no id needs to be unique.
`siteJG_eq`: it is `siteJF`, hence `siteJ` (`siteJF_eq`), for every loaded state.
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Fast (OwnerIx ownerIx answerIx)
open Mochi.Remote.Flat (Groups)

/-! ## Written paths as a set -/

def pathSet (l : List Path) : Std.HashSet Path := l.foldl (·.insert ·) {}

theorem pathSet_contains (x : Path) : ∀ (l : List Path) (s : Std.HashSet Path),
    (l.foldl (·.insert ·) s).contains x = true ↔ x ∈ l ∨ s.contains x = true
  | [], s => by simp
  | y :: l, s => by
    rw [List.foldl_cons, pathSet_contains x l, Std.HashSet.contains_insert]
    simp only [List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)

theorem pathSet_mem (x : Path) (l : List Path) : (pathSet l).contains x = decide (x ∈ l) := by
  apply Bool.eq_iff_iff.2
  rw [pathSet, pathSet_contains, decide_eq_true_eq]
  simp

/-- Each change's written paths, by id; the first change with an id wins. -/
def wMap (S : List (Change R)) : Std.HashMap ChangeId (Std.HashSet Path) :=
  S.foldr (fun c m => m.insert c.id (pathSet c.writes)) {}

theorem wMap_get (i : ChangeId) : ∀ S : List (Change R),
    (wMap S)[i]? = (S.find? (·.id == i)).map fun c => pathSet c.writes
  | [] => by simp [wMap]
  | c :: S => by
    have ih := wMap_get i S
    unfold wMap at ih ⊢
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons]
    by_cases h : c.id = i
    · simp [h]
    · have hb : (c.id == i) = false := by simpa using h
      simp only [hb, Bool.false_eq_true, if_false, ih]

/-- `historyOf`, with each change's written paths as a set. -/
def historyOfW (W : Std.HashMap ChangeId (Std.HashSet Path)) (M : List ChangeId) (f : Nat) : List ChangeId :=
  M.filter fun i => (W[i]?.map fun s => s.contains (fileKey f)).getD false

theorem historyOfW_eq (S : List (Change R)) (M : List ChangeId) (f : Nat) :
    historyOfW (wMap S) M f = historyOfM (idMap S) M f := by
  unfold historyOfW historyOfM
  simp only [wMap_get, idMap_get, Option.map_map]
  congr 1; funext i
  cases S.find? (·.id == i) <;> simp [pathSet_mem]

/-! ## Line ops grouped by path -/

def groupStepF (e : Edit R) (m : Groups) : Groups :=
  match e with
  | ⟨[], _⟩ => m
  | ⟨k :: ks, o⟩ => m.insert (k :: ks) (o :: m.getD (k :: ks) [])

/-- A change's line ops by path. -/
def groupF (c : Change R) : Groups := c.edits.foldr groupStepF {}

theorem groupStepF_get (c : Change R) (k : String) (ks : List String) : ∀ es : List (Edit R),
    (es.foldr groupStepF {}).getD (k :: ks) [] = lopsAt ⟨c.id, c.deps, es, c.reads, c.info⟩ (k :: ks)
  | [] => by simp [lopsAt, Change.opsAt]; rfl
  | ⟨q, o⟩ :: es => by
    have ih := groupStepF_get c k ks es
    unfold lopsAt Change.opsAt at ih ⊢
    dsimp only at ih ⊢
    rw [List.foldr_cons, List.filterMap_cons]
    cases q with
    | nil =>
      have : ¬ ([] : Path) = k :: ks := by simp
      simp only [groupStepF, this, dite_false, ih]
      rfl
    | cons k' ks' =>
      simp only [groupStepF]
      rw [Std.HashMap.getD_insert]
      by_cases h : k' :: ks' = k :: ks
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        simp only [beq_self_eq_true, if_true, dite_true, ih, ite_true]
        rfl
      · have hb : (k' :: ks' == k :: ks) = false := by simpa using h
        simp only [hb, Bool.false_eq_true, if_false, h, dite_false, ih]
        rfl

theorem groupF_get (c : Change R) (p : Path) : (groupF c).getD p [] = lopsAt c p := by
  cases p with
  | nil =>
    unfold groupF lopsAt
    generalize c.edits = es
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.foldr_cons]
      rcases e with ⟨q, o⟩
      cases q with
      | nil => exact ih
      | cons k ks =>
        simp only [groupStepF]
        rw [Std.HashMap.getD_insert]
        have hb : (k :: ks == ([] : Path)) = false := by simp
        simp only [hb, Bool.false_eq_true, if_false, ih]
  | cons k ks =>
    unfold groupF
    exact groupStepF_get c k ks c.edits

/-- `diffOfP`, reading each past change's line ops from its groups. -/
def diffOfG (inP : ChangeId → Bool) (SG : List (Change R × Groups)) (c : Change R) (f : Nat) :
    Option (List (Nat × LineKind)) := do
  let p := fileKey f
  let past := SG.filter fun d => d.1.id == c.id || inP d.1.id
  let ops : List Lines.Op := past.flatMap fun d => d.2.getD p []
  let st ← LinesS.placeRun ops []
  let ins := insSet c p
  let dels := delSet c p
  pure (st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none)

theorem diffOfG_eq (inP : ChangeId → Bool) (S : List (Change R)) (c : Change R) (f : Nat) :
    diffOfG inP (S.map fun d => (d, groupF d)) c f = diffOfP inP S c f := by
  unfold diffOfG diffOfP
  simp only [List.filter_map, List.flatMap_map, groupF_get]
  rfl

/-! ## The answer -/

/-- `siteJF`, with written paths as sets and line ops grouped by path. -/
def siteJG (st : FState) : J :=
  let src := srcOfF st
  let S := storeOf st
  let M := mainOf st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let W := wMap S
  let SG := S.map fun d => (d, groupF d)
  let bundle := Wire.toJ (answerIx src (ownerIx src) .bundle)
  let liveFiles := (files src).getD []
  let hist := liveFiles.map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("changes", .arr ((historyOfW W M f).map .num))]
  let diffs := (S.filter fun c => decide (c.id ∈ M)).map fun c =>
    let inP := memQ es c.id (pastF adj fuel c.id)
    J.obj [("change", .num c.id), ("files", .arr (((Agent.keys c).filterMap fun k => match k with
      | ["f", n] => n.toNat?.bind fun f => (diffOfG inP SG c f).map fun ls =>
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
          | some c => .arr ((staleByP (memQ es c.id (pastF adj fuel c.id)) S before c).map fun (j, ps) =>
              J.obj [("change", .num j), ("paths", .arr (ps.map fun p => .str (showKey src p)))])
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

/-- **The answer is the site's.** -/
theorem siteJG_eq (st : FState) : siteJG st = siteJ st := by
  rw [← siteJF_eq]
  simp only [siteJG, siteJF, historyOfW_eq, diffOfG_eq]
  rfl

def serveSiteG (st : FState) : List Action := [say (String.ofList ((siteJG st).enc ++ ['\n']))]

/-- `serveSiteC`, answering with `siteJG`. -/
def serveSiteCG (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => (serveSiteG st).map .act

theorem serveSiteCG_eq (ck log : Bytes) (objs : Option Bytes) :
    serveSiteCG ck log objs = serveSiteC ck log objs := by
  unfold serveSiteCG serveSiteC serveSiteG serveSite
  simp only [siteJG_eq]
  rfl

end Mochi.Forge.Site
