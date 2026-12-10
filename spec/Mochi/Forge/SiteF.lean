import Mochi.Forge.Site
import Mochi.Impl.Agent.ReachF

/-!
# C16: `mochi forge site` without a reachability search per pair

`siteJ` asks `reachB (depPairs S)` once per landing and store change (`staleBy`) and once per
change, file and store change (`diffOf`); on a 1,000-landing store that did not finish in half an
hour. `siteJF` computes each change's past once, by one breadth-first search over the
dependency adjacency (`pastF`, `Agent/ReachF.lean`), and finds changes by id in a hash map
(`idMap`) rather than a scan of the store. `siteJF_eq`: it is `siteJ`, for every loaded state.
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Fast (OwnerIx ownerIx answerIx)

/-- Is `b` in the past of `a`: the search's set, or `reachB` when its fuel ran out. -/
def memQ (es : List (ChangeId × ChangeId)) (a : ChangeId) (q : Option (Std.HashSet ChangeId)) (b : ChangeId) : Bool :=
  match q with
  | some s => s.contains b
  | none => reachB es a b

theorem memQ_eq (es : List (ChangeId × ChangeId)) (n a : ChangeId) :
    memQ es a (pastF (adjOf es) n a) = reachB es a := by
  have h := reachA_eq es n a
  unfold reachA at h
  unfold memQ
  cases hq : pastF (adjOf es) n a with
  | none => rfl
  | some s => rw [hq] at h; exact h

/-- `staleBy`, with the past of `c` given. -/
def staleByP (inP : ChangeId → Bool) (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    List (ChangeId × List Path) :=
  (S.filter fun c' => decide (c'.id ∈ M)).filterMap fun c' =>
    if c'.id ≠ c.id ∧ inP c'.id = false ∧ c.reads.filter (· ∈ c'.writes) ≠ [] then
      some (c'.id, c.reads.filter (· ∈ c'.writes))
    else none

theorem staleByP_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) (n : Nat) :
    staleByP (memQ (depPairs S) c.id (pastF (adjOf (depPairs S)) n c.id)) S M c = staleBy S M c := by
  rw [memQ_eq]; rfl

/-- `diffOf`, with the past of `c` given. -/
def diffOfP (inP : ChangeId → Bool) (S : List (Change R)) (c : Change R) (f : Nat) :
    Option (List (Nat × LineKind)) := do
  let p := fileKey f
  let past := S.filter fun d => d.id == c.id || inP d.id
  let ops : List Lines.Op := past.flatMap fun d => lopsAt d p
  let st ← LinesS.placeRun ops []
  let ins := insSet c p
  let dels := delSet c p
  pure (st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none)

theorem diffOfP_eq (S : List (Change R)) (c : Change R) (f n : Nat) :
    diffOfP (memQ (depPairs S) c.id (pastF (adjOf (depPairs S)) n c.id)) S c f = diffOf S c f := by
  rw [memQ_eq]; rfl

/-- The store's changes by id; the first with an id wins, as in `List.find?`. -/
def idMap (S : List (Change R)) : Std.HashMap ChangeId (Change R) :=
  S.foldr (fun c m => m.insert c.id c) {}

theorem idMap_get (i : ChangeId) : ∀ S : List (Change R), (idMap S)[i]? = S.find? (·.id == i)
  | [] => by simp [idMap]
  | c :: S => by
    have ih := idMap_get i S
    unfold idMap at ih ⊢
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons]
    by_cases h : c.id = i
    · simp [h]
    · have hb : (c.id == i) = false := by simpa using h
      simp only [hb, Bool.false_eq_true, if_false, ih]

/-- `historyOf`, finding changes by id in `idMap`. -/
def historyOfM (G : Std.HashMap ChangeId (Change R)) (M : List ChangeId) (f : Nat) : List ChangeId :=
  M.filter fun i => (G[i]?.map fun c => decide (fileKey f ∈ c.writes)).getD false

theorem historyOfM_eq (S : List (Change R)) (M : List ChangeId) (f : Nat) :
    historyOfM (idMap S) M f = historyOf S M f := by
  unfold historyOfM historyOf
  simp only [idMap_get]

/-- `siteJ`, with each change's past computed once and changes found by id. -/
def siteJF (st : FState) : J :=
  let src := srcOfF st
  let S := storeOf st
  let M := mainOf st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let G := idMap S
  let bundle := Wire.toJ (answerIx src (ownerIx src) .bundle)
  let liveFiles := (files src).getD []
  let hist := liveFiles.map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("changes", .arr ((historyOfM G M f).map .num))]
  let diffs := (S.filter fun c => decide (c.id ∈ M)).map fun c =>
    let inP := memQ es c.id (pastF adj fuel c.id)
    J.obj [("change", .num c.id), ("files", .arr (((Agent.keys c).filterMap fun k => match k with
      | ["f", n] => n.toNat?.bind fun f => (diffOfP inP S c f).map fun ls =>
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

/-- **The fast answer is the site's.** -/
theorem siteJF_eq (st : FState) : siteJF st = siteJ st := by
  simp only [siteJF, siteJ, historyOfM_eq, diffOfP_eq, staleByP_eq]
  rfl

def serveSiteF (st : FState) : List Action := [say (String.ofList ((siteJF st).enc ++ ['\n']))]

/-- `serveSiteC`, answering with `siteJF`. -/
def serveSiteCF (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => (serveSiteF st).map .act

theorem serveSiteCF_eq (ck log : Bytes) (objs : Option Bytes) :
    serveSiteCF ck log objs = serveSiteC ck log objs := by
  unfold serveSiteCF serveSiteC serveSiteF serveSite
  simp only [siteJF_eq]
  rfl

end Mochi.Forge.Site
