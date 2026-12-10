import Mochi.Forge.SiteG
import Mochi.Forge.Thin
import Mochi.Impl.Agent.FastReport

/-!
# C16-R-scale: `mochi forge site` on the thin store

`siteJG` reads the full store (`storeOf`, every line op with its `past`), whose size grows as ops
times file size: on a 4,000-landing kitty prefix building it alone passes 40 GB. Only one part of
the answer reads a past: the landing flags, from the engine replay (a delete kills the edges it
saw, `killsBy`). Everything else reads ids, deps, reads, writes and raw ops: the diffs' placement
(`LinesS.place`) never looks at a past (`placeRun_thinL`).

`siteJT st fl` is the answer on the thin store (`storeOfT`, no past computed), with the landing
flags given as `fl`: `flagsOf st`, the full-store replay's landings, makes it the site's answer
(`siteJT_eq`: `siteJT st (flagsOf st) = siteJ st`). `fl = none` is the answer a failed replay
gives (`landings` null): that is what `mochi forge site --no-flags` prints, for stores whose full
expansion does not fit, until the flags come from the hot state's table (C27-M (b)).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Fast (OwnerIx ownerIx answerIx answerIx_eq)
open Mochi.Forge.Thin (thin thinL thinSrc storeOfT storeOfT_eq lopsAt_thin writes_thin answer_thin)

/-! ## The parts that read no past -/

theorem placeRun_thinL (ops : List Lines.Op) (s : Mochi.Lines.State) :
    LinesS.placeRun (ops.map thinL) s = LinesS.placeRun ops s := by
  simp only [LinesS.placeRun, List.foldlM_map]; rfl

theorem id_thin (c : Change R) : (thin c).id = c.id := rfl

theorem insSet_thin (c : Change R) (p : Path) : insSet (thin c) p = insSet c p := by
  simp only [insSet, lopsAt_thin, List.filterMap_map]; rfl

theorem delSet_thin (c : Change R) (p : Path) : delSet (thin c) p = delSet c p := by
  simp only [delSet, lopsAt_thin, List.filterMap_map]; rfl

theorem diffOfP_thin (inP : ChangeId → Bool) (S : List (Change R)) (c : Change R) (f : Nat) :
    diffOfP inP (S.map thin) (thin c) f = diffOfP inP S c f := by
  unfold diffOfP
  simp only [List.filter_map, List.flatMap_map, Function.comp_def, id_thin, lopsAt_thin,
    insSet_thin, delSet_thin]
  rw [← List.map_flatMap, placeRun_thinL]

theorem staleByP_thin (inP : ChangeId → Bool) (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleByP inP (S.map thin) M (thin c) = staleByP inP S M c := by
  simp only [staleByP, List.filter_map, List.filterMap_map, Function.comp_def, id_thin, writes_thin]
  rfl

theorem wMap_thin (S : List (Change R)) : wMap (S.map thin) = wMap S := by
  simp only [wMap, List.foldr_map, writes_thin, id_thin]

theorem keys_thin (c : Change R) : Agent.keys (thin c) = Agent.keys c := by
  simp only [Agent.keys, writes_thin]

theorem holder_thin (S : List (Change R)) (M : List ChangeId) (o : String) :
    holder (S.map thin) M o = holder S M o := by
  unfold holder
  have : (M.filterMap fun i => (S.map thin).find? (·.id == i)) =
      (M.filterMap fun i => S.find? (·.id == i)).map thin := by
    rw [List.map_filterMap]
    congr 1; funext i
    rw [List.find?_map]; rfl
  rw [this, List.foldl_map]; rfl

theorem showKey_thinS (src : Repo.Src) : showKey (thinSrc src) = showKey src := rfl

theorem pathOf_thinS (src : Repo.Src) : Api.pathOf (thinSrc src) = Api.pathOf src := rfl

/-- `sides`, on a given store. -/
def sidesOn (st : FState) (S : List (Change R)) (f : Tree.Inode) : List (ChangeId × Bytes) :=
  let ws := (S.filter fun c => decide (c.id ∈ mainOf st) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB (depPairs S) j i
  top.filterMap fun i => ((st.changeView i).fileLines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sidesOn_thin (st : FState) (f : Tree.Inode) : sidesOn st (storeOfT st) f = sides st f := by
  rw [storeOfT_eq]
  simp only [sidesOn, sides, depPairs_thin, List.filter_map, List.map_map, Function.comp_def,
    id_thin, writes_thin]
  rfl

/-- `queue`, on a given store. -/
def queueOn (st : FState) (S : List (Change R)) : List (String × DeclFact × Option String) :=
  (Agent.obligations (textFacts (Search.fastSource st st.headView))).map fun (k, d) => (k, d, holder S (mainOf st) k)

theorem queueOn_thin (st : FState) : queueOn st (storeOfT st) = queue st := by
  rw [storeOfT_eq]
  simp only [queueOn, queue, holder_thin]
  rfl

/-- `conflictFiles`, on a given source. -/
theorem conflictFiles_thin (st : FState) :
    conflictFilesOn (srcWith st (storeOfT st)) = conflictFiles st := by
  rw [storeOfT_eq, show srcWith st ((storeOfF st).map thin) = thinSrc (srcWith st (storeOfF st)) from rfl,
    srcWith_eq]
  simp only [conflictFilesOn, conflictFiles, Thin.conflicts_thin]
  rfl

/-! ## Paths by inode, once

`Api.pathOf src f` flattens the head tree again at every call; the answer asks it once per changed
file of every landing. `pathMap` makes the live files a hash map once (`pathIn_eq`). -/

def pathMap (fs : List (Tree.Inode × List String)) : Std.HashMap Nat (List String) :=
  fs.foldr (fun x m => m.insert x.1 x.2) {}

theorem pathMap_get (f : Nat) : ∀ fs : List (Tree.Inode × List String), (pathMap fs)[f]? = fs.lookup f
  | [] => by simp [pathMap]
  | (g, p) :: fs => by
    have ih := pathMap_get f fs
    unfold pathMap at ih ⊢
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons]
    by_cases h : g = f
    · subst h; simp only [beq_self_eq_true, if_true]
    · have hb : (f == g) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      have hb' : (g == f) = false := beq_eq_false_iff_ne.2 h
      simp only [hb, hb', Bool.false_eq_true, if_false, ih]

def pathIn (pm : Option (Std.HashMap Nat (List String))) (f : Nat) : Option (List String) :=
  pm.bind (·[f]?)

theorem pathIn_eq (src : Repo.Src) (f : Nat) : pathIn ((files src).map pathMap) f = Api.pathOf src f := by
  unfold pathIn Api.pathOf
  cases files src <;> simp [pathMap_get]

/-- `showKey`, with the live files' paths given. -/
def showKeyIn (src : Repo.Src) (pm : Option (Std.HashMap Nat (List String))) : Path → String
  | [] => "(the directory tree)"
  | ["f", n] => match n.toNat? with
    | some f => match pathIn pm f with
      | some p => pathStr p
      | none => match lastPath src.tree (src.tree.length + 1) f with
        | some p => pathStr p
        | none => s!"(file {f})"
    | none => "/".intercalate ["f", n]
  | p => "/".intercalate p

theorem showKeyIn_eq (src : Repo.Src) (p : Path) :
    showKeyIn src ((files src).map pathMap) p = showKey src p := by
  unfold showKeyIn showKey
  simp only [pathIn_eq]
  rfl

/-! ## The landing flags, from the full store's replay -/

/-- Each landing on `main` with its flags, from the replay of the full store; `none` if the
replay fails. -/
def flagsOf (st : FState) : Option (List (ChangeId × List Flag)) :=
  match replay (storeOf st) (mainOf st) with
  | .error _ => none
  | .ok is => some (landings is)

/-! ## The answer -/

/-- `siteJG` on the thin store, with the landings' flags given. -/
def siteJT (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  let S := storeOfT st
  let src := srcWith st S
  let M := mainOf st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let W := wMap S
  let SG := S.map fun d => (d, groupF d)
  let bundle := Wire.toJ (answerIx src (ownerIx src) .bundle)
  let fsO := files src
  let pm := fsO.map pathMap
  let liveFiles := fsO.getD []
  let hist := liveFiles.map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("changes", .arr ((historyOfW W M f).map .num))]
  let diffs := (S.filter fun c => decide (c.id ∈ M)).map fun c =>
    let inP := memQ es c.id (pastF adj fuel c.id)
    J.obj [("change", .num c.id), ("files", .arr (((Agent.keys c).filterMap fun k => match k with
      | ["f", n] => n.toNat?.bind fun f => (diffOfG inP SG c f).map fun ls =>
          J.obj [("inode", .num f), ("path", match pathIn pm f with | some p => strsJ p | none => .null),
            ("lines", .arr (ls.map fun (x, k) => J.obj [("id", .num x), ("kind", .str k.name),
              ("text", .str (lineTextOf st x))]))]
      | _ => none)))]
  let tl := match fl with
    | none => J.null
    | some ls => .arr (ls.map fun (i, fs) =>
      let before := M.takeWhile (· != i)
      let c? := S.find? (·.id == i)
      J.obj [("change", .num i), ("flags", .arr (fs.map flagJ)),
        ("reads", .arr ((c?.map (·.reads)).getD [] |>.map fun p => .str (showKeyIn src pm p))),
        ("stale", match c? with
          | some c => .arr ((staleByP (memQ es c.id (pastF adj fuel c.id)) S before c).map fun (j, ps) =>
              J.obj [("change", .num j), ("paths", .arr (ps.map fun p => .str (showKeyIn src pm p)))])
          | none => .arr [])])
  let sideJ := (conflictFilesOn src).map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("sides", .arr ((sidesOn st S f).map fun (i, b) => J.obj [("change", .num i),
      ("text", .str (Api.lineText (fun _ => some b) 0))]))]
  let rows := declsOf (Search.fastSource st st.headView)
  let declsJ := rows.map fun r => J.obj [("name", nameJ r.decl.name), ("kind", .str r.decl.kind),
    ("path", strsJ r.decl.path), ("line", .num r.decl.line), ("sorry", .bool r.hasSorry),
    ("uses", .arr (r.uses.map nameJ))]
  let obl := (queueOn st S).map fun (k, d, h) => J.obj [("id", .str k), ("decl", .str d.id),
    ("path", strsJ d.path), ("line", .num d.line), ("holder", holderJ h)]
  let prog := (progress rows).map fun (dir, t, o, s) => J.obj [("dir", .str dir), ("theorems", .num t),
    ("other", .num o), ("sorry", .num s)]
  let shell := tcbShell (Search.fastSource st st.headView) rows
  .obj [("bundle", bundle), ("history", .arr hist), ("diffs", .arr diffs), ("landings", tl),
    ("conflictSides", .arr sideJ), ("decls", .arr declsJ), ("obligations", .arr obl),
    ("progress", .obj [("dirs", .arr prog), ("shell", .arr shell)])]

theorem diffOfG_thin (inP : ChangeId → Bool) (S : List (Change R)) (c : Change R) (f : Nat) :
    diffOfG inP (S.map fun d => (thin d, groupF (thin d))) (thin c) f =
      diffOfG inP (S.map fun d => (d, groupF d)) c f := by
  have : S.map (fun d => (thin d, groupF (thin d))) = (S.map thin).map fun d => (d, groupF d) := by
    rw [List.map_map]; rfl
  rw [this, diffOfG_eq, diffOfG_eq, diffOfP_thin]

/-- **The thin-store answer, with the full store's flags, is the site's.** -/
theorem siteJT_eq (st : FState) : siteJT st (flagsOf st) = siteJ st := by
  rw [← siteJG_eq]
  have hS : storeOfT st = (storeOf st).map thin := storeOfT_eq st
  have hsrc : srcWith st (storeOfT st) = thinSrc (srcOfF st) := by rw [hS]; rfl
  have hb : answerIx (srcWith st (storeOfT st)) (ownerIx (srcWith st (storeOfT st))) .bundle =
      answerIx (srcOfF st) (ownerIx (srcOfF st)) .bundle := by
    rw [hsrc, answerIx_eq, answerIx_eq, answer_thin]
  have hcf := conflictFiles_thin st
  have hsd : sidesOn st (storeOfT st) = sides st := funext (sidesOn_thin st)
  have hq := queueOn_thin st
  unfold siteJT siteJG flagsOf
  simp only [hb, hcf, hsd, hq, pathIn_eq, showKeyIn_eq]
  rw [hsrc, hS]
  simp only [depPairs_thin, wMap_thin, List.filter_map, List.map_map, Function.comp_def, id_thin,
    keys_thin, diffOfG_thin, List.find?_map, Option.map_map, pathOf_thinS, Thin.files_thin]
  cases replay (storeOf st) (mainOf st) with
  | error _ => rfl
  | ok is =>
    simp only
    congr
    funext x
    obtain ⟨i, fs⟩ := x
    cases (storeOf st).find? (·.id == i) with
    | none => rfl
    | some c => simp only [Option.map_some, staleByP_thin]; rfl

def serveSiteT (st : FState) : List Action :=
  [say (String.ofList ((siteJT st (flagsOf st)).enc ++ ['\n']))]

/-- `serveSiteC`, answering with `siteJT` and the full store's flags. -/
def serveSiteCT (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => (serveSiteT st).map .act

theorem serveSiteCT_eq (ck log : Bytes) (objs : Option Bytes) :
    serveSiteCT ck log objs = serveSiteC ck log objs := by
  unfold serveSiteCT serveSiteC serveSiteT serveSite
  simp only [siteJT_eq]
  rfl

/-- `mochi forge site --no-flags`: the thin-store answer without the landings' flags (`landings`
null, as when the replay fails), for stores whose full expansion does not fit. -/
def serveSiteCN (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (String.ofList ((siteJT st none).enc ++ ['\n'])))]

end Mochi.Forge.Site
