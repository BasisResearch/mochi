import Mochi.Forge.SiteHunk

/-!
# C16-R-pyparse: the site answer one line per change

`tools/forge_site.py` read `mochi forge site`'s whole answer with `json.loads` (Cove: 3.6 GB of
text, 34 GB in Python). `--lines` prints the answer's head (its `diffs` empty), then one line per
landed change's diff (`siteLinesG_eq`), which put back are the answer (`siteJTH_split`);
`site-inc --lines` also writes the cache to a file instead of printing it (`siteIncLinesG_eq`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT)

/-- `j` with its `diffs` field set to `ds`. -/
def setDiffs (ds : List J) : J → J
  | .obj kvs => .obj (kvs.map fun kv => if kv.1 = "diffs" then ("diffs", .arr ds) else kv)
  | j => j

/-- The elements of `j`'s `diffs` field. -/
def diffsOf : J → List J
  | .obj kvs => match kvs.find? (·.1 == "diffs") with
    | some (_, .arr ds) => ds
    | _ => []
  | _ => []

/-- **The answer is its head (no diffs) with its diffs put back**: a reader that takes the first
line and the following lines as `diffs` has the whole answer. -/
theorem siteJR_split (st : FState) (fl : Option (List (ChangeId × List Flag))) (rows : Change R → DiffL) :
    setDiffs (diffsOf (siteJR st fl rows)) (setDiffs [] (siteJR st fl rows)) = siteJR st fl rows := by
  unfold siteJR
  simp [setDiffs, diffsOf]

theorem siteJTH_split (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) :
    setDiffs (diffsOf (siteJTH h st fl)) (setDiffs [] (siteJTH h st fl)) = siteJTH h st fl :=
  siteJR_split st fl _

/-- `mochi forge site --lines`: the answer's head, then one line per landed change's diff. -/
def siteLinesG (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    Option (List String) × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ =>
    let j := siteJPG h st (flagsK noFlags log st kept)
    (some (lineSF (setDiffs [] j) :: (diffsOf j).map lineSF), [])

/-- **`site --lines` prints `siteJTH h`'s head and diffs** (`siteJTH_split`: together, the answer). -/
theorem siteLinesG_eq (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    siteLinesG h noFlags kept ck log objs = match loadC ck log objs with
      | .needObjects => (none, [.needObjects])
      | .err e => (none, [.act (.err (e ++ "\n"))])
      | .ok st _ _ =>
        let j := siteJTH h st (flagsK noFlags log st kept)
        (some (lineS (setDiffs [] j) :: (diffsOf j).map lineS), []) := by
  unfold siteLinesG
  split <;> simp only [siteJPG_eq, lineSF_eq]

/-- The site and cache parts of `site-inc`'s answer. -/
def incParts : J → J × J
  | .obj [("site", s), ("cache", c)] => (s, c)
  | j => (j, .null)

theorem incParts_spec (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) :
    (incParts (siteIncSpecG h st fl)).1 = siteJTH h st fl := by
  unfold siteIncSpecG
  dsimp only
  split <;> rfl

/-- `mochi forge site-inc --lines`: the site part as `site --lines` does, and the cache's text
(for the cache file). -/
def siteIncLinesG (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : Option (List String × String) × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ =>
    let p := incParts (siteIncJFG h st (flagsK noFlags log st kept) prev)
    (some (lineSF (setDiffs [] p.1) :: (diffsOf p.1).map lineSF, lineSF p.2), [])

/-- **`site-inc --lines` prints the parts of `siteIncJFG h`**, which is `siteIncSpecG h`
(`siteIncJFG_eq`) whose site part is `siteJTH h` (`incParts_spec`). -/
theorem siteIncLinesG_eq (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) :
    siteIncLinesG h noFlags kept prev ck log objs = match loadC ck log objs with
      | .needObjects => (none, [.needObjects])
      | .err e => (none, [.act (.err (e ++ "\n"))])
      | .ok st _ _ =>
        let p := incParts (siteIncJFG h st (flagsK noFlags log st kept) prev)
        (some (lineS (setDiffs [] p.1) :: (diffsOf p.1).map lineS, lineS p.2), []) := by
  unfold siteIncLinesG
  split <;> simp only [lineSF_eq]

end Mochi.Forge.Site
