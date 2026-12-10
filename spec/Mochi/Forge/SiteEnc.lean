import Mochi.Forge.SitePl5
import Mochi.Remote.SearchFl

/-!
# C16-R-scale: writing the site answer

On Cove a warm `site-inc` (one new landing) spent 104 s building the answer and 174 s writing it
as text, against 46 s loading the store. Two copies, each proved equal:

* `strF` writes a string with nothing to escape (almost every line of source) in one append,
  where `strS` appended one character at a time through a list and a fresh string each
  (`strF_eq`); `encF`, `lineSF` are `encS`, `lineS` with it (`encF_eq`, `lineSF_eq`);
* `rowJF` decodes each line from its stored bytes without a list of them
  (`Remote.Flat.lineTextF`, `rowJF_eq`).

The answers are copied over them (`siteTextF_eq`, `siteIncTextF_eq`: the same as `siteTextT`
and `siteIncTextT`).
-/

namespace Mochi.Forge.Json

/-- A character `escC` leaves as it is. -/
def plainC (c : Char) : Bool := c != '"' && c != '\\' && decide (32 ≤ c.toNat)

theorem escC_plain (c : Char) (h : plainC c = true) : escC c = [c] := by
  simp only [plainC, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold escC
  rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem flatMap_plain : ∀ (l : List Char), l.all plainC = true → l.flatMap escC = l
  | [], _ => rfl
  | c :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, escC_plain c h.1, flatMap_plain l h.2]; rfl

/-- `strS`, copying a string with nothing to escape whole. -/
def strF (s k : String) : String :=
  if k.all plainC then ((s.push '"') ++ k).push '"' else strS s k

theorem strF_eq (s k : String) : strF s k = strS s k := by
  unfold strF
  split
  · rename_i h
    rw [String.all_eq_all_toSlice, String.Slice.all_bool_eq] at h
    simp only [String.copy_toSlice] at h
    rw [strS_eq, encStr, flatMap_plain _ h, push_eq, push_eq]
    conv => lhs; rw [← String.ofList_toList (s := k)]
    simp only [String.append_assoc, ← String.ofList_append, List.cons_append, List.nil_append]
  · rfl

mutual
/-- `encS`, with `strF`. -/
def encF : J → String → String
  | .null, s => s ++ "null"
  | .bool true, s => s ++ "true"
  | .bool false, s => s ++ "false"
  | .num n, s => s ++ String.ofList (decimal n)
  | .str k, s => strF s k
  | .arr [], s => s ++ "[]"
  | .arr (x :: xs), s => (encTailF xs (encF x (s.push '['))).push ']'
  | .obj [], s => s ++ "{}"
  | .obj ((k, v) :: kvs), s => (encObjTailF kvs (encF v ((strF (s.push '{') k).push ':'))).push '}'

def encTailF : List J → String → String
  | [], s => s
  | x :: xs, s => encTailF xs (encF x (s.push ','))

def encObjTailF : List (String × J) → String → String
  | [], s => s
  | (k, v) :: kvs, s => encObjTailF kvs (encF v ((strF (s.push ',') k).push ':'))
end

mutual
theorem encF_eq : ∀ (j : J) (s : String), encF j s = encS j s
  | .null, s => by simp only [encF, encS]
  | .bool true, s => by simp only [encF, encS]
  | .bool false, s => by simp only [encF, encS]
  | .num n, s => by simp only [encF, encS]
  | .str k, s => by simp only [encF, encS, strF_eq]
  | .arr [], s => by simp only [encF, encS]
  | .arr (x :: xs), s => by simp only [encF, encS, encTailF_eq xs, encF_eq x]
  | .obj [], s => by simp only [encF, encS]
  | .obj ((k, v) :: kvs), s => by simp only [encF, encS, strF_eq, encObjTailF_eq kvs, encF_eq v]

theorem encTailF_eq : ∀ (xs : List J) (s : String), encTailF xs s = encTailS xs s
  | [], s => by simp only [encTailF, encTailS]
  | x :: xs, s => by simp only [encTailF, encTailS, encTailF_eq xs, encF_eq x]

theorem encObjTailF_eq : ∀ (kvs : List (String × J)) (s : String), encObjTailF kvs s = encObjTailS kvs s
  | [], s => by simp only [encObjTailF, encObjTailS]
  | (k, v) :: kvs, s => by simp only [encObjTailF, encObjTailS, strF_eq, encObjTailF_eq kvs, encF_eq v]
end

end Mochi.Forge.Json

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Fast (OwnerIx ownerIx answerIx)
open Mochi.Forge.Thin (storeOfT)
open Mochi.Impl.LinesS (CS)
open Mochi.Impl.LinesS.CS (CT)

/-- `lineS`, with `encF`. -/
def lineSF (j : J) : String := (encF j "").push '\n'

theorem lineSF_eq : @lineSF = @lineS := by
  funext j; unfold lineSF lineS; rw [encF_eq]

/-- `rowJ`, decoding each line's stored bytes without a list of them (`lineTextF`). -/
def rowJF (st : FState) (pm : Option (Std.HashMap Nat (List String))) (f : Nat) (ls : List (Nat × LineKind)) : J :=
  J.obj [("inode", .num f), ("path", match pathIn pm f with | some p => strsJ p | none => .null),
    ("lines", .arr (ls.map fun (x, k) => J.obj [("id", .num x), ("kind", .str k.name),
      ("text", .str (Mochi.Remote.Flat.lineTextF st x))]))]

theorem rowJF_eq : @rowJF = @rowJ := by
  funext st pm f ls
  unfold rowJF rowJ
  simp only [Mochi.Remote.Flat.lineTextF_eq]
  rfl

def siteJRF (st : FState) (fl : Option (List (ChangeId × List Flag))) (rows : Change R → DiffL) : J :=
  let S := storeOfT st
  let src := srcWith st S
  let M := mainOf st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let W := wMap S
  let bundle := Wire.toJ (answerIx src (ownerIx src) .bundle)
  let fsO := files src
  let pm := fsO.map pathMap
  let liveFiles := fsO.getD []
  let hist := liveFiles.map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("changes", .arr ((historyOfW W M f).map .num))]
  let diffs := (S.filter fun c => decide (c.id ∈ M)).map fun c =>
    J.obj [("change", .num c.id), ("files", .arr ((rows c).map fun x => rowJF st pm x.1 x.2))]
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

theorem siteJRF_eq : @siteJRF = @siteJR := by
  funext st fl rows
  unfold siteJRF siteJR
  rw [rowJF_eq]
  rfl

def siteIncWF (st : FState) (fl : Option (List (ChangeId × List Flag))) (g : Change R → DiffL) :
    J × List (ChangeId × DiffL) :=
  let L := ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map fun c => (c.id, g c)
  let RM := cacheMap L
  (siteJRF st fl fun c => (RM[c.id]?).getD [], L)

theorem siteIncWF_eq : @siteIncWF = @siteIncW := by
  funext st fl g
  unfold siteIncWF siteIncW
  rw [siteJRF_eq]
  try rfl

def siteIncFF (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL) :
    J × List (ChangeId × DiffL) :=
  let S := storeOfT st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let SG := S.map fun d => (d, groupF d)
  let M := mainOf st
  let todo := M.filter fun i => !C.contains i
  let D := placeMapT es adj fuel (opsMap SG) todo (buckets S)
  siteIncWF st fl (rowsF C D es adj fuel SG)

theorem siteIncFF_eq : @siteIncFF = @siteIncFT := by
  funext st fl C
  unfold siteIncFF siteIncFT
  rw [siteIncWF_eq]
  try rfl

def siteIncJFF (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then
    let r := siteIncFF st fl (cacheIn S prev)
    .obj [("site", r.1), ("cache", cacheJ S.length ids r.2)]
  else .obj [("site", siteJT st fl), ("cache", .null)]

theorem siteIncJFF_eq : @siteIncJFF = @siteIncJFT := by
  funext st fl prev
  unfold siteIncJFF siteIncJFT
  rw [siteIncFF_eq]
  try rfl

def siteJPF (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  if nodupGo {} ((storeOfT st).map (·.id)) then (siteIncFF st fl {}).1 else siteJT st fl

theorem siteJPF_eq : @siteJPF = @siteJPT := by
  funext st fl
  unfold siteJPF siteJPT
  rw [siteIncFF_eq]
  try rfl

def siteTextF (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineSF (siteJPF st (flagsK noFlags log st kept))), [])

theorem siteTextF_eq : @siteTextF = @siteTextT := by
  funext noFlags kept ck log objs
  unfold siteTextF siteTextT
  rw [siteJPF_eq, lineSF_eq]
  try rfl

def siteIncTextF (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineSF (siteIncJFF st (flagsK noFlags log st kept) prev)), [])

theorem siteIncTextF_eq : @siteIncTextF = @siteIncTextT := by
  funext noFlags kept prev ck log objs
  unfold siteIncTextF siteIncTextT
  rw [siteIncJFF_eq, lineSF_eq]
  try rfl

end Mochi.Forge.Site
