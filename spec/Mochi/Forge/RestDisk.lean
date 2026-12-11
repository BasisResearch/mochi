import Mochi.Forge.HeadDiskRun
import Mochi.Forge.SiteT

/-!
# C16-R-disk S4: the rest of the head line from the store's reads

After the diffs, the site's head line holds the landings, the conflicted files' sides, the
declarations of the head's Lean files, the obligations and the progress table. Here the files
those read (the Lean files, `docs/TCB.md` and the files it names) are read a key at a time, as
`head-disk` reads blames, and each part is built as `siteJR` builds it.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Forge.Repo Mochi.Forge.Json Mochi.Forge.Site

/-- One kept file: fill its writers' groups, read its document, fill its owners' texts, and add
its lines (id and text) if it is clean. -/
def linesStep (H : HeadV) (V : DiskV) (cap capT : Nat) (a : CacheS × Array Search.File)
    (fp : Nat × List String) : CacheS × Array Search.File :=
  let (f, path) := fp
  let W := mainW H (fileKey f)
  let c := W.foldl (fillStep V cap) a.1
  let doc := (docH H (HeadDisk.getG c.g H.get "f" [toString f]) f W).2
  let c := if capT ≤ c.tn then clearT c else c
  let c := (((doc.getD []).filterMap (Mochi.Disk.ownerOfA V.own)).eraseDups).foldl (fillT V) c
  let ls := doc.bind fun d => d.mapM fun x => (txC V c x).map fun b => (x, b.toList)
  (c, match ls with | some l => a.2.push (path, l) | none => a.2)

/-- The files the declarations and the trusted base read: Lean files, `docs/TCB.md` and the
files its entries `E` name. -/
def keepF (E : List String) (p : List String) : Bool :=
  Search.isLeanPath p || p == tcbDoc || E.any (tcbMatch · p)

/-- The kept files' lines, in live-file order. -/
def filesK (H : HeadV) (V : DiskV) (cap capT : Nat) (fs : List (Nat × List String)) : List Search.File :=
  let a0 : CacheS × Array Search.File := (⟨{}, {}, 0, {}⟩, #[])
  let T := (fs.filter (·.2 == tcbDoc)).foldl (linesStep H V cap capT) a0
  let E := match T.2.toList.head? with
    | some (_, ls) => tcbEntries (ls.map fun (_, b) => lineStr b)
    | none => []
  ((fs.filter fun fp => keepF E fp.2).foldl (linesStep H V cap capT) a0).2.toList

/-- The holder of an obligation from the landings' metas, in landing order. -/
def holderM (ms : List Meta) (o : String) : Option String :=
  ms.foldl (fun h m => if m.intent = Agent.claimIntent o then some m.agent
    else if m.intent = Agent.releaseIntent o ∧ h = some m.agent then none else h) none

/-- The head line after its diffs, from the kept files' lines `F`, the landings' metas `ms`,
the landings `tl` and the sides `sideJ`. -/
def restStrD (F : List Search.File) (ms : List Meta) (tl : J) (sideJ : List J) : String :=
  let src : Search.Source := ⟨[], F⟩
  let rows := declsOf src
  let declsJ := rows.map fun r => J.obj [("name", nameJ r.decl.name), ("kind", .str r.decl.kind),
    ("path", strsJ r.decl.path), ("line", .num r.decl.line), ("sorry", .bool r.hasSorry),
    ("uses", .arr (r.uses.map nameJ))]
  let obl := (Agent.obligations (Agent.textFacts src)).map fun (k, d) => J.obj [("id", .str k),
    ("decl", .str d.id), ("path", strsJ d.path), ("line", .num d.line), ("holder", Agent.holderJ (holderM ms k))]
  let prog := (progress rows).map fun (dir, t, o, s) => J.obj [("dir", .str dir), ("theorems", .num t),
    ("other", .num o), ("sorry", .num s)]
  let shell := tcbShell src rows
  "\"landings\":" ++ encF tl "" ++ ",\"conflictSides\":" ++ encF (.arr sideJ) "" ++
    ",\"decls\":" ++ encF (.arr declsJ) "" ++ ",\"obligations\":" ++ encF (.arr obl) "" ++
    ",\"progress\":" ++ encF (.obj [("dirs", .arr prog), ("shell", .arr shell)]) "" ++ "}\n"

/-- **The whole head line** (`site --lines`' first line) with the landings `tl`, in one pass
over the live files; none if a live file is conflicted (its sides read snapshots, which the
store's files are not yet proved to give). -/
def headAll (H : HeadV) (V : DiskV) (X : HeadIn) (cap capT : Nat) (tl : J) : Option String :=
  let chs := changesD H.get H.ord X.merges X.E X.mainS
  let T := HeadTree.treeDB H.get H.pb (mainW H [])
  let fsO := (TreeK.flatten ⟨T⟩).map (liveFiles T)
  let fs := fsO.getD []
  let A := fs.foldl (fileStep H V X.mt cap capT) ⟨⟨{}, {}, 0, {}⟩, {}, #[]⟩
  let src0 : Src := ⟨[], [], fun f => if A.clean.getD f true then some [] else none, T, fun _ => none⟩
  let conf := confD H X fsO A.clean
  let hist := fs.map fun (f, p) => Json.J.obj [("inode", .num f), ("path", Mochi.Forge.Site.strsJ p),
    ("changes", .arr ((mainW H (fileKey f)).map .num))]
  if conf.isEmpty then
    some ("{\"bundle\":{\"changes\":" ++ Json.encF (.arr (chs.map Wire.changeJ)) "" ++
      ",\"files\":" ++ Json.encF (Wire.optJ (fun fs => .arr (fs.map Wire.fileJ)) (Api.filesOut src0)) "" ++
      ",\"conflicts\":" ++ Json.encF (.arr (conf.map Wire.conflictJ)) "" ++
      ",\"blames\":[" ++ ",".intercalate A.blames.toList ++ "]" ++
      ",\"dirs\":" ++ Json.encF (.arr ((Api.dirsOut src0).map Wire.dirJ)) "" ++
      "},\"history\":" ++ Json.encF (.arr hist) "" ++ ",\"diffs\":[]," ++
      restStrD (filesK H V cap capT fs) (H.main.map X.mt) tl [])
  else none

end Mochi.Forge.HeadRun
