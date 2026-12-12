import Mochi.Forge.HeadDisk
import Mochi.Forge.HeadTreeD
import Mochi.Hot.AncBits
import Mochi.Forge.DiffDiskRun
import Mochi.Forge.ApiF
import Mochi.Forge.HeadDiskG
import Mochi.Forge.BlameF

/-!
# C16-R-disk S2: the site's head line from the store's files

The head line (`site --lines`' first line: the answer without its diffs) built
file by file from each key's main writers, with no loaded store: the head tree
from the tree key's writers (`HeadTree.treeDB`), then for each live file its
document (`HeadDisk.docAtB`), blame, history and, for Lean files and the TCB
document, its lines; the changes in one pass over the store. Pasts are the
ancestor bit rows (`AncBits.pastBits`). Each part is encoded as it is made, so
only the output string and one file's state are held at a time.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo Mochi.Forge.Site
open Mochi.Forge.Thin (expandT)

/-- What the head line reads from the store. -/
structure HeadV where
  get : ChangeId → Option CObj
  ord : List ChangeId
  main : List ChangeId
  ws : Path → List ChangeId
  pb : ChangeId → ChangeId → Bool
  own : Array (Nat × ChangeId)

/-- The writers of `p` on main, in main order. -/
def mainW (H : HeadV) (p : Path) : List ChangeId :=
  let s : Std.HashSet ChangeId := (H.ws p).foldl (fun s i => s.insert i) {}
  H.main.filter s.contains

/-- The live files: the head tree from its writers, flattened. -/
def filesH (H : HeadV) : Option (List (Tree.Inode × List String)) :=
  let T := HeadTree.treeDB H.get H.pb (mainW H [])
  (TreeK.flatten ⟨T⟩).map (liveFiles T)

/-- A blame's change: only its id and meta are read (`Hunk.single`). -/
def metaC (mt : ChangeId → Meta) (i : ChangeId) : Change R := ⟨i, [], [], [], mt i⟩

/-- A line's owner: the writer whose op inserted it. -/
def ownerD (mt : ChangeId → Meta) (E : Env) (x : Nat) : Option (Change R) :=
  match E.ops[x]? with
  | some co => match co.raw with
    | .ins _ _ => some (metaC mt co.chg)
    | .del _ => none
  | none => none

/-- One live file's document, with the environment of its writers. -/
def docH (H : HeadV) (get : ChangeId → Option CObj) (f : Nat) (W : List ChangeId) : Env × Option Lines.Doc :=
  let p := fileKey f
  let E := HeadDisk.envOfB get H.pb p W
  (E, FL.flatten E (FL.apply E (HeadDisk.idsOf get p W) FL.empty))

/-- A file's blame from its document (`Repo.blame`), texts by `tx`. -/
def blameH (mt : ChangeId → Meta) (tx : Nat → Option Bytes) (E : Env) (doc : Option Lines.Doc) :
    Option (List Mochi.Forge.Wire.HunkOut) :=
  (doc.bind fun d => (d.mapM fun x => (ownerD mt E x).map (x, ·)).map group).map (·.map (Mochi.Forge.Api.hunkOut tx))

/-- The bundle's `changes`, from each change's row (`Repo.changes`). -/
def changeInfoD (merges : List ChangeId) (E : List (ChangeId × ChangeId)) (main : Std.HashSet ChangeId)
    (o : CObj) : ChangeInfo :=
  let c := expandT o
  ⟨c.id, Fold.foldDeps merges E c.deps, c.writes.eraseDups, c.info.agent, c.info.intent, main.contains c.id⟩

/-- Whether an object is a `merge heads` change (`Fold.isMerge` of its expansion). -/
def isMergeO (o : CObj) : Bool := o.edits.isEmpty && o.info.intent == "merge heads"

/-- The merges, in store order (`Fold.mergeIds`). -/
def mergesD (get : ChangeId → Option CObj) (L : List ChangeId) : List ChangeId :=
  (L.filterMap get).filter isMergeO |>.map (·.id)

/-- The bundle's `changes` (`Repo.changes`). -/
def changesD (get : ChangeId → Option CObj) (L : List ChangeId) (merges : List ChangeId)
    (E : List (ChangeId × ChangeId)) (main : Std.HashSet ChangeId) : List ChangeInfo :=
  let ms : Std.HashSet ChangeId := Std.HashSet.ofList merges
  (L.filter fun i => !ms.contains i).filterMap fun i => (get i).map (changeInfoD merges E main)

/-- Encode the elements of an array after its first, each as made. -/
def encMore {α} (g : α → J) : List α → String → String
  | [], s => s
  | a :: as, s => encMore g as (encF (g a) (s.push ','))

/-- Encode an array whose elements are made by `g`. -/
def encArr {α} (g : α → J) : List α → String → String
  | [], s => s ++ "[]"
  | a :: as, s => (encMore g as (encF (g a) (s.push '['))).push ']'

/-! ### The head line as one pure function -/

/-- The per-file state: the caches, each live file's cleanness, and its encoded blame. -/
structure FileAcc where
  c : Mochi.Forge.Site.CacheS
  clean : Std.HashMap Nat Bool
  blames : Array String

/-- One live file: fill its writers' groups, read its document, fill its owners' texts,
encode its blame. -/
def fileStep (H : HeadV) (V : Mochi.Forge.Site.DiskV) (mt : ChangeId → Meta) (cap capT : Nat)
    (a : FileAcc) (fp : Nat × List String) : FileAcc :=
  let (f, path) := fp
  let W := mainW H (fileKey f)
  let c := W.foldl (Mochi.Forge.Site.fillStep V cap) a.c
  let (E, doc) := docH H (HeadDisk.getG c.g H.get "f" [toString f]) f W
  let c := if capT ≤ c.tn then Mochi.Forge.Site.clearT c else c
  let c := (((doc.getD []).filterMap (Mochi.Disk.ownerOfA V.own)).eraseDups).foldl (Mochi.Forge.Site.fillT V) c
  let tx : Nat → Option Bytes := fun x => (Mochi.Forge.Site.txC V c x).map (·.toList)
  let b := blameH mt tx E doc
  ⟨c, a.clean.insert f doc.isSome, a.blames.push (Json.encF (Wire.blameJ (Mochi.Impl.Cli.pathStr path, f, b)) "")⟩

/-- One pass over the store: each change's meta, the merges, and `nidOf`. -/
def scanD (get : ChangeId → Option CObj) (L : List ChangeId) :
    Std.HashMap ChangeId Meta × Array ChangeId × Nat :=
  L.foldl (fun (a : Std.HashMap ChangeId Meta × Array ChangeId × Nat) i =>
    match get i with
    | some o => (a.1.insert i o.info, if isMergeO o then a.2.1.push o.id else a.2.1,
        o.edits.foldl BlameF.editMax a.2.2)
    | none => a) ({}, #[], 0)

/-- Everything `head-disk` reads besides the store: the merges, edges, metas and `nidOf`. -/
structure HeadIn where
  merges : List ChangeId
  E : List (ChangeId × ChangeId)
  mainS : Std.HashSet ChangeId
  mt : ChangeId → Meta
  nid : Nat
  wkeys : List Path

/-- `head-disk`'s inputs from the store's reads. -/
def headIn (get : ChangeId → Option CObj) (L : List ChangeId) (deps : List (ChangeId × List ChangeId))
    (main : List ChangeId) (wkeys : List Path) : HeadIn :=
  let (m, ms, mx) := scanD get L
  ⟨ms.toList, deps.flatMap fun (i, ds) => ds.map (i, ·), Std.HashSet.ofList main, fun i => m.getD i ⟨"", ""⟩, mx + 1, wkeys⟩

/-- `Repo.conflicts` with each path (as `BlameF.conflictsF`): the inodes below `nidOf` whose
document is conflicted, among the live files when the tree is clean; a key no change wrote has
the document of no ops. -/
def confD (H : HeadV) (X : HeadIn) (fsO : Option (List (Nat × List String))) (clean : Std.HashMap Nat Bool) :
    List (Nat × Option (List String)) :=
  match fsO with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    (BlameF.rangeFilter (fun f => live.contains f && !(clean.getD f true)) X.nid []).map
      fun f => (f, fs.lookup f)
  | none =>
    let wk : Std.HashSet Path := Std.HashSet.ofList X.wkeys
    let e0 := (HeadDisk.docAtB H.get H.pb [] []).isNone
    (BlameF.rangeFilter (fun f => if wk.contains (fileKey f) then
      (HeadDisk.docAtB H.get H.pb (fileKey f) (mainW H (fileKey f))).isNone else e0) X.nid []).map (·, none)

/-- `headIn` with each change's deps read per change (the mapped deps table): the edges come
from the store order. -/
def headInD (get : ChangeId → Option CObj) (L : List ChangeId) (deps : ChangeId → List ChangeId)
    (main : List ChangeId) (wkeys : List Path) : HeadIn :=
  let (m, ms, mx) := scanD get L
  ⟨ms.toList, L.flatMap (fun i => (deps i).map (i, ·)), Std.HashSet.ofList main, fun i => m.getD i ⟨"", ""⟩,
    mx + 1, wkeys⟩

/-- **The head line up to its diffs**, as `head-disk` prints it. -/
def headStrD (H : HeadV) (V : Mochi.Forge.Site.DiskV) (X : HeadIn) (cap capT : Nat) : String :=
  let chs := changesD H.get H.ord X.merges X.E X.mainS
  let T := HeadTree.treeDB H.get H.pb (mainW H [])
  let fsO := (TreeK.flatten ⟨T⟩).map (liveFiles T)
  let fs := fsO.getD []
  let A := fs.foldl (fileStep H V X.mt cap capT) ⟨⟨{}, {}, 0, {}⟩, {}, #[]⟩
  let src0 : Src := ⟨[], [], fun f => if A.clean.getD f true then some [] else none, T, fun _ => none⟩
  let conf := confD H X fsO A.clean
  let hist := fs.map fun (f, p) => Json.J.obj [("inode", .num f), ("path", Mochi.Forge.Site.strsJ p),
    ("changes", .arr ((mainW H (fileKey f)).map .num))]
  "{\"bundle\":{\"changes\":" ++ Json.encF (.arr (chs.map Wire.changeJ)) "" ++
    ",\"files\":" ++ Json.encF (Wire.optJ (fun fs => .arr (fs.map Wire.fileJ)) (Api.filesOut src0)) "" ++
    ",\"conflicts\":" ++ Json.encF (.arr (conf.map Wire.conflictJ)) "" ++
    ",\"blames\":[" ++ ",".intercalate A.blames.toList ++ "]" ++
    ",\"dirs\":" ++ Json.encF (.arr ((Api.dirsOut src0).map Wire.dirJ)) "" ++
    "},\"history\":" ++ Json.encF (.arr hist) "" ++ ",\"diffs\":[],"

end Mochi.Forge.HeadRun
