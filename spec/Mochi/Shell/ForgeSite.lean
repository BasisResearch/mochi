import Mochi.Forge.LandDisk
import Mochi.Forge.PrepP
import Mochi.Forge.DiffDiskB
import Mochi.Forge.HistDisk
import Mochi.Forge.ApiF
import Mochi.Hot.ConflictPaths

/-!
The site builder's private cache. Records are slices, never a JSON tree. We only
reuse them on an extension of both store files. A cache miss runs the same
mapped query as the first build. The index at the end keeps the large strings
(blames and diffs) out of the heap until their turn to be written.
-/
namespace Mochi.Shell.ForgeSite

open Mochi.Impl Mochi.Impl.Fast Mochi.Disk Mochi.Forge Mochi.Forge.Site
open Mochi.Forge.HeadRun Mochi.Forge.Json

abbrev Slot := Nat × Nat × Nat
abbrev Index := List (String × Slot)

private def indexB := BCodec.list (BCodec.prod BCodec.string (BCodec.prod BCodec.nat
  (BCodec.prod BCodec.nat BCodec.nat)))

structure Cache where
  enabled : Bool
  get : String → IO (Option ByteArray)
  put : String → ByteArray → IO Unit

private def magic := "MochiSite2".toUTF8

private def reader (file : System.FilePath) : IO (String → IO (Option ByteArray)) := do
  let miss : String → IO (Option ByteArray) := fun _ => pure none
  unless ← file.pathExists do return miss
  let m ← Mmap.open file.toString
  unless m.size ≥ magic.size + 16 && m.eqAt 0 magic.size magic do return miss
  let size := m.u64 (m.size - 8)
  unless size ≤ m.size - 16 do return miss
  let b := m.slice (m.size - 16 - size) size
  unless (hash b).toNat == m.u64 (m.size - 16) do return miss
  let some items := decodeB indexB b | return miss
  let ix := Std.HashMap.ofList items
  -- A mapping retains every page it has touched. Drop it after a
  -- window of reads, including during the ordered diff stream. The
  -- index is fixed at open. Every slice must still match its checksum.
  let window ← IO.mkRef (m, 0)
  return fun k => do
    let some (pos, len, digest) := ix[k]? | return none
    let (prev, used) ← window.get
    let (mapping, n) ← if used + len > 32 * 1024 * 1024 then
        pure (← Mmap.open file.toString, 0)
      else pure (prev, used)
    window.set (mapping, n + len)
    let data := mapping.slice pos len
    if data.size != len || (hash data).toNat != digest then return none
    return some data

def withCache (prev : Option String) (dest : String) (act : Cache → IO UInt32) : IO UInt32 := do
  let get ← match prev with
    | some file => reader file
    | none => pure (fun _ => pure none)
  let tmp : System.FilePath := dest ++ ".tmp"
  try
    let code ← IO.FS.withFile tmp .write fun h => do
      h.write magic
      let idx ← IO.mkRef ((magic.size, []) : Nat × Index)
      let put := fun (k : String) (b : ByteArray) => do
        h.write b
        idx.modify fun (p, ls) => (p + b.size, (k, p, b.size, (hash b).toNat) :: ls)
      let code ← act ⟨true, get, put⟩
      if code == 0 then
        let b := indexB.enc (← idx.get).2 .empty
        h.write b
        h.write ((digits 8 (hash b).toNat ++ digits 8 b.size).toByteArray)
      return code
    if code == 0 then IO.FS.rename tmp dest
    return code
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

def empty : Cache := ⟨false, fun _ => pure none, fun _ _ => pure ()⟩

-- Retain every tree edit and the first edit of each other key. This preserves
-- writes.eraseDups, the merge test and the input to treeDB. Only the full
-- mapped object supplies a document, a diff or a read set.
def summary (o : CObj) : CObj :=
  let es := o.edits.foldl (fun (s : Std.HashSet Path × Array CEdit) e =>
    if e.key != [] && s.1.contains e.key then s
    else (s.1.insert e.key, s.2.push e)) ({}, #[])
  {o with edits := es.2.toList, texts := [], reads := []}

private def metaCodec :=
  let N := BCodec.nat
  let pair := BCodec.prod N N
  BCodec.prod BCodec.barr (BCodec.prod pair (BCodec.prod (BCodec.list (BCodec.prod N pair))
    (BCodec.prod (BCodec.list cobjB) (BCodec.prod (BCodec.option N) (BCodec.list pair)))))

structure Setup where
  P : Prep
  summaries : Std.HashMap Nat CObj
  cache : Cache
  added : Nat

-- A new submit can name a frame already on disk. If its frame wasn't in
-- the suffix, rebuild the index from byte zero. Never splice on an id alone.
def prepare (cache : Cache) (np : Nat) (ob lb : ByteArray) : IO Setup := do
  let metadata ← cache.get "meta"
  let base : Option (List (Nat × Nat × Nat) × List CObj × Option Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) := do
    let (log, (size, digest), ix, objs, last, owners) ← metadata.bind (decodeB metaCodec)
    guard (log.size ≤ lb.size && size ≤ ob.size && lb.extract 0 log.size == log &&
      (hash (ob.extract 0 size)).toNat == digest)
    let tailLog := lb.extract log.size lb.size
    let tailObj := ob.extract size ob.size
    let rs ← (readRecords Codec.bytes tailLog.toList).1
    let add := ixWithP np tailObj (objLocsP np tailObj) rs
    guard (add.length == (rs.filterMap fun (r : Record Cli.Hash) => match r with
      | .submit h => some h | _ => none).length)
    return (ix, objs, last, owners, add.map fun (i, p, n) => (i, p + size, n))
  let (ix, objs, last, owners, add) := match base with
    | some b => b
    | none => ([], [], none, [], ixWithP np ob (objLocsP np ob) ((readRecords Codec.bytes lb.toList).1.getD []))
  let mut own : OwnS := ⟨true, last, owners.toArray⟩
  let mut thin := objs.toArray
  for (i, p, n) in add do
    let some o := objAtB ob p n | throw (IO.userError "invalid forge object")
    own := ownStep (fun _ => some o) own i
    thin := thin.push (summary o)
  let all := ix ++ add
  let rows := thin.toList
  let byId := Std.HashMap.ofList (rows.map fun o => (o.id, o))
  let writers := rows.foldr (fun o (m : Std.HashMap Path (List Nat)) =>
    (Thin.expandT o).writes.eraseDups.foldl (fun m p => m.insert p (o.id :: m.getD p [])) m) {}
  let P : Prep := ⟨all, writers, rows.map (fun o => (o.id, o.deps)), own, mainD lb⟩
  if cache.enabled then cache.put "meta" (metaCodec.enc (lb, (ob.size, (hash ob).toNat), all, rows, own.prev, own.rows.toList) .empty)
  return ⟨P, byId, if base.isSome then cache else {cache with get := fun _ => pure none}, add.length⟩

-- Each declaration can only resolve tokens against the matching last
-- component. Keep the candidate groups in order, including the origin
-- (a declaration cannot use itself). A new name invalidates every file
-- mentioning that component, even if its own text did not change.
private def declB := BCodec.prod pathB (BCodec.prod BCodec.string (BCodec.prod BCodec.nat
  (BCodec.prod (BCodec.list pathB) (BCodec.prod pathB (BCodec.list pathB)))))
private def factB := BCodec.prod BCodec.string (BCodec.prod BCodec.string BCodec.nat)
private def fileB := BCodec.prod BCodec.barr (BCodec.prod BCodec.barr
  (BCodec.prod BCodec.nat (BCodec.prod BCodec.barr (BCodec.prod (BCodec.list pathB)
    (BCodec.prod pathB (BCodec.prod BCodec.nat (BCodec.list factB)))))))

structure File where
  blame : ByteArray
  raw : ByteArray
  count : Nat
  syntaxBytes : ByteArray
  names : List Search.Name
  tokens : List String
  thms : Nat
  facts : List Agent.DeclFact

private def pack (x : File) : ByteArray :=
  fileB.enc (x.blame, x.raw, x.count, x.syntaxBytes, x.names, x.tokens, x.thms,
    x.facts.map (fun d => (d.id, d.stmt, d.line))) .empty

private def unpack (p : Path) (b : ByteArray) : Option File := do
  let (blame, raw, count, syn, names, tokens, thms, facts) ← decodeB fileB b
  return ⟨blame, raw, count, syn, names, tokens, thms,
    facts.map (fun (name, stmt, line) => ⟨name, stmt, true, p, line⟩)⟩

-- fileStep and linesStep share a document. Keep its line bytes only for
-- this file, and only compute statement hashes for actual obligations.
def renderFile (H : HeadV) (V : DiskV) (X : HeadIn) (cap capT : Nat)
    (c : CacheS) (f : Nat) (p : Path) (writers : List Nat) : Option (CacheS × File) := do
  let c := writers.foldl (fillStep V cap) c
  let (env, some doc) := docH H (HeadDisk.getG c.g H.get "f" [toString f]) f writers | none
  let c := if capT ≤ c.tn then clearT c else c
  let c := ((doc.filterMap (ownerOfA V.own)).eraseDups).foldl (fillT V) c
  let tx := fun i => (txC V c i).map ByteArray.toList
  let b := blameH X.mt tx env (some doc)
  let blame := (encF (Wire.blameJ (Cli.pathStr p, f, b)) "").toUTF8
  let ls ← doc.mapM fun i => (tx i).map (i, ·)
  let raw := (joinLines (ls.map Prod.snd)).toByteArray
  let ds := if Search.isLeanPath p then Search.fileDecls p ls else []
  let facts := ds.filterMap fun d =>
    if Search.HasSorry d then
      some (⟨Agent.nameStr d.name, String.ofList ((Agent.hexStr (objHash
        (Agent.stmtText ls d))).toList.take 16), true, p, d.line⟩ : Agent.DeclFact)
    else none
  let syn := (BCodec.list declB).enc (ds.map fun d =>
    (d.name, d.kind, d.line, d.toks, d.ns, d.opens)) .empty
  let toks := Std.HashSet.ofList (ds.flatMap fun d => d.toks.map Search.lastComp)
  return (c, ⟨blame, raw, lineCount ls, syn, ds.map (·.name), toks.toList, (ds.filter isThm).length, facts⟩)

private structure SourceFile where
  key : String
  path : Path
  names : List Search.Name
  tokens : List String
  syn : ByteArray

-- Index.usesIn visits candidates in descending declaration order. Index
-- every nonempty suffix with its required scope, and test scopes once.
private def declarations (cache : Cache) (src : Array SourceFile) (out : IO.FS.Stream) : IO Nat := do
  let mut groups : Std.HashMap String UInt64 := {}
  let mut names : Std.HashMap Search.Name (List (Search.Name × Nat × Search.Name)) := {}
  let mut j := 0
  for f in src do
    for n in f.names do
      let t := Search.lastComp n
      groups := groups.insert t (mixHash (groups.getD t 0) (hash (f.path, n)))
      for k in [:n.length] do
        let tok := n.drop k
        names := names.insert tok ((n.take k, j, n) :: names.getD tok [])
      j := j + 1
  let mut offset := 0
  let mut misses := 0
  for f in src do
    let deps := f.tokens.map fun t => groups.getD t 0
    let key := s!"r{f.key}/{hash deps}"
    let bytes ← match ← cache.get key with
      | some b => pure b
      | none => do
        let some ds := decodeB (BCodec.list declB) f.syn | throw (IO.userError "invalid forge syntax")
        misses := misses + 1
        let mut rows := #[]
        for (name, kind, line, toks, ns, opens) in ds, i in [offset:offset + ds.length] do
          let d : Search.Decl := ⟨name, kind, f.path, line, [], toks, ns, opens⟩
          let scopes := Std.HashSet.ofList d.scopes
          let mut seen := ({} : Std.HashSet Nat)
          let mut uses := #[]
          for t in toks do
            for (scope, k, n) in names.getD t [] do
              if i != k && !seen.contains k && scopes.contains scope then
                seen := seen.insert k
                uses := uses.push (nameJ n)
          rows := rows.push (J.obj [("name", nameJ name), ("kind", .str kind),
            ("path", strsJ f.path), ("line", .num line), ("sorry", .bool (decide (Search.HasSorry d))),
            ("uses", .arr uses.toList)])
        pure (",".intercalate (rows.toList.map fun r => encF r "")).toUTF8
    cache.put key bytes
    if offset != 0 then out.putStr ","
    out.write bytes
    offset := offset + f.names.length
  return misses

private def rest (facts : List Agent.DeclFact) (ms : List Meta)
    (entries : List String) (files : List (Path × Nat)) (sizes : Std.HashMap Path Nat)
    (dirs : Array String) (totals : Std.HashMap String (Nat × Nat × Nat)) : String :=
  let obl := (Agent.obligations facts).map fun (k, d) => J.obj [("id", .str k),
    ("decl", .str d.id), ("path", strsJ d.path), ("line", .num d.line), ("holder", Agent.holderJ (holderM ms k))]
  let prog := dirs.toList.map fun dir =>
    let (t, o, s) := totals.getD dir (0,0,0)
    J.obj [("dir", .str dir), ("theorems", .num t), ("other", .num o), ("sorry", .num s)]
  let hits := (entries.flatMap fun e => files.filter fun f => tcbMatch e f.1).eraseDups
  let shell := hits.map fun (p, n) => J.obj [("path", strsJ p), ("lines", .num n),
    ("decls", .num (sizes.getD p 0))]
  "],\"obligations\":" ++ encF (.arr obl) "" ++
    ",\"progress\":" ++ encF (.obj [("dirs", .arr prog), ("shell", .arr shell)]) "" ++ "}\n"

def mark (name : String) (start : Nat) : IO Unit := do
  let ms := (← IO.monoMsNow) - start
  let rss ← try
    let s ← IO.FS.readFile "/proc/self/status"
    pure <| (s.splitOn "\n").find? (·.startsWith "VmHWM:")
  catch _ => pure none
  (← IO.getStderr).putStrLn s!"forge {name} +{ms}ms {rss.getD ""}"

-- A landing's stale writers depend only on the preceding main prefix.
-- Path display and kept flags are observations of the current snapshot.
private def timelineB := BCodec.prod (BCodec.list pathB)
  (BCodec.list (BCodec.prod BCodec.nat (BCodec.list pathB)))

private def timeline (cache : Cache) (H : HeadV) (T : List Tree.Op)
    (pm : Option (Std.HashMap Nat Path)) (fl : Option (List (ChangeId × List Flag)))
    (out : IO.FS.Stream) : IO Unit := do
  let some landings := fl | out.putStr "null"
  let last := Agent.lastLocMap T
  let fuel := T.length + 1
  let showPath := fun p => match p with
    | ["f", n] => match n.toNat? with
      | some f => match pathIn pm f <|> Agent.lastPathM last fuel f with
        | some q => Cli.pathStr q
        | none => s!"(file {f})"
      | none => showKeyD T pm p
    | _ => showKeyD T pm p
  out.putStr "["
  let mut first := true
  for (i, flags) in landings do
    if !first then out.putStr ","
    first := false
    let key := s!"l{i}"
    let (reads, stale) ← match (← cache.get key).bind (fun b => (decodeB timelineB b).map (b, ·)) with
      | some (b, x) => do
        cache.put key b
        pure x
      | none => do
        let r := ((H.get i).map (·.reads)).getD []
        let x := (r, staleD H i r)
        if cache.enabled then cache.put key (timelineB.enc x .empty)
        pure x
    let paths := fun (ps : List Path) => J.arr (ps.map fun p => .str (showPath p))
    out.putStr (encF (.obj [("change", .num i), ("flags", .arr (flags.map flagJ)),
      ("reads", paths reads), ("stale", .arr (stale.map fun (j, ps) =>
        .obj [("change", .num j), ("paths", paths ps)]))]) "")
  out.putStr "]"

private def changes (H : HeadV) (X : HeadIn) : List Repo.ChangeInfo :=
  let ms := Std.HashSet.ofList X.merges
  let edges := X.E.filter fun e => ms.contains e.1
  (H.ord.filter fun i => !ms.contains i).filterMap fun i => (H.get i).map fun o =>
    ⟨i, LogF.foldDepsO edges ms o.deps, (o.edits.map LogF.cpath).eraseDups,
      o.info.agent, o.info.intent, X.mainS.contains i⟩

-- Invert prefKeys. Walk landed changes once in store order, adding a
-- change once to each path it reached, including deleted and moved files.
private def histories (chs : List Repo.ChangeInfo) (T : List Tree.Op) (fs : List (Nat × Path)) :
    List (Path × List Nat) := Id.run do
  let mut paths : Std.HashMap Path (List Path) := {}
  for (f, p) in Views.filesEverM T do
    let k := fileKey f
    paths := paths.insert k (Views.prefixes p ++ paths.getD k [])
  let mut rows : Std.HashMap Path (List Nat) := {}
  for c in chs.reverse do
    if c.landed then
      for k in c.writes do
        for p in paths.getD k [] do
          let old := rows.getD p []
          if old.head? != some c.id then rows := rows.insert p (c.id :: old)
  return (Views.dirPaths fs ++ fs.map (·.2)).map fun p => (p, rows.getD p [])

-- Render one file at a time. Cache hits require both the same path and
-- the same ordered main writers. Changes below depend on current paths too.
def head (cache : Cache) (H : HeadV) (small : HeadV) (V : DiskV) (X : HeadIn)
    (cap capT : Nat) (fl : Option (List (ChangeId × List Flag))) (T : List Tree.Op)
    (fs : List (Nat × Path)) (assets : Option System.FilePath) (start : Nat) : IO Bool := do
  let chs := changes small X
  let out ← IO.getStdout
  let files := fs.map fun (f,p) => Wire.fileJ ⟨f, p, true⟩
  let first := ("{\"bundle\":{\"changes\":" ++ encF (.arr (chs.map Wire.changeJ)) "" ++
    ",\"files\":" ++ encF (.arr files) "" ++ ",\"conflicts\":[],\"blames\":[")
  let mut blames : Array ByteArray := #[]
  let mut c : CacheS := ⟨{}, {}, 0, {}⟩
  let mut sources := #[]
  let mut sizes : Std.HashMap Path Nat := {}
  let mut dirs := #[]
  let mut totals : Std.HashMap String (Nat × Nat × Nat) := {}
  let mut facts := #[]
  let mut counts := #[]
  let mut entries := []
  let mut history := #[]
  let mut changed := 0
  -- mainW for every file in one pass over main in its landing order.
  let writers := H.main.foldr (fun i (m : Std.HashMap Path (List Nat)) =>
    match small.get i with
    | none => m
    | some o => o.edits.foldl (fun m e =>
      if e.key == [] then m else m.insert e.key (i :: m.getD e.key [])) m) {}
  for (f, p) in fs do
    let w := writers.getD (fileKey f) []
    let key := s!"f{f}/{hash (p,w)}"
    let file ← match (← cache.get key).bind (fun b => (unpack p b).map (b, ·)) with
      | some (b, x) =>
        cache.put key b
        pure x
      | none =>
        let some (c', x) := renderFile H V X cap capT c f p w | return false
        c := c'
        changed := changed + 1
        if cache.enabled then cache.put key (pack x)
        pure x
    if let some a := assets then
      IO.FS.writeBinFile (a / toString f) file.raw
      IO.FS.writeBinFile (a / s!"{f}.json") file.blame
    else
      blames := blames.push file.blame
    if p == tcbDoc then entries := tcbEntries ((splitLines file.raw.toList).map lineStr)
    counts := counts.push (p, file.count)
    if !file.names.isEmpty then
      sources := sources.push (⟨key, p, file.names, file.tokens, file.syntaxBytes⟩ : SourceFile)
      sizes := sizes.insert p file.names.length
      let dir := (dirKey p).foldl (fun a b => if a.isEmpty then b else a ++ "/" ++ b) ""
      if !totals.contains dir then dirs := dirs.push dir
      let (t,o,n) := totals.getD dir (0,0,0)
      totals := totals.insert dir (t + file.thms, o + (file.names.length - file.thms), n + file.facts.length)
    facts := facts ++ file.facts.toArray
    history := history.push (J.obj [("inode", .num f), ("path", strsJ p),
      ("changes", .arr (w.map .num))])
  mark s!"{changed}/{fs.length} files" start
  out.putStr first
  for b in blames, j in [:blames.size] do
    if j > 0 then out.putStr ","
    out.write b
  let inodes := Std.HashMap.ofList (fs.map fun (i,p) => (p,i))
  let listings := (Views.dirPaths fs).map fun p =>
    (Cli.pathStr p, some ((Views.childNames fs p).map fun x =>
      (⟨x.1, x.2, if x.2 then none else inodes[p ++ [x.1]]?, true⟩ : Views.Entry)))
  out.putStr ("],\"dirs\":" ++ encF (.arr (listings.map Wire.dirJ)) "" ++
    "},\"history\":" ++ encF (.arr history.toList) "" ++ ",\"diffs\":[],\"landings\":")
  if let some a := assets then
    let histories := histories chs T fs
    IO.FS.writeFile (a / "histories") (Wire.encode (.histories histories))
  mark "directories and histories" start
  timeline cache H T (some (pathMap fs)) fl out
  mark "landings" start
  out.putStr ",\"conflictSides\":[],\"decls\":["
  let rebuilt ← declarations cache sources out
  out.putStr (rest facts.toList (H.main.map X.mt) entries counts.toList sizes dirs totals)
  mark s!"{rebuilt}/{sources.size} declaration files" start
  return true

def diffKey (get : Nat → Option CObj) (pm : Option (Std.HashMap Nat Path)) (i : Nat) : String :=
  let paths := ((get i).map (·.edits)).getD [] |>.filterMap fun e => match e.key with
    | ["f", n] => n.toNat?.map (pathIn pm)
    | _ => none
  s!"d{i}/{hash paths}"

end Mochi.Shell.ForgeSite

