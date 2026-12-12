import Mochi.Foot.Build
import Mochi.Foot.BuildAudit

/-! Cove differential check of `buildWithInventory`. The inventory is supplied
explicitly; this does not claim the original `BuildSound2` contract is solved. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

namespace P3Check

def memoryKB (field : String) : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  for line in status.splitOn "\n" do
    if line.startsWith field then
      return ((line.drop field.length).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

/-- Sample the process during construction, including transient growth. The
reference store remains resident; returned growth excludes its baseline. -/
def measureBuild (f : Unit → FState) : IO (FState × Nat × Nat) := do
  let before ← memoryKB "VmRSS:"
  let peak ← IO.mkRef before
  let active ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← active.get do
      let n ← memoryKB "VmRSS:"
      peak.set (max n (← peak.get))
      IO.sleep 1) .dedicated
  let start ← IO.monoMsNow
  let result ← IO.mkRef (f ())
  let F ← result.get
  let after ← memoryKB "VmRSS:"
  let elapsed := (← IO.monoMsNow) - start
  active.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "memory sampler failed")
  return (F, max after (← peak.get) - before, elapsed)

def sameObj : Option CObj → Option CObj → Bool
  | none, none => true
  | some a, some b => withPtrEq a b (fun _ =>
      eqB (cobjB.enc a ByteArray.empty) (cobjB.enc b ByteArray.empty))
      (by rintro rfl; exact (eqB_iff _ _).2 rfl)
  | _, _ => false

def treeData (ops : Array Tree.Op) :=
  ops.toList.map fun o => (o.id, trawC.enc o.raw, o.past)

def anchorData : Lines.Anchor → Nat × Nat
  | .start => (0, 0)
  | .stop => (1, 0)
  | .atom i => (2, i)

def edgeData (e : FEdge) := (anchorData e.1, anchorData e.2.1, e.2.2.1, e.2.2.2)

def sameFL (a b : FL) : Bool :=
  a.opsRev == b.opsRev && a.has.toList == b.has.toList && a.verts.toList == b.verts.toList &&
  a.edgesRev.map edgeData == b.edgesRev.map edgeData &&
  (a.inc.toList.map fun (i, es) => (i, es.map edgeData)) ==
    (b.inc.toList.map fun (i, es) => (i, es.map edgeData)) &&
  a.dead.toList == b.dead.toList && a.dels.toList == b.dels.toList

def sameRCData : FRC → FRC → Bool
  | .tree a ah, .tree b bh => treeData a == treeData b &&
      ah.toList.mergeSort (· ≤ ·) == bh.toList.mergeSort (· ≤ ·)
  | .lines a, .lines b => sameFL a b
  | _, _ => false

def sameRC (a b : FRC) : Bool := withPtrEq a b (fun _ => sameRCData a b)
  (by rintro rfl; cases a <;> simp [sameRCData, sameFL])

def sameOp (a b : Option COp) : Bool :=
  (a.map fun o => (o.id, lrawC.enc o.raw, o.chg, o.pos)) ==
    (b.map fun o => (o.id, lrawC.enc o.raw, o.chg, o.pos))

def sameAnc : Option NSet → Option NSet → Bool
  | none, none => true
  | some a, some b => withPtrEq a b (fun _ => a.toList == b.toList) (by rintro rfl; simp)
  | _, _ => false

/-- Check all fields, including subsets, optional cache entries, complete
ancestor sets, and every graph field. Equal ops and owner ancestor sets imply
equal hb for every pair, without a quadratic enumeration of those pairs. -/
def check (st F : FState) (R : Rd) (N : Need) (hashes : List Hash) : IO Nat := do
  let mut bad := 0
  let mut checks := 0
  let note := fun (label : String) (ok : Bool) => do
    if !ok then IO.println s!"mismatch {label}"
    return if ok then 0 else 1
  for (label, ok) in [
    ("main", F.main == st.main), ("storeOrder", F.storeOrder == st.storeOrder),
    ("nextId", F.nextId == st.nextId), ("nextChange", F.nextChange == st.nextChange),
    ("headIs", F.headIs == st.headIs),
    ("log", F.log.map (Record.codec Codec.bytes).enc == st.log.map (Record.codec Codec.bytes).enc)] do
    bad := bad + (← note label ok)
  for i in st.storeOrder.toList ++ N.changes ++ [0, st.nextChange, st.nextChange + 1] do
    bad := bad + (← note "mainSet" (F.mainSet.contains i == st.mainSet.contains i))
  for i in F.mainSet do
    bad := bad + (← note "mainSetSub" (st.mainSet.contains i))
  let fh := Std.HashSet.ofList (F.objs.objs.map (·.1))
  let sh := Std.HashSet.ofList hashes
  for h in hashes do bad := bad + (← note "objs" (fh.contains h == sh.contains h))
  for (h, _) in F.objs.objs do bad := bad + (← note "objsSub" (sh.contains h))
  for i in [0:1000] do
    let h := [UInt8.ofNat (i % 256)]
    bad := bad + (← note "objsAbsent" (fh.contains h == sh.contains h))
  for i in N.changes do
    bad := bad + (← note "changes" (sameObj F.changes[i]? st.changes[i]?))
    bad := bad + (← note "treeOps" (F.treeOps[i]?.map treeData == st.treeOps[i]?.map treeData))
    bad := bad + (← note "treeIds" (F.treeIds[i]? == st.treeIds[i]?))
    bad := bad + (← note "lineOps" (F.lineOps[i]? == st.lineOps[i]?))
    bad := bad + (← note "ancC" (sameAnc F.env.anc[i]? st.env.anc[i]?))
    for p in N.keys do
      bad := bad + (← note "snaps" (sameRC (F.snapAt i p) (st.snapAt i p)))
    if let some o := st.changes[i]? then
      for (t, _) in o.texts do
        bad := bad + (← note "texts" (F.texts[t]? == st.texts[t]?))
  for (i, o) in F.changes do
    bad := bad + (← note "changesSub" (sameObj (some o) st.changes[i]?))
  for (t, b) in F.texts do
    bad := bad + (← note "textsSub" (some b == st.texts[t]?))
  for p in N.keys do bad := bad + (← note "head" (sameRC (F.head.get p) (st.head.get p)))
  let ids := keyOpIds R N.keys
  let has := Std.HashSet.ofList ids
  for x in ids do
    checks := checks + 1
    bad := bad + (← note "env.ops" (sameOp F.env.ops[x]? st.env.ops[x]?))
    bad := bad + (← note "anc" (sameAnc F.env.anc[x]? st.env.anc[x]?))
    if let some o := F.env.ops[x]? then
      bad := bad + (← note "env.ids" (has.contains o.id))
      bad := bad + (← note "env.hbAnc" (sameAnc F.env.anc[o.chg]? st.env.anc[o.chg]?))
  -- Independently scan all loader cache entries to ensure no OpAt witness was
  -- omitted by keyOpIds or by the per-key writer lookup.
  for (_, lops) in st.lineOps do
    for (p, is) in lops do
      if N.keys.contains p then
        for x in is do bad := bad + (← note "OpAtCoverage" (has.contains x))
  IO.println s!"checked changes {N.changes.length}, ops {checks}, texts {F.texts.size}"
  return bad

def run (dir ws : String) : IO UInt32 := do
  unless ← (System.FilePath.mk s!"{ws}/.mochi/base").pathExists do
    throw (IO.userError s!"workspace base missing: {ws}")
  IO.println "footcheck_p3: BuildRd/build; complete hash inventory is an explicit extra input"
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let start ← IO.monoMsNow
  let .ok st := FState.loadB ob lb | throw (IO.userError "store load failed")
  IO.println s!"loaded {st.storeOrder.size} changes in {(← IO.monoMsNow) - start} ms"
  (← IO.getStdout).flush
  let wix := writersIx st
  let R := { Rd.ofState st with writers := fun p => wix.getD p [] }
  let hashes := st.objs.objs.map (·.1)
  let files := (st.head.toList.filterMap fun (p, _) => match p with
    | ["f", s] => s.toNat?
    | _ => none).toArray
  if files.size < 50 then throw (IO.userError "need at least 50 file keys")
  let mut seen : Std.HashSet Nat := {}
  let mut random : UInt64 := 270403
  let mut bad := 0
  let mut peakGrowth := 0
  let mut count := 0
  while count < 50 do
    random := random * 6364136223846793005 + 1442695040888963407
    let f := files[random.toNat % files.size]!
    if seen.contains f then continue
    seen := seen.insert f
    let N : Need := ⟨[treePath, fileKey f],
      ((R.writers (fileKey f)) ++ R.main.toList.getLast?.toList).eraseDups ++
        (if count == 0 then [0, R.nextChange + 1] else [])⟩
    let (F, growth, elapsed) ← measureBuild fun _ => build (⟨R, hashes⟩ : BuildRd) N
    peakGrowth := max peakGrowth growth
    IO.println s!"file {f} build {elapsed} ms; sampled peak resident increment {growth} kB"
    (← IO.getStdout).flush
    bad := bad + (← check st F R N hashes)
    count := count + 1
  let b : Bytes := [27, 4, 3]
  let .ok orphan := FState.loadB (frame b).toByteArray ByteArray.empty
    | throw (IO.userError "orphan fixture failed to load")
  if !(Rd.ofState orphan).hasObj (objHash b) || !orphan.log.isEmpty then bad := bad + 1
  let OF := buildWithInventory [objHash b] (Rd.ofState orphan) ⟨[], []⟩
  if !(OF.objs.objs.lookup (objHash b)).isSome then bad := bad + 1
  IO.println s!"files {count}; footprint build sampled peak resident increment {peakGrowth} kB (Rd.ofState sharing)"
  IO.println s!"process peak {(← memoryKB "VmHWM:")} kB"
  IO.println s!"mismatches {bad}"
  if peakGrowth ≥ 50 * 1024 then
    IO.println "footprint resident increment exceeds 50 MiB"
    return 1
  return if bad == 0 then 0 else 1

end P3Check

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, ws] => P3Check.run dir ws
  | _ => IO.eprintln "usage: footcheck_p3 STORE WORKSPACE"; return 1
