import Mochi.Impl.Cli
import Mochi.Impl.Fast.Lines
import Mochi.Impl.Fast.Diff
import Mochi.Impl.Fast.Cli
import Mochi.Impl.Agent.CleanFast
import Mochi.Impl.Fast.Ckpt
import Mochi.Impl.Fast.CkptB
import Mochi.Forge.Fast

/-!
# Brute-force evidence for `Mochi.Impl`

Runs the executable core on random inputs and checks the statements of the
`Impl` theorems on each, plus differential checks against the executable
specifications (`Lines.specResults`, `Tree.specDenote`) and the list-level
reference flattenings (`graggleFlatten`, `treeFlatten`, themselves checked
against the Python specs by `DiffTests.lean`).

Usage: `lake exe impl_check SEED N` (N random repository scenarios).
-/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.TreeK Mochi.Impl.LinesS

/-! ## Random numbers -/

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : Nat × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)

def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next
  (if n = 0 then 0 else x % n, r)

def Rng.pick {α} [Inhabited α] (r : Rng) (l : List α) : α × Rng :=
  let (i, r) := r.below l.length
  (l[i]!, r)

/-! ## Failures -/

structure Ctx where
  fails : Array String := #[]
  checks : Nat := 0

abbrev M := StateM Ctx

def check (name : String) (b : Bool) : M Unit :=
  modify fun c => { c with checks := c.checks + 1, fails := if b then c.fails else c.fails.push name }

/-- Count an event (reported, not a failure). -/
def note (name : String) : M Unit :=
  modify fun c => { c with fails := c.fails.push ("#" ++ name) }

/-! ## Codecs, log, object store -/

def randBytes (r : Rng) (n : Nat) : Bytes × Rng := Id.run do
  let mut r := r
  let mut out := []
  for _ in [0:n] do
    let (x, r') := r.below 256
    r := r'
    out := out ++ [UInt8.ofNat x]
  return (out, r)

def checkLog (r : Rng) : M Rng := do
  let mut r := r
  let mut ps : List Bytes := []
  let (k, r1) := r.below 5
  r := r1
  for _ in [0:k] do
    let (n, r2) := r.below 40
    let (b, r3) := randBytes r2 n
    r := r3
    ps := ps ++ [b]
  let (n, r4) := r.below 30
  let (junk, r5) := randBytes r4 n
  r := r5
  check "readLog_frames" (readLog (frames ps) == ps)
  check "readLog_append" (readLog (frames ps ++ junk) == ps ++ readLog junk)
  let (pl, r6) := randBytes r 20
  let (kk, r7) := r6.below (frame pl).length
  r := r7
  check "readLog_torn" (readLog (frames ps ++ (frame pl).take kk) == ps)
  let rs : List (Record Bytes) := ps.map fun b => if b.length % 2 == 0 then .land b.length else .submit (objHash b)
  check "readRecords_write" (match readRecords Codec.bytes (writeRecords Codec.bytes rs) with
    | (some rs', true) => rs' == rs
    | _ => false)
  return r

def checkDiff (r : Rng) : M Rng := do
  let (n, r) := r.below 9
  let (m, r) := r.below 9
  let mut r := r
  let mut old : List (Nat × Bytes) := []
  let mut new : List Bytes := []
  for i in [0:n] do
    let (x, r') := r.below 3
    r := r'
    old := old ++ [(100 + i, [UInt8.ofNat x])]
  for _ in [0:m] do
    let (x, r') := r.below 3
    r := r'
    new := new ++ [[UInt8.ofNat x]]
  let base := [1, 2, 3]
  let (ops, ts, nx) := diffLines base old new 500
  let (fops, fts, fnx) := Fast.diffLinesF old new 500
  check "diffLinesF = diffLines" (fops.toList == ops.map (fun o => (o.id, o.raw)) &&
    fts.toList == ts && fnx == nx &&
    (ops.zipIdx.all fun (o, k) => o.past == base ++ (ops.take k).map (·.id)))
  return r

def checkObjStore (r : Rng) : M Rng := do
  -- a weak hash so collisions happen
  let hash : Bytes → Nat := fun b => (b.foldl (fun a x => a + x.toNat) 0) % 7
  let mut r := r
  let mut s : ObjStore Nat := ObjStore.empty
  let mut cache : List (Nat × Bytes) := []
  for _ in [0:12] do
    let (n, r1) := r.below 3
    let (b, r2) := randBytes r1 n
    r := r2
    match ObjStore.put hash b s with
    | some (h, s') =>
      check "get_put" (h == hash b && s'.get h == some b)
      check "get_mono" (s.objs.all fun p => s'.get p.1 == s.get p.1)
      s := s'
      cache := (h, b) :: cache
    | none => check "put_none_iff" (match s.get (hash b) with | some b' => b' != b | none => false)
    check "inv" (s.objs.all fun p => hash p.2 == p.1)
    check "cache_sound" (cache.all fun p => s.get p.1 == cache.lookup p.1)
  return r


def treeEq (a b : Option (List (Tree.Inode × Tree.Loc))) : Bool :=
  match a, b with
  | some x, some y => x.length == y.length && x.all (y.contains ·)
  | none, none => true
  | _, _ => false

/-! ## Random op-level histories -/

deriving instance Inhabited for Mochi.Lines.Anchor, Mochi.Lines.Raw, Mochi.Lines.Op, Mochi.Tree.Parent, Mochi.Tree.Kind, Mochi.Tree.Raw, Mochi.Tree.Op

/-- A random downward-closed past among earlier ops. -/
def randPast (r : Rng) (earlier : List (Nat × List Nat)) : List Nat × Rng := Id.run do
  let mut r := r
  let mut past : List Nat := []
  for (i, p) in earlier do
    let (k, r') := r.below 3
    r := r'
    if k != 0 && !past.contains i then past := (past ++ [i] ++ p).eraseDups
  return (past, r)

/-- Random line ops: anchors among earlier inserts in the past, deletes of
seen lines. With `wild`, anchors and pasts ignore causality. -/
def randLineOps (r : Rng) (n : Nat) (wild : Bool) : List Lines.Op × Rng := Id.run do
  let mut r := r
  let mut ops : List Lines.Op := []
  for i in [0:n] do
    let (past, r1) := randPast r (ops.map fun o => (o.id, o.past))
    r := r1
    let seen := ops.filter fun o => (wild || past.contains o.id) && match o.raw with | .ins .. => true | _ => false
    let anchors : List Lines.Anchor := [.start, .stop] ++ seen.map (.atom ·.id)
    let (k, r2) := r.below 3
    r := r2
    if k == 0 && !seen.isEmpty then
      let (x, r3) := r.pick seen
      r := r3
      ops := ops ++ [⟨i, .del x.id, past⟩]
    else
      let (u, r3) := r.pick anchors
      let (v, r4) := r3.pick anchors
      r := r4
      ops := ops ++ [⟨i, .ins u v, past⟩]
  return (ops, r)

def shuffle {α} [Inhabited α] (r : Rng) (l : List α) : List α × Rng := Id.run do
  let mut r := r
  let mut a := l
  let mut out := []
  for _ in [0:l.length] do
    let (i, r') := r.below a.length
    r := r'
    out := out ++ [a[i]!]
    a := a.eraseIdx i
  return (out, r)

def checkLineOps (r : Rng) : M Rng := do
  let (n, r) := r.below 9
  let (wild, r) := r.below 2
  let (ops, r) := randLineOps r n (wild == 0)
  let (perm, r) := shuffle r ops
  let (cut, r) := r.below (ops.length + 1)
  -- any application order and any split into a join gives G = canon ops
  let a := LSnap.apply (perm.take cut) LSnap.empty
  let b := LSnap.apply (perm.drop cut) LSnap.empty
  let j := LSnap.join a b
  for s in [LSnap.apply perm LSnap.empty, j] do
    let c := Lines.Incr.canon s.ops
    check "lines.Inv (any order)" (s.g.verts.all (c.verts.contains ·) && c.verts.all (s.g.verts.contains ·) &&
      s.g.edges.all (c.edges.contains ·) && c.edges.all (s.g.edges.contains ·) &&
      s.g.kills.all (c.kills.contains ·) && c.kills.all (s.g.kills.contains ·))
    check "join ops" (s.ops.all (ops.contains ·) && ops.all (s.ops.contains ·))
  -- soundness on any op set; completeness on histories in their own order
  let s := LSnap.apply ops LSnap.empty
  let fl := flatten s
  let ref := Lines.graggleFlatten ops
  if fl.isSome then check "flatten_sound (any ops)" (fl == ref)
  else if ref.isSome then note (if wild == 0 then "flatten incomplete (wild ops)" else "flatten incomplete (causal ops)")
  if Lines.zombie ops then note "zombie"
  -- C13: the engine backend's exact `clean` (fast path or brute force) agrees
  -- with the reference flattening on every op set, in every order and join
  for t in [s, LSnap.apply perm LSnap.empty, j] do
    check "Agent.cleanL = graggleFlatten.isSome" (Agent.cleanL t == ref.isSome)
  check "Agent.cleanBrute = graggleFlatten.isSome" (Agent.cleanBrute ops == ref.isSome)
  if !Agent.rankedRun s then note "cleanL used the brute force"
  -- compiled code runs `cleanLF` (the indexed snapshot) and `LSnap.applyF`
  -- (`@[csimp]`); both are proved equal, and compared here as well
  for t in [s, LSnap.apply perm LSnap.empty, j] do
    check "Agent.cleanLF = Agent.cleanL" (Agent.cleanLF t == Agent.cleanL t)
  let naive (l : List Lines.Op) (s0 : LSnap) : LSnap :=
    l.foldl (fun s o => if s.ops.contains o then s else LSnap.step o s) s0
  for (l, s0) in [(ops, LSnap.empty), (perm, LSnap.empty), (perm.drop cut, a)] do
    let x := LSnap.apply l s0
    let y := naive l s0
    check "LSnap.applyF = the list fold" (x.ops == y.ops && x.g == y.g)
  -- the fast snapshot: each op its own change, whose ancestors are its past
  let E : Fast.Env := ops.foldl (fun E o =>
    let E := (E.addOps o.id [(o.id, o.raw)]).1
    { E with anc := E.anc.insert o.id (o.past.foldl (fun s x => s.insert x) {}) }) {}
  let fs := Fast.FL.apply E (ops.map (·.id)) Fast.FL.empty
  check "fast flatten = flatten" (Fast.FL.flatten E fs == fl)
  let fa := Fast.FL.apply E ((perm.take cut).map (·.id)) Fast.FL.empty
  let fb := Fast.FL.apply E ((perm.drop cut).map (·.id)) Fast.FL.empty
  let fj := Fast.FL.join E fa fb
  check "fast join = join" (Fast.FL.flatten E fj == flatten j &&
    fj.edgesRev.length == j.g.edges.length)
  return r

def randTreeOps (r : Rng) (n : Nat) : List Tree.Op × Rng := Id.run do
  let mut r := r
  let mut ops : List Tree.Op := []
  for i in [0:n] do
    let (past, r1) := randPast r (ops.map fun o => (o.id, o.past))
    r := r1
    let made := ops.filterMap fun o => match o.raw with | .mk .. => some o.id | _ => none
    let parents : List Tree.Parent := .root :: made.map .inode
    let (k, r2) := r.below 4
    let (p, r3) := r2.pick parents
    let (nm, r4) := r3.pick ["a", "b", "c", "d", "e", "f", "g", "h"]
    r := r4
    if k == 0 || made.isEmpty then
      let (dir, r5) := r.below 2
      r := r5
      ops := ops ++ [⟨i, .mk p nm (if dir == 0 then .dir else .file), past⟩]
    else
      let (f, r5) := r.pick made
      r := r5
      ops := ops ++ [⟨i, if k == 1 then .rm f else .mv f p nm, past⟩]
  return (ops, r)

def checkTreeOps (r : Rng) : M Rng := do
  let (n, r) := r.below 8
  let (ops, r) := randTreeOps r n
  let fl := TreeK.flatten ⟨ops⟩
  if fl.isNone then note "tree conflict (random ops)"
  check "tree flatten = treeFlatten (random ops)" (treeEq fl (Tree.treeFlatten ops))
  if ops.length ≤ 6 then check "tree flatten = spec (random ops)" (treeEq fl (Tree.specDenote ops))
  let (perm, r) := shuffle r ops
  let (cut, r) := r.below (ops.length + 1)
  let j := TSnap.join (TSnap.apply (perm.take cut) TSnap.empty) (TSnap.apply (perm.drop cut) TSnap.empty)
  check "tree join ops" (j.ops.all (ops.contains ·) && ops.all (j.ops.contains ·))
  return r

/-! ## Random workspaces and repository scenarios -/

def linePool : List String := ["a", "b", "c", "d", "e", "", "f"]
def pathPool : List (List String) := [["x"], ["y"], ["d", "p"], ["d", "q"], ["d", "e", "r"], ["z"]]

def randFile (r : Rng) : Bytes × Rng := Id.run do
  let (n, r) := r.below 5
  let mut r := r
  let mut ls : List Bytes := []
  for _ in [0:n] do
    let (l, r') := r.pick linePool
    r := r'
    ls := ls ++ [l.toUTF8.toList]
  return (joinLines ls, r)

def randWorkspace (r : Rng) : Workspace × Rng := Id.run do
  let mut r := r
  let mut w : Workspace := []
  for p in pathPool do
    let (keep, r1) := r.below 3
    r := r1
    -- "d/e/r" and "d" style clashes are impossible: the pool has no file that
    -- is a prefix of another
    if keep != 0 then
      let (b, r2) := randFile r
      r := r2
      w := w ++ [(p, b)]
  return (mkWorkspace w, r)

def wsEq (a b : Workspace) : Bool :=
  a.length == b.length && a.all (b.contains ·) && b.all (a.contains ·)

/-- Per-key checks on a line snapshot. -/
def checkLines (s : LSnap) : M Unit := do
  let c := Lines.Incr.canon s.ops
  check "lines.Inv" (s.g.verts.all (c.verts.contains ·) && c.verts.all (s.g.verts.contains ·) &&
    s.g.edges.all (c.edges.contains ·) && c.edges.all (s.g.edges.contains ·) &&
    s.g.kills.all (c.kills.contains ·) && c.kills.all (s.g.kills.contains ·))
  let fl := flatten s
  if fl.isNone then note "lines conflict"
  check "flatten = graggleFlatten" (fl == Lines.graggleFlatten s.ops)
  check "build_eq" (Lines.Incr.build s.ops == some (LSnap.apply s.ops LSnap.empty).g)
  if s.ops.length ≤ 6 then
    let spec := if Lines.zombie s.ops then none else match Lines.specResults s.ops with
      | [d] => some d
      | _ => none
    check "flatten = spec" (fl == spec)
    note "lines spec compared"

def checkTree (s : TSnap) : M Unit := do
  let fl := TreeK.flatten s
  if fl.isNone then note "tree conflict"
  check "tree flatten = treeFlatten" (treeEq fl (Tree.treeFlatten s.ops))
  if s.ops.length ≤ 6 then
    check "tree flatten = spec" (treeEq fl (Tree.specDenote s.ops))
    note "tree spec compared"

/-- Store-level checks: head = content (as op sets), invariants, cost. -/
def checkStore (st : State) : M Unit := do
  let s := st.store
  let landed := s.repo.landed
  let keys := (treePath :: (landed.flatMap (·.writes))).eraseDups
  for p in keys do
    match p with
    | [] =>
      let hops := (s.head.get []).asTree.ops
      let lops : List Tree.Op := opsAt landed []
      check "head_eq_content (tree)" (hops.all (lops.contains ·) && lops.all (hops.contains ·))
      checkTree (s.head.get []).asTree
    | k :: ks =>
      let hops := (s.head.get (k :: ks)).asLines.ops
      let lops : List Lines.Op := opsAt landed (k :: ks)
      check "head_eq_content (lines)" (hops.all (lops.contains ·) && lops.all (hops.contains ·))
      checkLines (s.head.get (k :: ks)).asLines
      for c in landed do
        check "snap_sub_head" ((s.snapAt c.id (k :: ks)).asLines.ops.all (hops.contains ·))
        match c.deps with
        | d₀ :: rest =>
          let A := (s.snapAt d₀ (k :: ks)).asLines
          let L := (EStore.landSnap s c (k :: ks)).asLines
          let B := (EStore.mergeSnaps s (k :: ks) rest).asLines
          let W := L.g.edges.drop A.g.edges.length
          check "land_cost prefix" (L.g.edges.take A.g.edges.length == A.g.edges)
          check "land_cost bound" (W.length ≤ (Lines.edges (c.opsAt (k :: ks) : List Lines.Op)).length +
            (Lines.edges (B.ops.filter (· ∉ A.ops))).length)
        | [] => pure ()

def scenario (r : Rng) (steps : Nat) : M Rng := do
  let mut r := r
  let mut st := State.empty
  let mut fst : Fast.FState := default
  let mut fobjB : Bytes := []
  let mut flogB : Bytes := []
  let mut objB : Bytes := []
  let mut logB : Bytes := []
  let mut pending : List (ChangeId × Workspace) := []
  for _ in [0:steps] do
    let (act, r1) := r.below 4
    r := r1
    let (W, r2) := randWorkspace r
    r := r2
    if act == 0 && !pending.isEmpty then
      let ((c, Wc), r3) := r.pick pending
      r := r3
      pending := pending.filter (·.1 != c)
      match fst.land c with
      | some s =>
        fst := { s with log := fst.log ++ [.land c] }
        flogB := flogB ++ writeRecords Codec.bytes [.land c]
      | none => check "fast merge lands" false
      match st.store.land c with
      | some s =>
        st := { st with store := s, log := st.log ++ [.land c] }
        logB := logB ++ writeRecords Codec.bytes [.land c]
        note "merge"
        check "merged change checks out" (match checkout (st.changeView c) with
          | some W' => wsEq W' Wc
          | none => false)
      | none => check "merge lands" false
    else
      let on ← if act == 1 && !st.store.repo.main.isEmpty then do
          let (i, r4) := r.pick st.store.repo.main
          r := r4
          pure (some i)
        else pure none
      match fst.doSnapshot W on "t" "" [] with
      | .ok (s, acts) =>
        fst := s
        for a in acts do
          match a with
          | .append f b => if f == objFile then fobjB := fobjB ++ b else flogB := flogB ++ b
          | _ => pure ()
      | .error _ => check "fast doSnapshot ok" false
      match doSnapshot st W on "t" "" [] with
      | .ok (st', acts) =>
        for a in acts do
          match a with
          | .append f b => if f == objFile then objB := objB ++ b else logB := logB ++ b
          | _ => pure ()
        st := st'
        match on with
        | none => check "snapshot_lands" (match checkout st.headView with
            | some W' => wsEq W' W
            | none => false)
        | some _ => pending := pending ++ [(st.nextChange - 1, W)]
      | .error _ => check "doSnapshot ok" false
    checkStore st
    check "fast head checks out the same" (fst.headView.checkout == checkout st.headView)
    check "fast main = main" (fst.main.toList == st.store.repo.main)
    for i in st.store.repo.main do
      check "fast change view the same" ((fst.changeView i).checkout == checkout (st.changeView i))
    match Fast.FState.load fobjB flogB with
    | .ok f2 => check "fast load replays" (f2.main.toList == fst.main.toList &&
        f2.headView.checkout == fst.headView.checkout)
    | .error _ => check "fast load ok" false
    -- the files on disk replay to the same store
    match load objB logB with
    | .ok st2 => check "load replays" (st2.store.repo.main == st.store.repo.main &&
        st2.store.repo.store.length == st.store.repo.store.length)
    | .error _ => check "load ok" false
    -- change objects round-trip
    for c in st.store.repo.store do
      let o : ChangeObj := ⟨c, []⟩
      check "changeObj roundtrip" ((changeObjC.decode (changeObjC.enc o)).map (·.change.id) == some c.id)
  return r


/-! ## Checkpoint: `runC` against `Fast.run` -/

structure CD where
  objs : Bytes := []
  log : Bytes := []
  head : Bytes := []

def perfD (d : CD) : Action → CD
  | .append f b => if f == objFile then { d with objs := d.objs ++ b } else if f == logFile then { d with log := d.log ++ b } else d
  | .write f b => if f == objFile then { d with objs := b } else if f == logFile then { d with log := b } else d
  | _ => d

def outsOf (acts : List Action) : List String := acts.filterMap fun a => match a with
  | .out b => some (String.fromUTF8! b.toByteArray)
  | .err e => some ("ERR " ++ e)
  | _ => none

/-- Run `runC` like the shell: read the objects only if asked. -/
def shellC (cmd : Cmd) (d : CD) (files : List (List String × Bytes)) : CD × List Action := Id.run do
  let mut acts := Fast.runC cmd d.head d.log none files
  if let [.needObjects] := acts then acts := Fast.runC cmd d.head d.log (some d.objs) files
  let mut d := d
  let mut out := []
  for a in acts do
    match a with
    | .act x => d := perfD d x; out := out ++ [x]
    | .writeHead b => d := { d with head := b }
    | .needObjects => out := out ++ [.err "needObjects twice"]
  return (d, out)

/-- An action, comparable. -/
def cactSig : Fast.CAct → Nat × Bytes × String
  | .act (.out b) => (0, b, "")
  | .act (.err m) => (1, [], m)
  | .act (.mkdir d) => (2, [], d)
  | .act (.append f b) => (3, b, f)
  | .act (.write f b) => (4, b, f)
  | .act (.appendAfter f b) => (7, b, f)
  | .act (.rmtree d) => (8, [], d)
  | .act (.exit n) => (9, [], toString n)
  | .writeHead b => (5, b, "")
  | .needObjects => (6, [], "")

/-- `runCB`/`readCkptB`/`ckptB` against `runC`/`readCkpt`/`ckptC` (proved
equal: `runCB_eq`, `readCkptB_eq`, `BCodec.dec_eq`; checked here too). -/
def checkCkptB (cmd : Cmd) (d : CD) (files : List (List String × Bytes)) (r : Rng) : M Rng := do
  let ck := d.head.toByteArray
  for objs in [none, some d.objs] do
    let b := (Fast.runCB cmd ck d.log objs files).map Fast.CActB.toCAct
    let l := Fast.runC cmd d.head d.log objs files
    check "runCB = runC" (b.map cactSig == l.map cactSig)
  check "readCkptB = readCkpt"
    ((Fast.readCkptB ck).map (fun k => Fast.ckptC.enc k) == (Fast.readCkpt d.head).map (fun k => Fast.ckptC.enc k))
  -- a damaged copy: one byte changed, or cut short
  let (i, r) := r.below (d.head.length + 1)
  let (x, r) := r.below 256
  let bad := if x % 2 == 0 then d.head.take i else d.head.set i (UInt8.ofNat x)
  check "readCkptB = readCkpt (damaged)"
    ((Fast.readCkptB bad.toByteArray).map (fun k => Fast.ckptC.enc k) ==
      (Fast.readCkpt bad).map (fun k => Fast.ckptC.enc k))
  -- the codec at an arbitrary index of arbitrary bytes
  let arr := bad.toByteArray
  let (j, r) := r.below (arr.size + 1)
  check "ckptB.dec = ckptC.dec"
    ((Fast.ckptB.dec arr j).map (fun (k, e) => (Fast.ckptC.enc k, e)) ==
      (Fast.ckptC.dec (bad.drop j)).map (fun (k, rest) => (Fast.ckptC.enc k, arr.size - rest.length)))
  if let some k := Fast.readCkpt d.head then
    check "ckptB.enc = ckptC.enc" ((Fast.ckptB.enc k ByteArray.empty).toList == Fast.ckptC.enc k)
  return r

/-! ## The forge: the thin source and the owner index against `Api.answer`

`serveSt` (what `mochid` and `mochi forge` print) reads a thin store, with
no op's past (`Thin.answer_srcOfT`), and builds the owner index only for the
queries that use it (`answerIx_eq`). Here it is compared with `Api.answer` on
`Src.ofF`, the reference expansion with every past, for every query. -/

def forgeQueries (src : Forge.Repo.Src) : List Forge.Api.Query :=
  let paths := ((Forge.Repo.files src).getD []).map fun (_, p) => pathStr p
  [.changes, .files, .conflicts, .bundle, .tree "", .histories, .raws, .search "a", .search "x",
    .blame "nope"] ++
  paths.flatMap (fun p => [.blame p, .raw p, .history p, .tree p]) ++
  (src.store.map fun c => Forge.Api.Query.change c.id) ++ [.change 999999]

def checkForge (st : Fast.FState) : M Unit := do
  let ref := Forge.Api.Src.ofF st
  for q in forgeQueries ref do
    check "serveSt = Api.answer (thin source, owner index)"
      (outsOf (Forge.Fast.serveSt q st) == [Forge.Wire.encode (Forge.Api.answer ref q) ++ "\n"])

def scenarioC (r : Rng) (steps : Nat) : M Rng := do
  let mut r := r
  let mut dc : CD := (shellC .init {} []).1
  let mut df : CD := {}
  let mut oldHeads : List Bytes := [[]]
  for _ in [0:steps] do
    let (act, r1) := r.below 7
    r := r1
    let (W, r2) := randWorkspace r
    r := r2
    let mainLen := (match Fast.FState.load df.objs df.log with
      | .ok st => st.main.size | .error _ => 0)
    let (k, r3) := r.below (mainLen + 3)
    r := r3
    let cmd : Cmd := match act with
      | 0 => .snapshot "." none "a" "i" []
      | 1 => .snapshot "." (some (k + 1)) "b" "" []
      | 2 => .merge (k + 1)
      | 3 => .show none (some "x")
      | 4 => .show (some (k + 1)) none
      | 5 => .log
      | _ => .show none none
    -- now and then, the checkpoint is stale or damaged (a crash, a foreign file)
    let (z, r4) := r.below 10
    r := r4
    if z == 0 then
      -- a crash left an earlier checkpoint: pick one that decodes, if any
      let dec := oldHeads.filter fun h => (Fast.readCkpt h).isSome
      let (j, r6) := r.below (dec.length + 1)
      r := r6
      dc := { dc with head := (dec[j]?).getD (oldHeads.headD []) }
    if z == 1 then dc := { dc with head := [1, 2, 3] }
    if z == 2 then
      -- a checkpoint from an unrelated repository, or one ahead of a log that lost records
      let (W', r5) := randWorkspace r
      r := r5
      -- 17 snapshots, so it has written a checkpoint that decodes
      let mut fd := (shellC .init {} []).1
      for j in [0:17] do
        fd := (shellC (.snapshot "." none "f" (toString j) []) fd W').1
      if (Fast.readCkpt fd.head).isSome then note "foreign checkpoint decodes"
      dc := { dc with head := fd.head }
    if (Fast.readCkpt dc.head).isSome then note "load from a decodable checkpoint"
    r ← checkCkptB cmd dc W r
    let (dc', ac) := shellC cmd dc W
    let af := Fast.run cmd df.objs df.log W
    check "runC prints what Fast.run prints" (outsOf ac == outsOf af)
    oldHeads := dc.head :: oldHeads
    dc := dc'
    df := af.foldl perfD df
    check "runC's files = Fast.run's files" (dc.objs == df.objs && dc.log == df.log)
    match Fast.FState.load df.objs df.log with
    | .ok st => checkForge st
    | .error _ => pure ()
  return r

def main (args : List String) : IO UInt32 := do
  let seed := (args.getD 0 "1").toNat!
  let n := (args.getD 1 "100").toNat!
  let mut r : Rng := ⟨seed.toUInt64 * 2654435761 + 1⟩
  let mut ctx : Ctx := {}
  for _ in [0:n] do
    let (r', c) := (do
      let r ← checkLog r
      let r ← checkObjStore r
      let r ← checkDiff r
      let r ← checkDiff r
      let mut r := r
      for _ in [0:20] do
        r ← checkLineOps r
        r ← checkTreeOps r
      r ← scenarioC r 40
      scenario r 8 : M Rng).run ctx
    r := r'
    ctx := c
  let mut counts : List (String × Nat) := []
  for f in ctx.fails do
    counts := match counts.lookup f with
      | some k => (f, k + 1) :: counts.filter (·.1 != f)
      | none => (f, 1) :: counts
  let real := counts.filter fun (f, _) => !f.startsWith "#"
  IO.println s!"{n} scenarios, {ctx.checks} checks, {(real.map (·.2)).sum} failures"
  for (f, k) in counts do
    IO.println (if f.startsWith "#" then s!"  {f.drop 1}: {k}" else s!"  FAIL {f}: {k}")
  return if real.isEmpty then 0 else 1
