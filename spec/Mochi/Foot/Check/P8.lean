import Mochi.Foot.After

/-! C27-S4-P8's check on a Cove copy (board: C27-S4-P8).

`footcheck_p8 STORE WS`:

1. **boot** -- `bootScan` on the store's two files, with the peak resident
   memory it took (the bar is under 1 GB; loading the same store peaks in the
   gigabytes). Prints the small state it found.
2. **errors** -- `bootScan` against `FState.loadB` on nine stores built from
   the copy (prefixes, torn tails, a duplicate submit, a landing of an
   unknown change, a submit of an unknown object): every result, value or
   message, must be the same.
3. **state** -- the whole store loaded (about 10 GB), and every small field of
   the boot scan compared with the loaded state's.

Each disagreement is counted; the last line is `mismatches N`. -/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- Resident and peak resident memory in MB (Linux `/proc`). -/
def memMB : IO (Nat × Nat) := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    let get (k : String) : Nat := ((s.splitOn "\n").find? (·.startsWith k)).map
      (fun l => ((l.drop k.length).trimAscii.toString.takeWhile Char.isDigit).toNat! / 1024)
      |>.getD 0
    return (get "VmRSS:", get "VmHWM:")
  catch _ => return (0, 0)

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- The small fields of a scan against a loaded state, as the names that differ. -/
def smallDiff (S : Small) (st : FState) : List String :=
  (if S.main == st.main then [] else ["main"]) ++
  (if S.storeOrder == st.storeOrder then [] else ["storeOrder"]) ++
  (if S.nextId == st.nextId then [] else ["nextId"]) ++
  (if S.nextChange == st.nextChange then [] else ["nextChange"]) ++
  (if S.headIs == st.headIs then [] else ["headIs"]) ++
  (if S.logRev.reverse == st.log then [] else ["log"]) ++
  (if st.storeOrder.toList.all fun i =>
      S.deps[i]? == (st.changes[i]?).map CObj.deps then [] else ["deps"]) ++
  (if st.storeOrder.toList.all fun i =>
      S.mainSet.contains i == st.mainSet.contains i then [] else ["mainSet"])

/-- The loaded state's reads. `writers` is left out: `writersIx` expands every
change and dedups its paths quadratically, which on Cove's import change is
minutes, so the writers are checked once at the end against the direct
formula (`writersDirect`). -/
def refRd (st : FState) : Rd2 :=
  { Rd2.ofRd { Rd.ofState st with writers := fun _ => [] } with
    inMain := fun i => st.mainSet.contains i }

/-- The changes that write `p`, in store order, read off the store. -/
def writersDirect (st : FState) (p : Path) : List ChangeId :=
  st.storeOrder.toList.filter fun i =>
    ((st.changes[i]?).map fun o => o.edits.any (fun e => e.key == p)).getD false

/-- A fingerprint of a snapshot at a key, enough to tell two apart. -/
def frcKey (x : FRC) : Array Nat × List Nat × List Nat × List Nat × List (Nat × List Nat) :=
  (x.ids, x.asLines.opsRev, x.asLines.verts.toList, x.asLines.dead.toList, x.asLines.dels.toList)

def objKey (o : Option CObj) : Option (ChangeId × List ChangeId × Nat × Nat) :=
  o.map fun c => (c.id, c.deps, c.edits.length, c.texts.length)

def opKey (o : Option COp) : Option (Nat × Nat × Nat) :=
  o.map fun c => (c.id, c.chg, c.pos)

/-- The reads `R` against the loaded state `st`, whose own reads are `ref`: at
every key of the head, every change in the store, the batch's changes and
their ops. -/
def rdDiff (R : Rd2) (st : FState) (ref : Rd2) (extraH : List Cli.Hash) : List String :=
  let ids := st.storeOrder.toList
  let keys := st.head.toList.map (·.1)
  let batch := ids.drop (ids.length - 3)
  let newIds := ids.drop (ids.length - 1)
  let oldIds := st.main.toList.drop (st.main.size - 5)
  -- the keys the batch writes, and forty more: a snapshot at a key is the
  -- key's whole graph, so every key of the head is the repository over again
  let keysC := newIds.flatMap (fun i => R.wrt i) ++ keys.take 40
  let opIds := batch.flatMap fun c =>
    (st.treeIds.getD c []) ++ (st.lineOps.getD c []).flatMap (·.2)
  -- `FObjs.get` is a list lookup over every object, so a hash costs the store:
  -- the last few submitted hashes and the batch's own, not all 16,894
  let hs := R.log.filterMap fun r => match r with | .submit h => some h | .land _ => none
  let hsample := hs.drop (hs.length - 20) ++ extraH
  (if R.main == ref.main then [] else ["main"]) ++
  (if R.storeOrder == ref.storeOrder then [] else ["storeOrder"]) ++
  (if R.nextId == ref.nextId then [] else ["nextId"]) ++
  (if R.nextChange == ref.nextChange then [] else ["nextChange"]) ++
  (if R.headIs == ref.headIs then [] else ["headIs"]) ++
  (if R.log == ref.log then [] else ["log"]) ++
  (if ids.all (fun i => objKey (R.obj i) == objKey (ref.obj i)) then [] else ["obj"]) ++
  (if hsample.all (fun h => R.hasObj h == ref.hasObj h) then [] else ["hasObj"]) ++
  (if keysC.all (fun p => frcKey (R.head p) == frcKey (ref.head p)) then [] else ["head"]) ++
  (if newIds.all (fun i => keysC.all fun p => frcKey (R.snap i p) == frcKey (ref.snap i p))
    then [] else ["snap"]) ++
  (if oldIds.all (fun i => keysC.all fun p =>
      frcKey (R.snap i p) == frcKey (ref.snap i p)) then [] else ["snapOld"]) ++
  (if opIds.all (fun x => opKey (R.op x) == opKey (ref.op x)) then [] else ["op"]) ++
  (if batch.all (fun i => (R.anc i).map (·.toList) == (ref.anc i).map (·.toList))
    then [] else ["anc"]) ++
  (if opIds.all (fun x => (R.text x).map (·.toList) == (ref.text x).map (·.toList))
    then [] else ["text"]) ++
  (if batch.all (fun i => (R.tops i).map (·.id) == (ref.tops i).map (·.id)) then [] else ["tops"]) ++
  (if batch.all (fun i => R.tids i == ref.tids i) then [] else ["tids"]) ++
  -- `Rd2.Agrees.lids` is about line keys: a change's ops at the tree key are
  -- its tree ops (`tops`), and `lidsOf` answers `[]` there
  (if batch.all (fun i => (keysC.filter (· != [])).all fun p => R.lids i p == ref.lids i p)
    then [] else ["lids"]) ++
  (if batch.all (fun i => keysC.all fun p => (R.wrt i).contains p == (ref.wrt i).contains p)
    then [] else ["wrt"]) ++
  (if ids.all (fun i => R.inMain i == ref.inMain i) then [] else ["inMain"])

/-- Both sides of a store, as one line. -/
def cmp (name : String) (ob lb : ByteArray) : IO Nat := do
  let scan := bootScan ob lb
  let load := FState.loadB ob lb
  match scan, load with
  | .error e, .error e' =>
    if e == e' then
      say s!"  {name}: both refused: {e.trimAscii}"
      return 0
    else
      say s!"  {name}: MISMATCH scan refused {e.trimAscii}, load refused {e'.trimAscii}"
      return 1
  | .ok S, .ok st =>
    let d := smallDiff S st
    if d.isEmpty then
      say s!"  {name}: both loaded, {S.storeOrder.size} changes, {S.main.size} on main"
      return 0
    else
      say s!"  {name}: MISMATCH fields {d}"
      return 1
  | .ok S, .error e' =>
    say s!"  {name}: MISMATCH scan took {S.storeOrder.size} changes, load refused {e'.trimAscii}"
    return 1
  | .error e, .ok st =>
    say s!"  {name}: MISMATCH scan refused {e.trimAscii}, load took {st.storeOrder.size} changes"
    return 1

def main (args : List String) : IO UInt32 := do
  let dir := args[0]!
  -- `boot`: the boot phase only (its peak, without the rest of the check)
  let bootOnly := args.contains "boot"
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  say s!"store {dir}: objects {ob.size} bytes, log {lb.size} bytes"
  let mut bad := 0
  -- 1. boot
  let t0 ← IO.monoMsNow
  match bootScan ob lb with
  | .error e => say s!"boot: refused: {e.trimAscii}"; return 1
  | .ok S =>
    let t1 ← IO.monoMsNow
    let (rss, peak) ← memMB
    say s!"boot: {S.storeOrder.size} changes, {S.main.size} on main, nextId {S.nextId}, \
nextChange {S.nextChange}, headIs {S.headIs}, log {S.logRev.length} records"
    say s!"boot: {t1 - t0} ms, rss {rss} MB, peak {peak} MB"
    if peak ≥ 1024 then
      say s!"boot: PEAK OVER THE BAR ({peak} MB, bar 1024 MB)"
      bad := bad + 1
    if bootOnly then
      say s!"mismatches {bad}"
      return (if bad == 0 then 0 else 1)
    -- 2. errors and prefixes, on short logs (so loading them is cheap)
    say "errors:"
    let (rs, ok) := readRecords Codec.bytes lb.toList
    unless ok do say "  the copy's log has a torn tail"; return 1
    let some rs := rs | say "  the copy's log has an undecodable record"; return 1
    let pre (k : Nat) : ByteArray := (writeRecords Codec.bytes (rs.take k)).toByteArray
    -- the first changes' objects only, so that loading each of these stores is cheap
    let obs := framesB ((readFramesB ob 0).1.take 120)
    for k in [0, 1, 2, 7, 40, 201] do
      bad := bad + (← cmp s!"log prefix {k}" obs (pre k))
    bad := bad + (← cmp "log torn tail" obs ((pre 40).extract 0 ((pre 40).size - 1)))
    bad := bad + (← cmp "objects torn tail" (obs.extract 0 (obs.size - 1)) (pre 40))
    -- a duplicate submit, a landing of an unknown change, a submit of an unknown object
    let dup : List (Record Cli.Hash) := (rs.take 40) ++ [(rs.head?.getD (.land 0))]
    bad := bad + (← cmp "duplicate submit" obs (writeRecords Codec.bytes dup).toByteArray)
    let unl : List (Record Cli.Hash) := (rs.take 40) ++ [.land 999999]
    bad := bad + (← cmp "land unknown change" obs (writeRecords Codec.bytes unl).toByteArray)
    let uns : List (Record Cli.Hash) := (rs.take 40) ++ [.submit (List.replicate 32 (7 : UInt8))]
    bad := bad + (← cmp "submit unknown object" obs (writeRecords Codec.bytes uns).toByteArray)
    -- objects truncated below the log: the submit of an object that is not there
    bad := bad + (← cmp "objects short" (framesB ((readFramesB ob 0).1.take 3)) (pre 40))
    -- 3. the whole store, loaded
    say "state:"
    let t2 ← IO.monoMsNow
    match FState.loadB ob lb with
    | .error e => say s!"  the copy does not load: {e.trimAscii}"; bad := bad + 1
    | .ok st =>
      let t3 ← IO.monoMsNow
      let (rss2, peak2) ← memMB
      say s!"  loaded in {t3 - t2} ms, rss {rss2} MB, peak {peak2} MB"
      let d := smallDiff S st
      if d.isEmpty then
        say s!"  the scan's small state is the loaded state's ({S.storeOrder.size} changes)"
      else
        say s!"  MISMATCH fields {d}"
        bad := bad + 1
    -- 4. the reads after six landings, against the loaded state's reads
    say "after:"
    let n := rs.length
    if n < 13 then
      say "  the copy's log is too short for six landings"
      bad := bad + 1
    else
      let k := n - 12
      let lb0 := (writeRecords Codec.bytes (rs.take k)).toByteArray
      let t4 ← IO.monoMsNow
      match FState.loadB ob lb0 with
      | .error e => say s!"  the truncated store does not load: {e.trimAscii}"; bad := bad + 1
      | .ok st0 =>
        let t5 ← IO.monoMsNow
        say s!"  loaded the store before the last six landings in {t5 - t4} ms \
({st0.storeOrder.size} changes, {st0.main.size} on main)"
        let mut cur := st0
        let mut R := refRd st0
        for j in List.range 6 do
          let ys := ((rs.drop (k + 2 * j)).take 2).map (Record.codec Codec.bytes).enc
          let aft := R.after ⟨fun h => cur.objs.get h⟩ [] ys
          match cur.extend [] ys, aft with
          | .error e, .error e' =>
            if e == e' then say s!"  landing {j + 1}: both refused: {e.trimAscii}"
            else
              say s!"  landing {j + 1}: MISMATCH extend refused {e.trimAscii}, reads refused {e'.trimAscii}"
              bad := bad + 1
          | .ok st1, .ok R1 =>
            let tj ← IO.monoMsNow
            let d := rdDiff R1 st1 (refRd st1) []
            if d.isEmpty then
              say s!"  landing {j + 1}: the reads after it are the state's \
({st1.main.size} on main, {(cur.head.toList.map (·.1)).length} keys, {(← IO.monoMsNow) - tj} ms)"
            else
              say s!"  landing {j + 1}: MISMATCH {d}"
              bad := bad + 1
            cur := st1
            R := R1
          | .ok st1, .error e' =>
            say s!"  landing {j + 1}: MISMATCH extend landed, reads refused {e'.trimAscii}"
            bad := bad + 1
            cur := st1
            R := refRd st1
          | .error e, .ok _ =>
            say s!"  landing {j + 1}: MISMATCH extend refused {e.trimAscii}, reads landed"
            bad := bad + 1
        -- batches that carry objects: one already in the file, and one fresh
        for (nm, xs) in [("a batch with an object already in the file",
              (match unframeB ob 0 with | some (p, _) => [p.toList] | none => [])),
            ("a batch with a fresh object", [[1, 2, 3]])] do
          match cur.extend xs [], R.after ⟨fun h => cur.objs.get h⟩ xs [] with
          | .ok st1, .ok R1 =>
            let d := rdDiff R1 st1 (refRd st1) (xs.map objHash)
            if d.isEmpty then say s!"  {nm}: the reads after it are the state's"
            else
              say s!"  {nm}: MISMATCH {d}"
              bad := bad + 1
          | .error e, .error e' =>
            if e == e' then say s!"  {nm}: both refused: {e.trimAscii}"
            else
              say s!"  {nm}: MISMATCH extend {e.trimAscii}, reads {e'.trimAscii}"
              bad := bad + 1
          | _, _ =>
            say s!"  {nm}: MISMATCH one of the two refused"
            bad := bad + 1
        -- the writers of a sample of keys, against the direct formula
        let wkeys := (cur.head.toList.map (·.1)).take 25
        -- the base `refRd` answers no writers (`writersIx` is too slow on Cove),
        -- so the batch's six landings must have appended exactly the writers the
        -- store gained: `writersIx_submit` says each change goes to the end
        if wkeys.all (fun p => writersDirect st0 p ++ R.writers p == writersDirect cur p) then
          say s!"  the writers of {wkeys.length} keys are the store's"
        else
          say "  MISMATCH writers"
          bad := bad + 1
        -- the batches `extend` refuses: the reads must refuse them the same way
        let bad1 : List (String × List Bytes) :=
          [("duplicate submit", [(Record.codec Codec.bytes).enc (rs.headD (.land 0))]),
           ("land unknown change", [(Record.codec Codec.bytes).enc (.land 999999)]),
           ("submit unknown object",
             [(Record.codec Codec.bytes).enc (.submit (List.replicate 32 (7 : UInt8)))]),
           ("undecodable record", [[255, 255, 255]])]
        for (nm, ys) in bad1 do
          match cur.extend [] ys, R.after ⟨fun h => cur.objs.get h⟩ [] ys with
          | .error e, .error e' =>
            if e == e' then say s!"  {nm}: both refused: {e.trimAscii}"
            else
              say s!"  {nm}: MISMATCH extend {e.trimAscii}, reads {e'.trimAscii}"
              bad := bad + 1
          | _, _ =>
            say s!"  {nm}: MISMATCH one of the two did not refuse"
            bad := bad + 1
    say s!"mismatches {bad}"
    return (if bad == 0 then 0 else 1)
