import Mochi.Foot.Reads
import Mochi.Remote.WireB

/-! Differential driver only. It never writes either supplied store or
workspace. Every comparison includes the batch, server actions, and complete
encoded reply. The loaded oracle's residency is reported separately from
sampled growth while planning and encoding the streamed answer. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

namespace P7Check

def memoryKB (field : String) : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith field then
      return ((line.drop field.length).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

structure Encoded where
  batch : Option (List Bytes × List Bytes)
  server : ByteArray
  reply : ByteArray

def freeze (p : Plan) : Encoded :=
  ⟨p.batch.map (fun b => (b.objs, b.recs)),
   respForB version (.acts p.server), respForB version p.reply⟩

def same (a b : Encoded) : Bool :=
  a.batch == b.batch && eqB a.server b.server && eqB a.reply b.reply

/-- Include transients and reply encoding, with a 1 ms resident sampler. -/
def measure (f : Unit → Plan) : IO (Encoded × Nat × Nat) := do
  let before ← memoryKB "VmRSS:"
  let peak ← IO.mkRef before
  let active ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← active.get do
      peak.set (max (← peak.get) (← memoryKB "VmRSS:"))
      IO.sleep 1) .dedicated
  let start ← IO.monoMsNow
  let result ← IO.mkRef (freeze (f ()))
  let p ← result.get
  let after ← memoryKB "VmRSS:"
  let elapsed := (← IO.monoMsNow) - start
  active.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "memory sampler failed")
  return (p, max after (← peak.get) - before, elapsed)

def measureEncoded (f : Unit → Encoded) : IO (Encoded × Nat × Nat) := do
  let before ← memoryKB "VmRSS:"
  let peak ← IO.mkRef before
  let active ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← active.get do
      peak.set (max (← peak.get) (← memoryKB "VmRSS:"))
      IO.sleep 1) .dedicated
  let start ← IO.monoMsNow
  let result ← IO.mkRef (f ())
  let p ← result.get
  let after ← memoryKB "VmRSS:"
  let elapsed := (← IO.monoMsNow) - start
  active.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "memory sampler failed")
  return (p, max after (← peak.get) - before, elapsed)

theorem measureEncoded_freeze (f : Unit → Plan) :
    measureEncoded (fun _ => freeze (f ())) = measure f := rfl

partial def walkB (root : System.FilePath) (rel : List String := []) : IO (List (List String × ByteArray)) := do
  let mut files := []
  for e in ← (rel.foldl (· / ·) root).readDir do
    match (← e.path.metadata).type with
    | .dir => if !skipDir e.fileName then files := files ++ (← walkB root (rel ++ [e.fileName]))
    | .file => files := (rel ++ [e.fileName], ← IO.FS.readBinFile e.path) :: files
    | _ => pure ()
  return files

def dispatch (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (r : ReqB) (s : SnapB) : Plan :=
  if isAgentRead r then planReadF prov rows now R r s
  else if isWs r then planWsF prov rows now R r s
  else planOtherF prov rows now R r s

/-- Evaluate the loaded-state conflicts list with the existing proved
adjacency search. The source is still srcWith st (Thin.storeOfT st), independent
of the streamed reader and its small operation maps. -/
def loadedItems (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  let S := Mochi.Forge.Thin.storeOfT st
  let src := srcWith st S
  let M := mainOf st
  let fo := Mochi.Forge.Repo.files src
  let es := depPairs S
  let reach := reachA (adjOf es) (S.length + 1) es
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := readDropped src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    (treeConflicts src.tree).eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnQ src fo cf dr S M reach i fs)

theorem loadedItems_eq (rows : List (ChangeId × List Flag)) (st : FState) :
    loadedItems rows st = itemsC rows st := by
  rw [← itemsQ_eq]
  simp only [loadedItems, itemsQ, itemsWithQ, readDropped_eq]

/-- Only the conflicts evaluator is specialized. The equality below has no
invariant, table, collision or reader-agreement assumptions. -/
def referencePlan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (o l : ByteArray) (st : FState) : Plan :=
  match req, rows with
  | .agent (.conflicts j) _, some rs =>
    if prov && hotGate st then actionsPlan (itemsActs j (loadedItems rs st))
    else daemonPlan prov rows now req ⟨o, l, .ok st⟩
  | _, _ => daemonPlan prov rows now req ⟨o, l, .ok st⟩

theorem referencePlan_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (o l : ByteArray) (st : FState) :
    referencePlan prov rows now req o l st = daemonPlan prov rows now req ⟨o, l, .ok st⟩ := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case conflicts j =>
      cases rows with
      | none => rfl
      | some rs =>
        by_cases hg : (prov && hotGate st) = true
        · simp only [referencePlan, hg, ↓reduceIte]
          rw [daemon_rest prov (some rs) now (.conflicts j) inp o l st (.inl rfl)]
          simp only [restActions, hg, ↓reduceIte, loadedItems_eq, itemsActs_eq]
        · simp only [referencePlan, hg, Bool.false_eq_true, ↓reduceIte]


def freezeDispatchB (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (r : ReqB) (s : SnapB) : Encoded :=
  if isAgentRead r then freeze (planReadF prov rows now R r s)
  else if isWs r then freeze (planWsF prov rows now R r s)
  else
    let p := planOtherWireF prov rows now R r s
    ⟨p.1.map (fun b => (b.objs, b.recs)), respForB version (.acts p.2.1), p.2.2⟩

theorem freezeDispatchB_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (r : ReqB) (s : SnapB) :
    freezeDispatchB prov rows now R r s = freeze (dispatch prov rows now R r s) := by
  simp only [freezeDispatchB, dispatch]
  split
  · rfl
  · split
    · rfl
    · rw [planOtherWireF_eq]; rfl


/-- A deliberately empty retained state: the streamed planners must obtain
their observations from Rd, not accidentally from the reference snapshot. -/
def checkOne (label : String) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (o l : ByteArray) (st : FState) (r : ReqB) : IO (Nat × Nat) := do
  let R := Rd.ofState st
  let now := 270407
  let (got, peak, elapsed) ← measureEncoded fun _ => freezeDispatchB prov rows now R r ⟨o, l, .ok default⟩
  if label.startsWith "cove/" then
    IO.println s!"{label}: streamed plan ready in {elapsed} ms; peak increase {peak} kB; comparing loaded-state reference"
    (← IO.getStdout).flush
  let expected ← IO.mkRef (freeze (referencePlan prov rows now r o l st))
  let ok := same got (← expected.get)
  IO.println s!"{label}: {if ok then "ok" else "MISMATCH"}; plan+encode {elapsed} ms; sampled footprint RSS increase {peak} kB; reply {got.reply.size} bytes"
  (← IO.getStdout).flush
  return (if ok then 0 else 1, peak)

def applyBatch (d : Disk) (p : Plan) : Disk :=
  match p.batch with
  | none => d
  | some b => ⟨d.objs ++ frames b.objs, d.log ++ frames b.recs⟩

def loadDisk (d : Disk) : IO FState := do
  let .ok st := FState.loadB d.objs.toByteArray d.log.toByteArray
    | throw (IO.userError "fixture load failed")
  return st

/-- Successful claim/release transitions, cold branches, conflicts, invalid
inputs, absent ids, JSON and plain rendering, and non-agent variants. The
obligation marker below is test data, never an admitted Lean declaration. -/
def fixtures : IO Nat := do
  let content := "theorem pending : True := by\n  sorry\n"
  let seed : Disk := (⟨[], []⟩ : Disk).performAll
    (Fast.run (.snapshot "fixture" none "fixture" "seed" []) [] [] [(["Fixture.lean"], content.toUTF8.toList)])
  let st ← loadDisk seed
  let ob := seed.objs.toByteArray
  let lb := seed.log.toByteArray
  let some (oid, _, _) := (readQueue (Rd.ofState st)).head?
    | throw (IO.userError "obligation fixture was not recognized")
  let base := (Base.change (st.main.toList.getLast?.getD 0)).render.toUTF8
  let mut bad := 0
  for j in [false, true] do
    for (label, prov, rows, r) in [
      ("fixture/cold-conflicts", false, none, ReqB.agent (.conflicts j) {}),
      ("fixture/no-table", true, none, ReqB.agent (.conflicts j) {}),
      ("fixture/cold-table", false, some [], ReqB.agent (.conflicts j) {}),
      ("fixture/arbitrary-rows", true, some [(0, [.stale, .conflicted]), (1, [.clean])], ReqB.agent (.conflicts j) {}),
      ("fixture/obligations", true, some [], ReqB.agent (.obligations j) {}),
      ("fixture/claim", true, some [], ReqB.agent (.claim oid "owner" j) {}),
      ("fixture/release-unheld", true, some [], ReqB.agent (.release oid "owner" j) {}),
      ("fixture/unknown", true, some [], ReqB.agent (.claim "absent" "owner" j) {}),
      ("fixture/status-no-base", true, some [], ReqB.agent (.status "test" j) {}),
      ("fixture/status-absent-base", true, some [], ReqB.agent (.status "test" j) { base := (Base.change 999).render.toUTF8 }),
      ("fixture/status-conflict", true, some [], ReqB.agent (.status "test" j) { base := base }),
      ("fixture/ws-invalid", true, some [], ReqB.agent (.wsNew ".." none j) {}),
      ("fixture/ws-existing", true, some [], ReqB.agent (.wsNew "test" none j) { base := base }),
      ("fixture/ws-absent-base", true, some [], ReqB.agent (.wsNew "test" (some 999) j) {}),
      ("fixture/wsrm-invalid", true, some [], ReqB.agent (.wsRm ".." j) {}),
      ("fixture/wsrm-missing", true, some [], ReqB.agent (.wsRm "test" j) {}),
      ("fixture/wsrm", true, some [], ReqB.agent (.wsRm "test" j) { base := base }),
      ("fixture/forge", true, some [], ReqB.other (.forge .files)),
      ("fixture/search", true, some [], ReqB.other (.search ["sorries"])),
      ("fixture/other-agent", true, some [], ReqB.other (.agent (.obligations j) {}))] do
      bad := bad + (← checkOne label prov rows ob lb st r).1
  let claimReq := ReqB.agent (.claim oid "owner" true) {}
  let claimPlan := planReadF true (some []) 270407 (Rd.ofState st) claimReq ⟨ob, lb, .ok default⟩
  if claimPlan.batch.isNone then throw (IO.userError "successful claim produced no batch")
  let claimed := applyBatch seed claimPlan
  let cs ← loadDisk claimed
  for c in [ACmd.claim oid "owner" true, .claim oid "other" false,
      .release oid "other" true, .release oid "owner" false] do
    bad := bad + (← checkOne "fixture/claimed" true (some []) claimed.objs.toByteArray claimed.log.toByteArray cs (.agent c {})).1
  let releaseReq := ReqB.agent (.release oid "owner" false) {}
  let releasePlan := planReadF true (some []) 270407 (Rd.ofState cs) releaseReq
    ⟨claimed.objs.toByteArray, claimed.log.toByteArray, .ok default⟩
  if releasePlan.batch.isNone then throw (IO.userError "successful release produced no batch")
  let released ← loadDisk (applyBatch claimed releasePlan)
  if (readQueue (Rd.ofState released)).head?.bind (·.2.2) != none then
    throw (IO.userError "release did not clear the holder")
  -- Replay a forked archive. Head checkout must refuse without a batch.
  let cid := st.main.toList.getLast?.getD 0
  let branch := seed.performAll (Fast.run (.snapshot "fixture" (some cid) "a" "branch a" [])
    seed.objs seed.log [(["Fixture.lean"], "theorem a : True := by trivial\n".toUTF8.toList)])
  let bs ← loadDisk branch
  let a := bs.nextChange - 1
  let branch2 := branch.performAll (Fast.run (.snapshot "fixture" (some cid) "b" "branch b" [])
    branch.objs branch.log [(["Fixture.lean"], "theorem b : True := by trivial\n".toUTF8.toList)])
  let bs2 ← loadDisk branch2
  let b := bs2.nextChange - 1
  let both := (branch2.performAll (Fast.run (.merge a) branch2.objs branch2.log []) )
  let both := both.performAll (Fast.run (.merge b) both.objs both.log [])
  let bst ← loadDisk both
  if bst.frontier.length < 2 then throw (IO.userError "two-head fixture did not fork")
  for r in [ReqB.agent (.wsNew "test" none true) {},
      .agent (.wsNew "test" (some a) false) {},
      .agent (.status "test" true) { base := (Base.change a).render.toUTF8 }] do
    bad := bad + (← checkOne "fixture/two-head" true (some []) both.objs.toByteArray both.log.toByteArray bst r).1
  let denied := planWsF true (some []) 7 (Rd.ofState bst) (.agent (.wsNew "test" none true) {})
    ⟨both.objs.toByteArray, both.log.toByteArray, .ok bst⟩
  let .acts reply := denied.reply | throw (IO.userError "expected a checkout refusal")
  if denied.batch.isSome || !denied.server.isEmpty || exitOf reply != some exitFailed then
    throw (IO.userError "forked archive allowed a checkout")
  -- The old conflicted revision is an archive fixture, never a command.
  let obj : CObj := ⟨bst.nextChange, [a,b], [], ⟨"fixture","archived conflict"⟩, [], []⟩
  let bytes := cobjC.enc obj
  let rs : List (Record Cli.Hash) := [.submit (objHash bytes), .land obj.id]
  let merged := both.performAll [.append objFile (frame bytes), .append logFile (writeRecords Codec.bytes rs)]
  let mst ← loadDisk merged
  let m := mst.main.toList.getLast?.getD 0
  if (viewFilesV (readView (Rd.ofState mst) m)).isSome then
    throw (IO.userError "conflicted-file fixture was unexpectedly clean")
  for r in [ReqB.agent (.wsNew "test" (some m) true) {},
      .agent (.status "test" false) { base := (Base.change m).render.toUTF8 }] do
    bad := bad + (← checkOne "fixture/conflicted-file-sides" true (some []) merged.objs.toByteArray merged.log.toByteArray mst r).1
  let .ok empty := FState.loadB .empty .empty | throw (IO.userError "empty load")
  bad := bad + (← checkOne "fixture/empty-ws" true none .empty .empty empty (.agent (.wsNew "test" none false) {})).1
  bad := bad + (← checkOne "fixture/empty-pull" true none .empty .empty empty (.other (pullReq [] []))).1
  return bad

def run (dir ws : String) : IO UInt32 := do
  IO.println "footcheck_p7: referencePlan_eq proves optimized full-plan reference = daemonPlan"
  let mut bad ← fixtures
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let start ← IO.monoMsNow
  let .ok st := FState.loadB ob lb | throw (IO.userError "Cove load failed")
  IO.println s!"loaded {st.storeOrder.size} changes in {(← IO.monoMsNow) - start} ms; oracle resident {(← memoryKB "VmRSS:")} kB"
  (← IO.getStdout).flush
  unless hotGate st do throw (IO.userError "Cove hot gate failed")
  let files ← walkB ws
  let base ← IO.FS.readBinFile s!"{ws}/.mochi/base"
  let tip := st.main.toList.getLast?.getD 0
  let mut peak := 0
  for (label, req) in [
    ("cove/conflicts", ReqB.agent (.conflicts true) {}),
    ("cove/status", ReqB.agent (.status "copy" true) { files := files, base := base }),
    ("cove/obligations", ReqB.agent (.obligations true) {}),
    ("cove/claim-absent", ReqB.agent (.claim "absent" "copy" false) {}),
    ("cove/release-absent", ReqB.agent (.release "absent" "copy" true) {}),
    ("cove/ws-new-head", ReqB.agent (.wsNew "copy" none false) {}),
    ("cove/ws-new-base", ReqB.agent (.wsNew "copy" (some tip) true) {}),
    ("cove/ws-rm", ReqB.agent (.wsRm "copy" false) { base := base }),
    ("cove/pull-empty-client", ReqB.other (pullReq [] []))] do
    let (n, growth) ← checkOne label true (some []) ob lb st req
    bad := bad + n
    peak := max peak growth
  IO.println s!"footprint sampled peak resident increase {peak} kB (plan+encode; Rd.ofState sharing)"
  IO.println s!"process peak {(← memoryKB "VmHWM:")} kB"
  IO.println s!"mismatches {bad}"
  return if bad == 0 then 0 else 1

end P7Check

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, ws] => P7Check.run dir ws
  | _ => IO.eprintln "usage: footcheck_p7 STORE WORKSPACE"; return 1
