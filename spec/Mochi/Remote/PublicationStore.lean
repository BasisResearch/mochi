import Mochi.Foot.TreeQueryDenseLines
import Mochi.Foot.RefreshCached
import Mochi.Remote.PublicationIO

/-! Migration prepends one unreferenced object to the offline copy. Its digest
names a checked root, both WAL prefixes, the seed and the execution binding.
Normal appends cannot replace it. Worktree files are never authority. -/
namespace Mochi.Remote.Publication
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Foot

inductive Admission where
  | original
  | readOnly
  | installed (head : ChangeId) (digest : String)
  deriving DecidableEq

namespace Admission

private def tag := "\x00Mochi publication 1 "
private def size := tag.toUTF8.size + 20 + 1 + 64
private def invalid := "invalid publication binding; refusing to open the store"

/-- The leading zero is reserved. A numbered change starts with its positive id.
Read one bounded record, without reading any subsequent object. -/
def originalHeader (bytes : ByteArray) : Bool :=
  -- In a canonical nonempty legacy store the second byte is the first
  -- positive change number or a continuation of the length.
  bytes[1]? != some 0 && bytes.extract 2 (1 + tag.toUTF8.size) != tag.toUTF8.extract 1 tag.toUTF8.size

def anchor (bytes : ByteArray) : Except String (Option (ChangeId × String)) := do
  let start := (Codec.encNat size).length
  let mark := bytes.extract start (start + tag.toUTF8.size)
  if originalHeader bytes then return none
  let some (body,last) := unframeB bytes 0 | throw invalid
  unless last == start + size + 8 && mark == tag.toUTF8 do throw invalid
  let some fields := String.fromUTF8? (body.extract tag.toUTF8.size body.size) | throw invalid
  let [head,digest] := fields.splitOn " " | throw invalid
  let some n := head.toNat? | throw invalid
  unless head.length == 20 && n > 0 && digest.length == 64 && digest.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw invalid
  return some (n,digest)

/-- The opener attests the installed seed, checker and original WAL bytes.
A bad or missing attestation never falls back to the old planner. -/
def bind (record : Option (ChangeId × String)) (observed : Option (ChangeId × String)) : Except String Admission :=
  match record, observed with
  | none, _ => .ok .original
  | some (n,expected), some actual =>
    if actual == (n,expected) then .ok (.installed n expected) else .error invalid
  | _, _ => .error invalid

def checked : Admission → Bool
  | .original | .readOnly => false
  | .installed .. => true

def response (a : Admission) : String :=
  if a.checked then "checked publication 1\n" else "original admission\n"

def openStore : IO Admission := do
  let bytes ← try IO.FS.withFile Cli.objFile .read fun h => h.read 128
              catch e => if let .noFileOrDirectory .. := e then pure .empty else throw e
  let record ← IO.ofExcept (anchor bytes)
  let mut observed := none
  if record.isSome then
    let some root ← IO.getEnv "MOCHI_CHECKER_ROOT" | throw (IO.userError invalid)
    unless (root : System.FilePath).isAbsolute do throw (IO.userError invalid)
    let result ← IO.Process.output { cmd := "python3", args := #["-I", "-B",
      root ++ "/tools/publication_check.py", "--open-store"] }
    if result.exitCode == 0 then
      if let [head,digest] := result.stdout.trimAscii.toString.splitOn " " then
        if let some n := head.toNat? then observed := some (n,digest)
  IO.ofExcept (bind record observed)

/-- One eliminator for speculative checks, plan transformation and the WAL
continuation. In particular the legacy case never forces a strict reader. -/
@[inline] def apply {α : Type} (a : Admission) (old : Unit → α) (guarded : Unit → α) : α :=
  match a with
  | .original | .readOnly => old ()
  | .installed .. => guarded ()

def commit {α : Type} (a : Admission) (w : Writer) (state : Thunk (Except String StoreRd))
    (b : Crash.Batch) (key : Nat × Nat) (r : Option Receipt)
    (deny : Resp → α) (send : Crash.Batch → α) (ix : Index := {}) : α :=
  if a = .readOnly then deny (.fail "refused: read-only command produced a write.\n") else
  a.apply (fun _ => send b) fun _ =>
    match state.get with
    | .ok D =>
      if pinned ix D.reads then dispatch w (.ok D) b key r deny send ix
      else deny (.fail "refused: checked root lost its policy. Nothing written.\n")
    | .error e => deny (.fail e)

/-- Materialize the checked parent's numbered files lazily from compact
keys. A historical fork can leave headIs absent even with one tip. Keep
the numbered observation distinct from the aggregate head in that case. -/
def rootReader (cache : KeyCache) (R : Rd) : Rd :=
  let indexed := SnapshotJoinMemo.reader cache R
  match R.main.back? with
  | none => indexed
  | some n => memoSnapshotLazy indexed n

theorem rootReader_eq {R : Rd} {s : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok s) (I : s.Inv) (ag : R.Agrees s)
    {cache : KeyCache} (hc : cache.Valid R) : rootReader cache R = R := by
  unfold rootReader
  rw [SnapshotJoinMemo.reader_eq cache hl I ag hc]
  cases R.main.back? <;> simp [memoSnapshotLazy_eq]


/-- Issued only by the batch audit. The writer has no reader or history input. -/
structure Permit where
  private mk ::
  key : Nat × Nat
  batch : Crash.Batch

def prepare (a : Admission) (w : Writer) (state : Thunk (Except String StoreRd))
    (b : Crash.Batch) (key : Nat × Nat) (r : Option Receipt) (ix : Index) : Except Resp Permit :=
  a.commit w state b key r .error (fun accepted => .ok ⟨key,accepted⟩) ix

def Permit.matches (p : Permit) (key : Nat × Nat) (b : Crash.Batch) : Bool :=
  decide (p.key = key ∧ p.batch.objs = b.objs ∧ p.batch.recs = b.recs)

def resume {α : Type} (a : Admission) (b : Crash.Batch) (key : Nat × Nat)
    (p : Option Permit) (deny : Resp → α) (send : Crash.Batch → α) : α :=
  match a with
  | .original => send b
  | .readOnly => deny (.fail "refused: read-only command produced a write.\n")
  | .installed .. =>
    if p.any (·.matches key b) then send b
    else deny (.fail "refused: missing or stale publication audit. Nothing written.\n")

/-- The audited job, generation and both WAL streams must all match.
The permission refers to the folded batch, including its modes. -/
theorem prepared_matches {a : Admission} {w state b key r ix p}
    (h : a.prepare w state b key r ix = .ok p) (k : Nat × Nat) (c : Crash.Batch) :
    p.matches k c = true ↔ key = k ∧ b = c := by
  have issued : p = ⟨key,b⟩ := by
    unfold prepare commit apply dispatch at h
    split at h
    · contradiction
    cases a <;> simp only at h
    all_goals repeat' first | split at h | contradiction | (cases h; rfl)
  subst p
  cases b; cases c
  simp [Permit.matches]


/-- Numbered checkouts on clones do not need a server credential.
No unexpected publication through a read command can reach the WAL. -/
theorem readOnly_commit {α : Type} (w : Writer) (state : Thunk (Except String StoreRd))
    (b : Crash.Batch) (key : Nat × Nat) (r : Option Receipt)
    (deny : Resp → α) (send : Crash.Batch → α) (ix : Index) :
    ∃ why, readOnly.commit w state b key r deny send ix = deny why := by
  exact ⟨_,rfl⟩

def plan (a : Admission) (w : Writer) (state : Thunk (Except String StoreRd))
    (p : Plan) : Plan :=
  a.apply (fun _ => p) (fun _ => staged w state.get p)

def packed (a : Admission) (w : Writer) (state : Except String StoreRd)
    (p : PlanReplyB.Packed) (ix : Index) : PlanReplyB.Packed :=
  a.apply (fun _ => p) (fun _ => stage w state p ix)

def localAdmission (a : Admission) (w : Writer) (r : Option Receipt)
    (state : Thunk (Except String StoreRd)) (p : Plan) (ix : Index) : Plan :=
  if p.batch.isNone then p else
  let q := a.plan w state p
  match q.batch with
  | none => q
  | some b => a.commit w state b (0,0) r (fun e => ⟨none,[],e⟩) (fun _ => q) ix

/-- With no installed root, every pre-existing admission result and effect
is forwarded exactly, independently of pins or the worker environment. -/
theorem unmigrated {bytes : ByteArray} (old : originalHeader bytes = true)
    {a : Admission} {observed record} (read : anchor bytes = .ok record)
    (h : bind record observed = .ok a)
    {α : Type} (w : Writer) (state : Thunk (Except String StoreRd)) (b : Crash.Batch)
    (key : Nat × Nat) (r : Option Receipt) (deny : Resp → α) (send : Crash.Batch → α)
    (ix : Index) (p : Plan) (q : PlanReplyB.Packed) :
    a.checked = false ∧ a.plan w state p = p ∧ a.packed w state.get q ix = q ∧
    a.localAdmission w r state p ix = p ∧ a.commit w state b key r deny send ix = send b := by
  have empty : anchor bytes = .ok none := by simp [anchor,old]; rfl
  cases (Except.ok.inj (empty.symm.trans read))
  cases (show original = a from Except.ok.inj h)
  cases hb : p.batch <;> simp [checked,plan,packed,apply,localAdmission,commit,hb]

theorem installed_commit {n digest} {α : Type} {D : StoreRd} (w : Writer)
    (b : Crash.Batch) (key : Nat × Nat) (r : Option Receipt) (deny : Resp → α)
    (send : Crash.Batch → α) (ix : Index) (pin : pinned ix D.reads = true) :
    (installed n digest).commit w (Thunk.mk fun _ => .ok D) b key r deny send ix =
    dispatch w (.ok D) b key r deny send ix := by
  simp [commit,apply,Thunk.get,pin]

#print axioms unmigrated
end Admission
end Mochi.Remote.Publication
