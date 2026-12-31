import Mochi.Foot.TreeQueryDenseLines
import Mochi.Foot.RefreshCached
import Mochi.Remote.PublicationIO

/-! Migration prepends one unreferenced object to the offline copy. Its digest
names a checked root, both WAL prefixes, the seed and the execution binding.
Normal appends cannot replace it. Worktree files are never authority. -/
namespace Mochi.Remote.Publication
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Foot

inductive Admission where
  | readOnly
  | installed (head : ChangeId) (digest : String)
  deriving DecidableEq

namespace Admission

private def tag := "\x00Mochi publication 1 "
private def size := tag.toUTF8.size + 20 + 1 + 64
private def invalid := "invalid publication binding; refusing to open the store"

/-- Writers require the complete authenticated first object. -/
def anchor (bytes : ByteArray) : Except String (ChangeId × String) := do
  let start := (Codec.encNat size).length
  let mark := bytes.extract start (start + tag.toUTF8.size)
  let some (body,last) := unframeB bytes 0 | throw invalid
  unless last == start + size + 8 && mark == tag.toUTF8 do throw invalid
  let some fields := String.fromUTF8? (body.extract tag.toUTF8.size body.size) | throw invalid
  let [head,digest] := fields.splitOn " " | throw invalid
  let some n := head.toNat? | throw invalid
  unless head.length == 20 && n > 0 && digest.length == 64 && digest.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw invalid
  return (n,digest)

def bind (expected : ChangeId × String) (actual : Option (ChangeId × String)) :
    Except String Admission :=
  if actual == some expected then .ok (.installed expected.1 expected.2) else .error invalid

theorem bound_iff {expected actual a} :
    bind expected actual = .ok a ↔
      actual = some expected ∧ a = .installed expected.1 expected.2 := by
  simp only [bind,beq_iff_eq]
  split <;> simp_all [eq_comm]

def openStore : IO Admission := do
  let _ ← checkLimit
  let bytes ← Mochi.Shell.Fs.readPrefix Cli.objFile 128
  let record ← IO.ofExcept (anchor bytes)
  let some root ← IO.getEnv "MOCHI_CHECKER_ROOT" | throw (IO.userError invalid)
  unless (root : System.FilePath).isAbsolute do throw (IO.userError invalid)
  let result ← IO.Process.output { cmd := "python3", args := #["-I", "-B",
    root ++ "/tools/publication_check.py", "--open-store"] }
  let observed : Option (ChangeId × String) := do
    guard (result.exitCode == 0)
    let [head,digest] := result.stdout.trimAscii.toString.splitOn " " | none
    return (← head.toNat?, digest)
  IO.ofExcept (bind record observed)

def commit {α : Type} (a : Admission) (w : Writer) (state : Thunk (Except String StoreRd))
    (b : Crash.Batch) (key : Nat × Nat) (r : Option Receipt)
    (deny : Resp → α) (send : Crash.Batch → α) (ix : Index := {}) : α :=
  if a = .readOnly then deny (.fail "refused: read-only command produced a write.\n") else
    dispatch w state.get b key r deny send ix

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
    unfold prepare commit dispatch at h
    split at h
    · contradiction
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

def localAdmission (a : Admission) (w : Writer) (r : Option Receipt)
    (state : Thunk (Except String StoreRd)) (p : Plan) (ix : Index) : Plan :=
  if p.batch.isNone then p else
  let q := staged w state.get p
  match q.batch with
  | none => q
  | some b => a.commit w state b (0,0) r (fun e => ⟨none,[],e⟩) (fun _ => q) ix

theorem localAdmission_batch {a : Admission} {w state r p b ix}
    (h : (a.localAdmission w r state p ix).batch = some b) :
    (staged w state.get p).batch = some b ∧ decision w state.get b (0,0) r ix = none := by
  unfold localAdmission at h
  split at h
  · simp_all
  dsimp only at h
  split at h
  · grind
  simp only [commit,dispatch] at h
  split at h
  · contradiction
  split at h
  · contradiction
  · grind

#print axioms localAdmission_batch

theorem installed_commit {n digest} {α : Type} {D : StoreRd} (w : Writer)
    (b : Crash.Batch) (key : Nat × Nat) (r : Option Receipt) (deny : Resp → α)
    (send : Crash.Batch → α) (ix : Index) :
    (installed n digest).commit w (Thunk.mk fun _ => .ok D) b key r deny send ix =
    dispatch w (.ok D) b key r deny send ix := by
  simp [commit,Thunk.get]

#print axioms bound_iff
end Admission
end Mochi.Remote.Publication
