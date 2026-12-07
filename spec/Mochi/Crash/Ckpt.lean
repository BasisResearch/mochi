import Mochi.Crash.Node
import Mochi.Crash.Wal

/-!
# Writing the head checkpoint, crash-safely

`mochi` keeps a checkpoint of its loaded state in the file `head`
(`Impl/Fast/Ckpt.lean`). Load uses it only if it decodes and the log it
embeds is a prefix of the current log, so a stale checkpoint is harmless; what
must never happen is a checkpoint that mixes two writes or is torn in a way
that still decodes. The write follows the same discipline as recovery
(`Wal.lean`): a fresh copy in `head.tmp`, synced, renamed over `head`, then
the directory synced.

**Program** (`ckNode`): receive the bytes of a checkpoint, then

1. create `head.tmp`, or truncate it to empty if it exists;
2. write the bytes at offset 0, in full;
3. `fsync` `head.tmp`;
4. `rename` `head.tmp` over `head`;
5. `fsync` the directory, and report.

Any failed or short call stops the node (a crash restarts it, idle).

**Theorems**:

* `ckpt_atomic` (`CkptMain.lean`): in every execution with crashes from a
  clean, well-formed (`CkWF`) file system,
  at every point, what a read of `head` sees is its initial contents or
  exactly one of the byte strings the node began writing. This holds after
  power loss too: the rename is only issued after `head.tmp` is durable.
* `ckpt_live`: a write can finish with `head` then holding the bytes,
  durably. As stated (from any `fs`) the witnessing execution begins with a
  power loss that persists nothing, which makes the cache the durable state;
  after that it has no fault or crash.
-/

namespace Mochi.Crash

def headF : Name := "head"

/-- The steps of one checkpoint write. -/
inductive CkStep where
  | mk
  | clear
  | write
  | sync
  | rename
  | syncDir
  deriving DecidableEq, Repr

inductive CkCtl where
  | idle
  | begin (b : Bytes)
  | step (b : Bytes) (s : CkStep)
  | report (b : Bytes)
  | stop

inductive CkObs where
  /-- The node starts writing these bytes. -/
  | begin (b : Bytes)
  /-- The write of the bytes it began last finished. -/
  | done

def ckNext : CkCtl → Act Bytes CkObs CkCtl
  | .idle => .recv fun b => .begin b
  | .begin b => .emit (.begin b) (.step b .mk)
  | .step b .mk => .call (.create (tmp headF)) fun
      | .ok => .step b .write
      | .eexist => .step b .clear
      | _ => .stop
  | .step b .clear => .call (.trunc (tmp headF) 0) fun
      | .ok => .step b .write
      | _ => .stop
  | .step b .write => .call (.write (tmp headF) 0 b) fun
      | .wrote _ => .step b .sync
      | _ => .stop
  | .step b .sync => .call (.fsync (tmp headF)) fun
      | .ok => .step b .rename
      | _ => .stop
  | .step b .rename => .call (.rename (tmp headF) headF) fun
      | .ok => .step b .syncDir
      | _ => .stop
  | .step b .syncDir => .call .fsyncdir fun
      | .ok => .report b
      | _ => .stop
  | .report _ => .emit .done .idle
  | .stop => .stop

/-- The checkpoint writer as a node: boot is idle. -/
def ckNode : Prog Bytes CkObs := ⟨CkCtl, .idle, ckNext⟩

/-- What a read of name `n` sees. -/
def readName (fs : FS) (n : Name) : Option Bytes := (fs.dcache n).map fun i => (fs.files i).cache

/-- What is on disk under `n`. -/
def durName (fs : FS) (n : Name) : Option Bytes := (fs.ddur n).map fun i => (fs.files i).dur

/-- No pending operation anywhere, and reads see what is on disk. -/
def Clean (fs : FS) : Prop :=
  fs.dpend = [] ∧ fs.dcache = fs.ddur ∧ ∀ i, (fs.files i).pend = [] ∧ (fs.files i).cache = (fs.files i).dur

/-- The byte strings the node began writing. -/
def begun (os : List CkObs) : List Bytes := os.filterMap fun o => match o with
  | .begin b => some b
  | .done => none

/-- The directory is well formed for the writer: every cached name's inode was
allocated (is below `next`), and `head.tmp` is not a second name for `head`'s
inode. The empty file system satisfies it; without it the theorem is false
(`Proof/Ckpt.lean`, `ckpt_atomic_false`: a `create` reusing `head`'s inode
empties it).

`ckpt_atomic` (no torn or mixed checkpoint) is stated and proved in
`Crash/CkptMain.lean`. -/
structure CkWF (fs : FS) : Prop where
  bnd : ∀ n i, fs.dcache n = some i → i < fs.next
  sep : ∀ i, fs.dcache (tmp headF) = some i → fs.dcache headF ≠ some i
  /-- The store directory is durable: if it is not, a power loss removes it
  and `head` with it (the shell writes checkpoints only after the store
  protocol has made `.mochi` durable). -/
  dir : fs.rdur = true

/-- **Liveness**: with no faults, a write runs to its report, and then `head`
holds the bytes on disk and in the cache. -/
theorem ckpt_live (fs : FS) (b : Bytes) :
    ∃ fs', Exec ckNode (.begin b, fs) [.begin b, .done] (.idle, fs') ∧
      durName fs' headF = some b ∧ readName fs' headF = some b := by
  -- `fs` is arbitrary, so its cache and pending directory operations need not
  -- agree with its durable directory. First a power loss that persists nothing
  -- (the cache becomes the durable state); from there the write needs no crash.
  have hw : ∀ {fs : FS} {i : Ino}, fs.dcache (tmp headF) = some i →
      Step fs (.write (tmp headF) 0 b) (.wrote b.length) (fs.setFile i { fs.files i with
        cache := (FOp.write 0 (b.take b.length)).apply (fs.files i).cache,
        pend := (fs.files i).pend ++ [.write 0 (b.take b.length)] }) := by
    intro fs i h
    have := Step.write (j := b.length) (off := 0) (d := b) h (Nat.le_refl _)
    simpa [writeRet] using this
  -- (If the store directory was not durable, the power loss removes it.)
  let r := fs.rdur || fs.rpend
  let d₁ : Dir := if r then fs.ddur else fun _ => none
  let fs₁ : FS := FS.mk d₁ d₁ [] (fun i => File.mk (fs.files i).dur (fs.files i).dur []) fs.next r r false
  have hpl : PowerLoss fs fs₁ := by
    refine ⟨Or.inr rfl, rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun h => ?_⟩
    · have h' : r = false := h
      show d₁ = _; simp only [d₁, h']; rfl
    · have h' : r = true := h
      refine ⟨⟨0, Nat.zero_le _, ?_⟩, fun i => ⟨⟨0, Nat.zero_le _, Or.inl rfl⟩, rfl, rfl⟩⟩
      show d₁ = _; simp only [d₁, h']; rfl
  suffices h : ∃ fs', Exec ckNode (.begin b, fs₁) [.begin b, .done] (.idle, fs') ∧
      durName fs' headF = some b ∧ readName fs' headF = some b by
    obtain ⟨fs', he, hd, hr⟩ := h
    exact ⟨fs', .crash (Or.inr hpl) (.recv (v := b) rfl he), hd, hr⟩
  cases hT : fs₁.dcache (tmp headF) with
  | none =>
    have h1 : (DOp.create (tmp headF) fs₁.next).apply fs₁.dcache (tmp headF) = some fs₁.next := by
      simp [DOp.apply]
    refine ⟨_, .emit rfl (.call rfl (Step.create hT) (.call rfl (hw h1)
      (.call rfl (Step.fsync h1) (.call rfl (Step.rename h1) (.call rfl Step.fsyncdir (.emit rfl .refl)))))),
      ?_, ?_⟩
    · simp [durName, FS.setFile, applyDOps, fs₁, DOp.apply, File.empty, applyOps,
        FOp.apply]
    · simp [readName, FS.setFile, DOp.apply, File.empty, FOp.apply]
  | some j =>
    refine ⟨_, .emit rfl (.call rfl (Step.eexist hT) (.call rfl (Step.trunc hT) (.call rfl (hw hT)
      (.call rfl (Step.fsync hT) (.call rfl (Step.rename hT) (.call rfl Step.fsyncdir (.emit rfl .refl))))))),
      ?_, ?_⟩
    · have hT' : d₁ (tmp headF) = some j := hT
      simp [durName, FS.setFile, applyDOps, fs₁, DOp.apply, hT', applyOps, FOp.apply]
    · simp [readName, FS.setFile, DOp.apply, hT, FOp.apply]

end Mochi.Crash
