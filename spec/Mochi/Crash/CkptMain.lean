import Mochi.Crash.Proof.Ckpt

/-!
# The checkpoint write is never torn or mixed

Stated here, next to its proof (`Proof/Ckpt.lean`), as `t10` is in `Main.lean`.
The first statement, without `CkWF`, was false (`ckpt_atomic_false`).
-/

namespace Mochi.Crash

/-- **No torn or mixed checkpoint**: from a clean, well-formed file system, at
every point of every execution with crashes, a read of `head` sees its initial
contents or one of the byte strings the node began writing, in full; and so
does a read after one more crash. -/
theorem ckpt_atomic {fs₀ : FS} (h₀ : Clean fs₀) (hw : CkWF fs₀) {os : List CkObs} {cfg : CkCtl × FS}
    (he : Exec ckNode (ckNode.boot, fs₀) os cfg) :
    (readName cfg.2 headF = readName fs₀ headF ∨ ∃ b ∈ begun os, readName cfg.2 headF = some b) ∧
    ∀ fs', Crash cfg.2 fs' →
      readName fs' headF = readName fs₀ headF ∨ ∃ b ∈ begun os, readName fs' headF = some b :=
  Proof.ckpt_atomic_wf h₀ hw he

end Mochi.Crash
