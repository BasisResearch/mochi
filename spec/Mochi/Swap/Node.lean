import Mochi.Swap.FS

/-!
# Executions with crashes, on a platform [trusted]

As `Mochi.Crash.Node`, with `Step` taken on platform `p`.

The structure of Perennial's `RealCrashNsteps` (`refs/perennial/Perennial/
GooseLang/CrashLang.lean`): a node has one program, its boot program. It runs
until it crashes; the crash kills it, and the node restarts the boot program
from any state the crash relation (`Crash`, `FS.lean`) allows. The restarted
program may crash in turn, any number of times. A stopped program can also
crash (that is how a process that exits gets restarted).

A program is a control-state machine: at each control state it makes a system
call and continues on its result, asks its environment for input (`recv`, any
value), emits an observation, or stops. Observations are what clients see
(acknowledgements) and what theorems talk about.

`crash_adequacy` is the proof rule: a property of the observations holds of
every execution with crashes if an invariant of (control state, file system,
observations so far) holds at boot, is preserved by every call outcome, input
and emission, and survives every crash into a restarted boot.
-/

namespace Mochi.Swap

/-- What a program does at a control state. -/
inductive Act (In Obs Ctl : Type) where
  | call (c : Call) (k : Ret → Ctl)
  | recv (k : In → Ctl)
  | emit (o : Obs) (k : Ctl)
  | stop

structure Prog (In Obs : Type) where
  Ctl : Type
  boot : Ctl
  next : Ctl → Act In Obs Ctl

variable {In Obs : Type}

/-- An execution with crashes of `P` from `(c, fs)`, with observations `os`. -/
inductive Exec (p : Plat) (P : Prog In Obs) : P.Ctl × FS → List Obs → P.Ctl × FS → Prop
  | refl {cfg} : Exec p P cfg [] cfg
  | call {c fs x k r fs' os cfg} : P.next c = .call x k → Step p fs x r fs' →
      Exec p P (k r, fs') os cfg → Exec p P (c, fs) os cfg
  | recv {c fs k v os cfg} : P.next c = .recv k →
      Exec p P (k v, fs) os cfg → Exec p P (c, fs) os cfg
  | emit {c fs o k os cfg} : P.next c = .emit o k →
      Exec p P (k, fs) os cfg → Exec p P (c, fs) (o :: os) cfg
  | crash {c fs fs' os cfg} : Crash fs fs' →
      Exec p P (P.boot, fs') os cfg → Exec p P (c, fs) os cfg

/-- The crash-invariant proof rule. `I c fs h` may depend on the observations
`h` emitted so far (in order). -/
theorem crash_adequacy (p : Plat) (P : Prog In Obs) (I : P.Ctl → FS → List Obs → Prop)
    (hcall : ∀ c fs h x k r fs', I c fs h → P.next c = .call x k → Step p fs x r fs' → I (k r) fs' h)
    (hrecv : ∀ c fs h k v, I c fs h → P.next c = .recv k → I (k v) fs h)
    (hemit : ∀ c fs h o k, I c fs h → P.next c = .emit o k → I k fs (h ++ [o]))
    (hcrash : ∀ c fs h fs', I c fs h → Crash fs fs' → I P.boot fs' h) :
    ∀ {cfg₀ os cfg}, Exec p P cfg₀ os cfg → ∀ h, I cfg₀.1 cfg₀.2 h → I cfg.1 cfg.2 (h ++ os) := by
  intro cfg₀ os cfg he
  induction he with
  | refl => intro h hi; simpa using hi
  | call hn hs _ ih => intro h hi; exact ih h (hcall _ _ _ _ _ _ _ hi hn hs)
  | recv hn _ ih => intro h hi; exact ih h (hrecv _ _ _ _ _ hi hn)
  | emit hn _ ih => intro h hi; have := ih (h ++ [_]) (hemit _ _ _ _ _ hi hn); simpa using this
  | crash hc _ ih => intro h hi; exact ih h (hcrash _ _ _ _ hi hc)

end Mochi.Swap
