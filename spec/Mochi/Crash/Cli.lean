import Mochi.Crash.Main
import Mochi.Impl.CliIO

/-!
# The CLI runs the WAL protocol

Every `mochi` process runs `wal` from its boot state, performing each system
call `walNext` asks for (`sys`, trusted to behave as `Step`, `docs/TCB.md`),
supplying the command's batch when `wal` asks for one, and exiting when it
reaches `serve` again (or stops). The next process starts after the previous
one exited (a kill, as far as the files are concerned) or after a power loss.

* `Run`: one process, as a relation; `CliTrace`: processes one after another,
  separated by crashes. `cli_exec`: every CLI trace is an execution of `wal`, so
  `cli_t10`, `cli_t10_stable`: T10 and stability hold for everything the CLI
  ever reports, and every acknowledged command is in every later report.
* `RecRun`: the boot until it reports (`recovered`) or stops.
  `cli_recover_exec`: it is an execution of `wal`. `cli_recover_disk`: when it
  reports, the files hold exactly what `Cli.run .recover` specifies, so
  `CliIO`'s reload theorems apply.
-/

namespace Mochi.Crash

open Mochi.Impl (frames readLog)

/-- The shell's recovery loop, as a relation. -/
inductive RecRun : Ctl → FS → Option (List Bytes × List Bytes) → FS → Prop
  | call {c fs x k r fs' out fs''} : walNext c = .call x k → Step fs x r fs' →
      RecRun (k r) fs' out fs'' → RecRun c fs out fs''
  | recovered {c fs o r k} : walNext c = .emit (.recovered o r) k → RecRun c fs (some (o, r)) fs
  | stop {c fs} : walNext c = .stop → RecRun c fs none fs

/-- The bytes a read of name `n` sees (empty if there is no such file). -/
def cached (fs : FS) (n : Name) : Bytes :=
  match fs.dcache n with
  | some i => (fs.files i).cache
  | none => []

/-- The two files as `CliIO`'s `Disk` sees them. -/
def toDisk (fs : FS) : Impl.Cli.Disk := ⟨cached fs objF, cached fs logF⟩

theorem recRun_exec {c : Ctl} {fs fs' : FS} {out : Option (List Bytes × List Bytes)}
    (h : RecRun c fs out fs') : ∀ {o r}, out = some (o, r) →
      ∃ c', Exec wal (c, fs) [.recovered o r] (c', fs') := by
  induction h with
  | call hn hs _ ih => intro o r he; obtain ⟨c', e⟩ := ih he; exact ⟨c', .call hn hs e⟩
  | recovered hn => intro o r he; cases he; exact ⟨_, .emit hn .refl⟩
  | stop => intro o r he; cases he

/-- A run of the boot is an execution of `wal` from a fresh start. -/
theorem cli_recover_exec {fs fs' : FS} {o r : List Bytes} (h : RecRun .bootO fs (some (o, r)) fs') :
    ∃ c, Exec wal (wal.boot, fs) [.recovered o r] (c, fs') :=
  recRun_exec h rfl

/-! ## The whole CLI -/

/-- One process: `wal` from `c`, without crashes, up to wherever it exits. -/
inductive Run : Ctl → FS → List Obs → Ctl → FS → Prop
  | refl {c fs} : Run c fs [] c fs
  | call {c fs x k r fs' os c'' fs''} : walNext c = .call x k → Step fs x r fs' →
      Run (k r) fs' os c'' fs'' → Run c fs os c'' fs''
  | recv {c fs k v os c'' fs''} : walNext c = .recv k → Run (k v) fs os c'' fs'' → Run c fs os c'' fs''
  | emit {c fs o k os c'' fs''} : walNext c = .emit o k → Run k fs os c'' fs'' → Run c fs (o :: os) c'' fs''

/-- Processes one after another from boot, each followed by a kill or a power loss. -/
inductive CliTrace : FS → List Obs → Prop
  | nil {fs} : CliTrace fs []
  | proc {fs os c fs' fs'' os'} : Run .bootO fs os c fs' → Crash fs' fs'' → CliTrace fs'' os' →
      CliTrace fs (os ++ os')

theorem run_exec {c c' : Ctl} {fs fs' : FS} {os : List Obs} (h : Run c fs os c' fs') :
    Exec wal (c, fs) os (c', fs') := by
  induction h with
  | refl => exact .refl
  | call hn hs _ ih => exact .call hn hs ih
  | recv hn _ ih => exact .recv hn ih
  | emit hn _ ih => exact .emit hn ih

theorem exec_trans' {a b c : wal.Ctl × FS} {os os' : List Obs}
    (h₁ : Exec wal a os b) (h₂ : Exec wal b os' c) : Exec wal a (os ++ os') c := by
  induction h₁ with
  | refl => exact h₂
  | call hn hs _ ih => exact .call hn hs (ih h₂)
  | recv hn _ ih => exact .recv hn (ih h₂)
  | emit hn _ ih => exact .emit hn (ih h₂)
  | crash hc _ ih => exact .crash hc (ih h₂)

/-- Every CLI trace is an execution of `wal` (from boot). -/
theorem cli_exec {fs : FS} {os : List Obs} (h : CliTrace fs os) : ∃ cfg, Exec wal (wal.boot, fs) os cfg := by
  induction h with
  | nil => exact ⟨_, .refl⟩
  | proc hr hc _ ih =>
    obtain ⟨cfg, e⟩ := ih
    exact ⟨cfg, exec_trans' (run_exec hr) (.crash hc e)⟩

/-- **T10 for the CLI.** Starting from a directory without a store, whatever any
`mochi` process reports, after any number of crashes and failed system calls,
is allowed by the batches issued before it: every acknowledged command whole. -/
theorem cli_t10 {os : List Obs} (h : CliTrace FS.empty os)
    (pre post : List Obs) (objs recs : List Bytes) (hos : os = pre ++ .recovered objs recs :: post) :
    Allowed (issued pre) objs recs := by
  obtain ⟨_, e⟩ := cli_exec h
  exact t10 e pre post objs recs hos

/-- **Stability for the CLI.** A later report extends every earlier one. -/
theorem cli_t10_stable {os : List Obs} (h : CliTrace FS.empty os)
    (pre mid post : List Obs) (o₁ r₁ o₂ r₂ : List Bytes)
    (hos : os = pre ++ .recovered o₁ r₁ :: mid ++ .recovered o₂ r₂ :: post) :
    o₁ <+: o₂ ∧ r₁ <+: r₂ := by
  obtain ⟨_, e⟩ := cli_exec h
  exact t10_stable e pre mid post o₁ r₁ o₂ r₂ hos

/-! ## What the loop leaves on disk -/

open Proof

/-- The contents recovery has read, for the states after both reads. -/
def cocl : Ctl → Option (Bytes × Bytes)
  | .mkTmp _ co cl | .clearTmp _ co cl | .writeTmp _ co cl | .syncTmp _ co cl
  | .renameTmp _ co cl | .syncDir co cl | .unmark co cl | .recovered co cl => some (co, cl)
  | _ => none

/-- What recovery read is what the files held when it started (`fs₀`). -/
def Track (fs₀ fs : FS) : Ctl → Prop
  | .readO => cached fs objF = cached fs₀ objF ∧ cached fs logF = cached fs₀ logF
  | .createO => cached fs₀ objF = [] ∧ cached fs logF = cached fs₀ logF
  | .readL co => co = cached fs₀ objF ∧ cached fs logF = cached fs₀ logF
  | .createL co => co = cached fs₀ objF ∧ cached fs₀ logF = []
  | .stop => True
  | c => cocl c = some (cached fs₀ objF, cached fs₀ logF)

/-- After both reads, every step keeps what was read (or stops). -/
theorem cocl_step {c : Ctl} {x : Call} {k : Ret → Ctl} (hc : cocl c ≠ none)
    (hn : walNext c = .call x k) (r : Ret) : k r = .stop ∨ cocl (k r) = cocl c := by
  cases c <;> simp [cocl] at hc <;> cases hn <;> cases r <;> simp [cocl]
  all_goals (split <;> simp [cocl])

theorem cached_create_other {fs : FS} {m n : Name} (hgs : GS fs) (hmn : n ≠ m) :
    cached (createFS fs m) n = cached fs n := by
  unfold cached
  show (match (DOp.create m fs.next).apply fs.dcache n with | some i => _ | none => _) = _
  rw [create_apply, if_neg hmn]
  cases hi : fs.dcache n with
  | none => rfl
  | some i =>
    show (if i = fs.next then File.empty else fs.files i).cache = _
    rw [if_neg (Nat.ne_of_lt (hgs.bnd _ (world_cache fs) n i hi))]

abbrev Triv : List Bytes → Prop := fun _ => True

theorem recRun_disk {c : Ctl} {fs fs' : FS} {out : Option (List Bytes × List Bytes)}
    (h : RecRun c fs out fs') :
    ∀ {fs₀ : FS}, Good Triv Triv [] ([], []) fs c → Track fs₀ fs c → ∀ {o r}, out = some (o, r) →
      cached fs' objF = valid (cached fs₀ objF) ∧ cached fs' logF = valid (cached fs₀ logF) ∧
      o = readLog (cached fs₀ objF) ∧ r = readLog (cached fs₀ logF) := by
  induction h with
  | stop => intro _ _ _ o r he; cases he
  | @recovered c fs o r k hn =>
    intro fs₀ hg ht o' r' he
    cases he
    cases c <;> try cases hn
    · simp [Track, cocl] at ht
    rename_i co cl
    obtain ⟨-, -, -, -, -, -, ⟨io, -, hco, hfo⟩, ⟨il, -, hcl, hfl⟩⟩ := hg
    simp only [Track, cocl, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [cached, hco, hfo]
    · simp only [cached, hcl, hfl]
  | @call c fs x k r fs' out fs'' hn hs _ ih =>
    intro fs₀ hg ht o' r' he
    have hgs := hg.2.1
    -- the next state is `Good`
    have hg' : Good Triv Triv [] ([], []) fs' (k r) := by
      cases c with
      | readO => exact good_readO hg hn hs
      | createO => exact good_createO hg hn hs
      | readL => exact good_readL hg hn hs
      | createL => exact good_createL hg hn hs
      | mkTmp => exact good_mkTmp hg hn hs
      | clearTmp => exact good_clearTmp hg hn hs
      | writeTmp => exact good_writeTmp hg hn hs
      | syncTmp => exact good_syncTmp hg hn hs
      | renameTmp => exact good_renameTmp hg hn hs
      | syncDir => exact good_syncDir hg hn hs
      | unmark => exact good_unmark hg hn hs
      | stop => cases hn
      | recovered => cases hn
      | _ => exact absurd ht (by simp [Track, cocl])
    refine ih hg' ?_ he
    -- the next state tracks the same reads
    by_cases hcc : cocl c = none
    · cases c with
      | readO =>
        cases hn
        obtain ⟨ho, hl⟩ := ht
        obtain ⟨rfl, hr⟩ := step_read hs
        rcases hr with rfl | ⟨hnone, rfl⟩ | ⟨i, hi, rfl⟩
        · trivial
        · exact ⟨by rw [← ho]; unfold cached; rw [hnone], hl⟩
        · exact ⟨by rw [← ho]; unfold cached; rw [hi], hl⟩
      | createO =>
        cases hn
        obtain ⟨h0, hl⟩ := ht
        rcases step_create hs with ⟨rfl, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl, rfl⟩
        · trivial
        · trivial
        · exact ⟨h0.symm, (cached_create_other hgs (Ne.symm objF_ne_logF)).trans hl⟩
      | readL co =>
        cases hn
        obtain ⟨hco, hl⟩ := ht
        obtain ⟨rfl, hr⟩ := step_read hs
        rcases hr with rfl | ⟨hnone, rfl⟩ | ⟨i, hi, rfl⟩
        · trivial
        · exact ⟨hco, by rw [← hl]; unfold cached; rw [hnone]⟩
        · show cocl (Ctl.mkTmp objF co _) = _
          simp only [cocl, hco, ← hl]; simp only [cached, hi]
      | createL co =>
        cases hn
        obtain ⟨hco, h0⟩ := ht
        rcases step_create hs with ⟨rfl, rfl | ⟨-, rfl⟩⟩ | ⟨-, rfl, rfl⟩
        · trivial
        · trivial
        · show cocl (Ctl.mkTmp objF co []) = _
          simp only [cocl, hco, h0]
      | stop => cases hn
      | _ => first | (simp [cocl] at hcc; done) | (simp [Track, cocl] at ht; done)
    · have ht' : cocl c = some (cached fs₀ objF, cached fs₀ logF) := by
        revert ht hcc; cases c <;> simp [Track, cocl]
      rcases cocl_step hcc hn r with he' | he'
      · rw [he']; trivial
      · have : cocl (k r) = some (cached fs₀ objF, cached fs₀ logF) := by rw [he']; exact ht'
        revert this
        cases k r <;> simp [Track, cocl]

theorem recRun_call {c : Ctl} {fs fs'' : FS} {out : Option (List Bytes × List Bytes)}
    (h : RecRun c fs out fs'') {x : Call} {k : Ret → Ctl} (hn : walNext c = .call x k) :
    ∃ r fs', Step fs x r fs' ∧ RecRun (k r) fs' out fs'' := by
  cases h with
  | call hn' hs h' => rw [hn] at hn'; cases hn'; exact ⟨_, _, hs, h'⟩
  | recovered hn' => rw [hn] at hn'; cases hn'
  | stop hn' => rw [hn] at hn'; cases hn'

theorem recRun_rec {c : Ctl} {fs fs' : FS} {out : Option (List Bytes × List Bytes)} {o r : List Bytes}
    {k : Ctl} (h : RecRun c fs out fs') (hn : walNext c = .emit (.recovered o r) k) :
    out = some (o, r) ∧ fs' = fs := by
  cases h with
  | call hn' => rw [hn] at hn'; cases hn'
  | recovered hn' => rw [hn] at hn'; cases hn'; exact ⟨rfl, rfl⟩
  | stop hn' => rw [hn] at hn'; cases hn'

theorem recRun_stop {fs fs' : FS} {out : Option (List Bytes × List Bytes)} (h : RecRun .stop fs out fs') :
    out = none := by
  cases h with
  | call hn => cases hn
  | recovered hn => cases hn
  | stop => rfl

/-- A boot read: `fs` is unchanged; what is read is the cached bytes, if any. -/
theorem boot_read {fs fs' : FS} {f : Name} {r : Ret} (hs : Step fs (.read f) r fs') :
    fs' = fs ∧ ∀ b, r = .data b → b = cached fs f := by
  obtain ⟨rfl, hr⟩ := step_read hs
  refine ⟨rfl, fun b hb => ?_⟩
  rcases hr with rfl | ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
  · cases hb
  · cases hb
  · cases hb; unfold cached; rw [hi]

/-- When the boot reports, the files hold the valid frames of what they held at
the start, and it reports their payloads. -/
theorem recRun_boot {fs fs' : FS} {o r : List Bytes} (hgs : GS fs) (hrt : Root fs .bootO)
    (h : RecRun .bootO fs (some (o, r)) fs') :
    cached fs' objF = valid (cached fs objF) ∧ cached fs' logF = valid (cached fs logF) ∧
      o = readLog (cached fs objF) ∧ r = readLog (cached fs logF) := by
  -- the three reads leave `fs` unchanged
  obtain ⟨r₁, fs₁, hs₁, h⟩ := recRun_call h rfl
  obtain ⟨he₁, hb₁⟩ := boot_read hs₁
  subst fs₁
  obtain ⟨co, hco, h⟩ : ∃ co : Option Bytes, (∀ b, co = some b → b = cached fs objF) ∧
      RecRun (.bootL co) fs (some (o, r)) fs' := by
    cases r₁ with
    | data b => exact ⟨some b, (fun b' e => by cases e; exact hb₁ b rfl), h⟩
    | _ => exact ⟨none, (fun _ e => by cases e), h⟩
  obtain ⟨r₂, fs₂, hs₂, h⟩ := recRun_call h rfl
  obtain ⟨he₂, hb₂⟩ := boot_read hs₂
  subst fs₂
  obtain ⟨cl, hcl, h⟩ : ∃ cl : Option Bytes, (∀ b, cl = some b → b = cached fs logF) ∧
      RecRun (.bootD co cl) fs (some (o, r)) fs' := by
    cases r₂ with
    | data b => exact ⟨some b, (fun b' e => by cases e; exact hb₂ b rfl), h⟩
    | _ => exact ⟨none, (fun _ e => by cases e), h⟩
  obtain ⟨r₃, fs₃, hs₃, h⟩ := recRun_call h rfl
  obtain ⟨he₃, -⟩ := boot_read hs₃
  subst fs₃
  change RecRun (match fastOK co cl r₃ with | some (co, cl) => Ctl.fastRec co cl | none => Ctl.mkdirS)
    fs (some (o, r)) fs' at h
  cases hf : fastOK co cl r₃ with
  | some p =>
    -- the fast path: nothing changes, and the files are valid
    obtain ⟨a, b⟩ := p
    have h' : RecRun (Ctl.fastRec a b) fs (some (o, r)) fs' := by rw [hf] at h; exact h
    obtain ⟨rfl, rfl, -, hva, hvb⟩ := Proof.fastOK_some hf
    have ha := hco a rfl
    have hb := hcl b rfl
    obtain ⟨he, rfl⟩ := recRun_rec h' rfl
    cases he
    subst ha; subst hb
    exact ⟨hva.symm, hvb.symm, rfl, rfl⟩
  | none =>
    replace h : RecRun Ctl.mkdirS fs (some (o, r)) fs' := by rw [hf] at h; exact h
    -- mkdir
    obtain ⟨r₄, fs₄, hs₄, h⟩ := recRun_call h rfl
    obtain ⟨h, hgs₄, hc₄, hr₄, hcf₄⟩ : RecRun .markS fs₄ (some (o, r)) fs' ∧ GS fs₄ ∧
        fs₄.rcache = true ∧ (fs₄.rdur = true ∨ fs₄.rpend = true) ∧ (∀ n, cached fs₄ n = cached fs n) := by
      rcases step_mkdir hs₄ with ⟨rfl, ⟨rfl, hrc⟩ | rfl⟩ | ⟨hrc, rfl, rfl⟩
      · exact ⟨h, hgs, hrc, hrt.2.1 hrc, fun _ => rfl⟩
      · cases recRun_stop h
      · exact ⟨h, ⟨hgs.inj, hgs.bnd, hgs.tmpOnly, hgs.tmpAll⟩, rfl, Or.inr rfl, fun _ => rfl⟩
    -- mark
    obtain ⟨r₅, fs₅, hs₅, h⟩ := recRun_call h rfl
    obtain ⟨h, hgs₅, hc₅, hr₅, hdy₅, hcf₅⟩ : RecRun .syncP fs₅ (some (o, r)) fs' ∧ GS fs₅ ∧
        fs₅.rcache = true ∧ (fs₅.rdur = true ∨ fs₅.rpend = true) ∧ fs₅.dcache dirtyF ≠ none ∧
        (∀ n, n ≠ dirtyF → cached fs₅ n = cached fs₄ n) := by
      rcases step_create hs₅ with ⟨rfl, rfl | ⟨hex, rfl⟩⟩ | ⟨-, rfl, rfl⟩
      · cases recRun_stop h
      · exact ⟨h, hgs₄, hc₄, hr₄, hex, fun _ _ => rfl⟩
      · refine ⟨h, gs_create hgs₄, hc₄, hr₄, ?_, fun n hn => cached_create_other hgs₄ hn⟩
        show (DOp.create dirtyF fs₄.next).apply fs₄.dcache dirtyF ≠ none
        rw [create_apply, if_pos rfl]; simp
    -- fsyncparent
    obtain ⟨r₆, fs₆, hs₆, h⟩ := recRun_call h rfl
    rcases step_fsyncparent hs₆ with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · have hdp : (fs₅.rdur || fs₅.rpend) = true := by rcases hr₅ with e | e <;> simp [e]
      have hg : Good Triv Triv [] ([], []) { fs₅ with rdur := fs₅.rdur || fs₅.rpend, rpend := false } .readO :=
        ⟨⟨fun _ _ => trivial, fun _ _ => trivial⟩, ⟨hgs₅.inj, hgs₅.bnd, hgs₅.tmpOnly, hgs₅.tmpAll⟩,
          root_of_true hc₅ hdp, dirtyInv_present hdy₅, hdy₅⟩
      have ht : Track fs { fs₅ with rdur := fs₅.rdur || fs₅.rpend, rpend := false } .readO :=
        ⟨(hcf₅ objF objF_ne_dirty).trans (hcf₄ objF), (hcf₅ logF logF_ne_dirty).trans (hcf₄ logF)⟩
      exact recRun_disk h hg ht rfl
    · cases recRun_stop h

/-- When the boot reports, the files hold what `Cli.run .recover` specifies.
`GS` (`Proof/World.lean`) says the directory is sane: in the cache and every
crash world, `objects`, `log` and their `.tmp` names are distinct files.
`Root fs .bootO` says the store directory is empty if it does not exist, and
durable or being created if it does. -/
theorem cli_recover_disk {fs fs' : FS} {o r : List Bytes} (hgs : Proof.GS fs) (hrt : Proof.Root fs .bootO)
    (h : RecRun .bootO fs (some (o, r)) fs') (files : List (List String × Impl.Bytes)) :
    toDisk fs' = (toDisk fs).performAll
      (Impl.Cli.run .recover (toDisk fs).objs (toDisk fs).log files) ∧
    o = readLog (toDisk fs).objs ∧ r = readLog (toDisk fs).log := by
  obtain ⟨ho, hl, rfl, rfl⟩ := recRun_boot hgs hrt h
  refine ⟨?_, rfl, rfl⟩
  have hw : (toDisk fs).performAll (Impl.Cli.run .recover (toDisk fs).objs (toDisk fs).log files) =
      ⟨valid (toDisk fs).objs, valid (toDisk fs).log⟩ := by
    simp [Impl.Cli.run, Impl.Cli.Disk.performAll, Impl.Cli.Disk.perform, Impl.Cli.say,
      Impl.Cli.objFile_ne_logFile, valid]
  rw [hw]
  show (⟨cached fs' objF, cached fs' logF⟩ : Impl.Cli.Disk) = _
  rw [ho, hl]; rfl

end Mochi.Crash

/-! ## What the shell needs from the core -/

namespace Mochi.Crash

open Mochi.Impl (frames readLog)

/-- What a `mochi` command appends, as a batch, and the rest of its actions
(its messages, printed once the batch is acknowledged). `none` if it appends
nothing; an error if an append is not whole frames (it always is). -/
def batchOf (acts : List Impl.Cli.Action) : Option Batch × List Impl.Cli.Action :=
  let to (f : String) : Bytes := (acts.filterMap fun a => match a with
    | .append g b => if g = f then some b else none
    | _ => none).flatten
  let x := to Impl.Cli.objFile
  let y := to Impl.Cli.logFile
  let msgs := acts.filter fun a => match a with | .append .. => false | _ => true
  if x.isEmpty ∧ y.isEmpty then (none, msgs)
  else if valid x = x ∧ valid y = y then (some ⟨readLog x, readLog y⟩, msgs)
  else (none, [.err "internal error: an append is not whole frames\n"])

/-- A batch the core produced appends exactly the command's bytes. -/
theorem batchOf_frames {acts : List Impl.Cli.Action} {b : Batch} {msgs : List Impl.Cli.Action}
    (h : batchOf acts = (some b, msgs)) :
    frames b.objs = (acts.filterMap fun a => match a with
      | .append g c => if g = Impl.Cli.objFile then some c else none
      | _ => none).flatten ∧
    frames b.recs = (acts.filterMap fun a => match a with
      | .append g c => if g = Impl.Cli.logFile then some c else none
      | _ => none).flatten := by
  unfold batchOf at h
  simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hv; cases h; exact ⟨hv.1, hv.2⟩
    · cases h

/-- The bytes the boot reported the files hold (the fast path's are already
valid; recovery leaves the valid frames). -/
def loadedOf : Ctl → Option (Bytes × Bytes)
  | .fastRec co cl => some (co, cl)
  | .recovered co cl => some (valid co, valid cl)
  | _ => none

end Mochi.Crash
