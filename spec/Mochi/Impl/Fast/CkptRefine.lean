import Mochi.Impl.Fast.Ckpt
import Mochi.Impl.Fast.CliRefine
import Mochi.Impl.Fast.Proof.CkptBody

/-!
# The checkpointed `mochi` refines the replaying one

`CDisk` is the three files `mochi` keeps, `shellRun` is what the shell does
(run `runC` without the objects file, and again with it if asked), and
`CReach` is the files `mochi` produces from `mochi init` by any commands,
where at any point a crash may leave the checkpoint as any checkpoint written
since that `init` (`ckpt_atomic`: never torn or mixed) or as unreadable bytes.
A second `mochi init` starts a new history (`CReach.init` from any files).

Why "since that `init`": a checkpoint written before a re-init is validated
only by its embedded log, whose records name objects by hash, so a new history
could reproduce the same log bytes with different objects if two of them
collided under SHA-256 (counterexample found while proving). `init` overwrites
the checkpoint; if that write were lost to a crash, only such a collision
could make the stale checkpoint be accepted.

* `runC_refines`: on such files, every command (but `recover`, which the shell
  runs as the WAL protocol) emits exactly the actions `Fast.run` emits on the
  same objects and log. The checkpoint changes how long a load takes, never
  what `mochi` does.
* `creach_disk`: so the objects and log of `CReach` files evolve as under
  `Fast.run`. (Composing this with `twin_outputs` to reach the reference `mochi`
  is a corollary not yet written out as a theorem.)

Scope: `CReach` has crashes of the checkpoint only. A crash of the objects or
log files, and `mochi recover` between commands, are not modelled here; the
shell appends to those files without `fsync` (`docs/TCB.md`).
-/

namespace Mochi.Impl.Fast

open Cli

structure CDisk where
  objs : Bytes := []
  log : Bytes := []
  head : Bytes := []

def CDisk.disk (d : CDisk) : Disk := ⟨d.objs, d.log⟩

def CDisk.perform (d : CDisk) : CAct → CDisk
  | .act a => let e := d.disk.perform a; { d with objs := e.objs, log := e.log }
  | .writeHead b => { d with head := b }
  | .needObjects => d

def CDisk.performAll (d : CDisk) (acts : List CAct) : CDisk := acts.foldl CDisk.perform d

/-- What the shell runs: without the objects file first, with it if asked. -/
def shellRun (c : Cmd) (files : List (List String × Bytes)) (d : CDisk) : List CAct :=
  match runC c d.head d.log none files with
  | [.needObjects] => runC c d.head d.log (some d.objs) files
  | acts => acts

/-- The plain actions among checkpointed ones. -/
def cacts (acts : List CAct) : List Action := acts.filterMap fun a => match a with
  | .act x => some x
  | _ => none

/-- The checkpoints a list of actions writes. -/
def headsOf (acts : List CAct) : List Bytes := acts.filterMap fun a => match a with
  | .writeHead b => some b
  | _ => none

/-- Files produced by `mochi`, with `hs` the checkpoints written so far. -/
inductive CReach : CDisk → List Bytes → Prop
  | init (d : CDisk) : CReach (d.performAll (shellRun .init [] d)) (headsOf (shellRun .init [] d))
  | cmd {d : CDisk} {hs : List Bytes} (c : Cmd) (files : List (List String × Bytes)) :
      CReach d hs → c ≠ .recover → c ≠ .init →
      CReach (d.performAll (shellRun c files d)) (hs ++ headsOf (shellRun c files d))
  /-- A crash left an earlier checkpoint. -/
  | stale {d : CDisk} {hs : List Bytes} {h : Bytes} : CReach d hs → h ∈ hs → CReach { d with head := h } hs
  /-- The checkpoint is unreadable (missing, foreign junk). -/
  | junk {d : CDisk} {hs : List Bytes} {h : Bytes} : CReach d hs → readCkpt h = none →
      CReach { d with head := h } hs

/-! ## Proof

The invariant of `CReach` files (`CInv`): the objects and log are files the
fast `mochi` loads in full (`FGood`), and the head and every checkpoint written
since `init` is unreadable or a checkpoint for them (`CkInv`: it covers a prefix
the files extend by whole frames and records, and describes that prefix's state). -/

theorem CDisk.performAll_disk : ∀ (d : CDisk) (acts : List CAct),
    (d.performAll acts).disk = d.disk.performAll (actsOf acts)
  | d, [] => rfl
  | d, a :: acts => by
    show (CDisk.performAll (d.perform a) acts).disk = _
    rw [CDisk.performAll_disk]
    cases a with
    | act x => rfl
    | writeHead b => rfl
    | needObjects => rfl

theorem CDisk.performAll_head : ∀ (d : CDisk) (acts : List CAct),
    (d.performAll acts).head = (headsIn acts).getLast?.getD d.head
  | d, [] => rfl
  | d, a :: acts => by
    show (CDisk.performAll (d.perform a) acts).head = _
    rw [CDisk.performAll_head]
    cases a with
    | act x => rfl
    | writeHead b =>
      show ((headsIn acts).getLast?.getD b) = ((b :: headsIn acts).getLast?.getD d.head)
      cases h : headsIn acts with
      | nil => rfl
      | cons y ys => rw [List.getLast?_cons_cons]; rfl
    | needObjects => rfl

theorem getLast_getD_mem {l : List Bytes} {x : Bytes} : l.getLast?.getD x = x ∨ l.getLast?.getD x ∈ l := by
  cases h : l.getLast? with
  | none => exact .inl rfl
  | some y => exact .inr (List.mem_of_getLast? h)

def CInv (d : CDisk) (hs : List Bytes) : Prop :=
  ∃ B, FGood d.objs d.log B ∧ ∀ h ∈ d.head :: hs, CkInv d.objs d.log h

theorem shellRun_eq (c : Cmd) files (d : CDisk) : shellRun c files d = shellR c files d.head d.log d.objs := rfl

theorem readCkpt_nil : readCkpt [] = none := by
  unfold readCkpt; rw [readFrames_nil]

theorem cinv_init (d : CDisk) : CInv (d.performAll (shellRun .init [] d)) (headsOf (shellRun .init [] d)) := by
  have e : shellRun .init [] d = (Fast.run .init [] [] []).map .act ++ [.writeHead []] := rfl
  have hd : d.performAll (shellRun .init [] d) = { objs := [], log := [], head := [] } := by
    rw [e]
    simp [CDisk.performAll, CDisk.perform, Fast.run, CDisk.disk, Disk.perform, say, objFile_ne_logFile,
      show (objFile = logFile) = False by simp [objFile, logFile]]
  have hh : headsOf (shellRun .init [] d) = [[]] := by
    rw [e]; simp [headsOf, Fast.run]
  rw [hd, hh]
  refine ⟨default, fgood_init, fun h hh => ?_⟩
  have : h = [] := by simpa using hh
  subst this
  exact .inl readCkpt_nil

/-- One command keeps `CInv` and emits `Fast.run`'s actions. -/
theorem cinv_cmd {d : CDisk} {hs : List Bytes} (I : CInv d hs) (c : Cmd) files (hc : c ≠ .recover)
    (hi : c ≠ .init) :
    cacts (shellRun c files d) = Fast.run c d.objs d.log files ∧
      CInv (d.performAll (shellRun c files d)) (hs ++ headsOf (shellRun c files d)) := by
  obtain ⟨B, G, H⟩ := I
  obtain ⟨A, p, he, R, hA⟩ := shellR_eq G (H d.head (.head _)) hc hi files
  obtain ⟨hacts, ps, rs, B', hdisk, hg, G', hnew⟩ := bodyC_ok G R hc hi hA files p
  rw [shellRun_eq, he]
  refine ⟨hacts, ?_⟩
  have hd : (d.performAll (bodyC c files A d.objs.length p d.log)).disk =
      ⟨d.objs ++ frames ps, d.log ++ writeRecords Codec.bytes rs⟩ := by
    rw [CDisk.performAll_disk]; exact hdisk
  have ho : (d.performAll (bodyC c files A d.objs.length p d.log)).objs = d.objs ++ frames ps :=
    congrArg Disk.objs hd
  have hl : (d.performAll (bodyC c files A d.objs.length p d.log)).log = d.log ++ writeRecords Codec.bytes rs :=
    congrArg Disk.log hd
  refine ⟨B', by rw [ho, hl]; exact G', fun h hh => ?_⟩
  rw [ho, hl]
  have old : ∀ h ∈ d.head :: hs, CkInv (d.objs ++ frames ps) (d.log ++ writeRecords Codec.bytes rs) h :=
    fun h hh => (H h hh).grow ps rs hg
  have hsIn : headsOf (bodyC c files A d.objs.length p d.log) = headsIn (bodyC c files A d.objs.length p d.log) := rfl
  rcases List.mem_cons.1 hh with rfl | hh
  · rw [CDisk.performAll_head]
    rcases getLast_getD_mem (l := headsIn (bodyC c files A d.objs.length p d.log)) (x := d.head) with h1 | h1
    · rw [h1]; exact old _ (.head _)
    · exact hnew _ h1
  · rcases List.mem_append.1 hh with hh | hh
    · exact old _ (.tail _ hh)
    · rw [hsIn] at hh; exact hnew _ hh

theorem creach_cinv {d : CDisk} {hs : List Bytes} (h : CReach d hs) : CInv d hs := by
  induction h with
  | init d => exact cinv_init d
  | cmd c files _ hc hi ih => exact (cinv_cmd ih c files hc hi).2
  | stale _ hm ih =>
    obtain ⟨B, G, H⟩ := ih
    exact ⟨B, G, fun h' hh => by
      rcases List.mem_cons.1 hh with rfl | hh
      · exact H _ (.tail _ hm)
      · exact H _ (.tail _ hh)⟩
  | junk _ hj ih =>
    obtain ⟨B, G, H⟩ := ih
    exact ⟨B, G, fun h' hh => by
      rcases List.mem_cons.1 hh with rfl | hh
      · exact .inl hj
      · exact H _ (.tail _ hh)⟩

/-- **The checkpoint never changes what `mochi` does.** -/
theorem runC_refines {d : CDisk} {hs : List Bytes} (h : CReach d hs) (c : Cmd)
    (files : List (List String × Bytes)) (hc : c ≠ .recover) :
    cacts (shellRun c files d) = Fast.run c d.objs d.log files := by
  by_cases hi : c = .init
  · subst hi
    show actsOf ((Fast.run .init [] [] []).map .act ++ [.writeHead []]) = _
    rw [actsOf_append, actsOf_map]; rfl
  · exact (cinv_cmd (creach_cinv h) c files hc hi).1

/-- The objects and log of checkpointed files evolve as under `Fast.run`. -/
theorem creach_disk {d : CDisk} {hs : List Bytes} (h : CReach d hs) (c : Cmd)
    (files : List (List String × Bytes)) (hc : c ≠ .recover) :
    (d.performAll (shellRun c files d)).disk = d.disk.performAll (Fast.run c d.objs d.log files) := by
  rw [CDisk.performAll_disk]
  exact congrArg _ (runC_refines h c files hc)

end Mochi.Impl.Fast
