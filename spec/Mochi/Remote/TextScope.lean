import Mochi.Remote.TextGate
import Mochi.Impl.Agent.ReplyEffect
import Mochi.Impl.Fast.LoadB
import Mochi.Search.Lean
import Mochi.Impl.Fast.SnapshotB

/-! # Which files the source-text gate reads (C31-R-textgate-scope)

`Remote/TextGate.lean` refuses a land or resolve whose supplied Lean text holds
a token `tools/no_sorry_text.py` forbids. It reads *every* supplied Lean file:
on this repository 941 of them on every landing, and the same full walk is what
an agent pays before every land when it runs the script by hand.

A project may say instead that the gate covers **the files its change writes**:
the supplied files whose bytes its recorded base does not already hold. That is
an opt-in, `scope written` in `.mochi/textgate`, because it is only as good as
the history behind it -- `findingFor_written_complete` is exactly the obligation
it takes on, that the base's own files are clean. Absent or unparsed, the
setting is `scope all`: the full check, byte for byte what the gate has always
done (`findingFor_all`, `findingCmd_all`).

Scoping never weakens a refusal: the scopedFiles list is a sublist of the supplied
files (`scopedFiles_sublist`), so whatever it refuses the full check refuses too
(`findingFor_sound`). -/
namespace Mochi.Remote.TextGate
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent

/-- Which supplied files the gate reads. -/
inductive Scope where
  /-- Every supplied Lean file: the gate's own behaviour, and the default. -/
  | all
  /-- Only the files the change writes. -/
  | written
  deriving DecidableEq, Repr

structure Setting where
  scope : Scope := .all
  /-- Whether the local gate runs at all. On by default. A project whose
  workflow is P6's obligation queue -- `docs/design.md`: "A change may land with
  `sorry`s. Each one is a tracked obligation ... that the forge queues for
  prover agents" -- cannot have both that and this rule, so it says `gate off`
  and keeps the queue. It does not reach the box, which refuses such a landing
  whatever a project says (`docs/no-sorry-text-gate.md`). -/
  on : Bool := true
  deriving DecidableEq, Repr

/-- `.mochi/textgate`, in the shape of `.mochi/pinned` (`Facts.parsePolicy`):
one directive a line, anything else ignored, so an unknown directive is the
default rather than an error. -/
def parseSetting (b : Bytes) : Setting :=
  (splitLines b).foldl (fun st line =>
    match (Search.words line).map Search.decode with
    | ["scope", "written"] => { st with scope := .written }
    | ["scope", "all"] => { st with scope := .all }
    | ["gate", "off"] => { st with on := false }
    | ["gate", "on"] => { st with on := true }
    | _ => st) {}

theorem parseSetting_empty : parseSetting [] = {} := rfl

/-- The base the scope is taken against: path to the bytes of the change the
workspace was checked out from (`Impl.Fast.WorkspaceB`). -/
abbrev Basis := Mochi.Impl.Fast.WorkspaceB

def basisGet (bs : Basis) (p : List String) : Option Bytes :=
  (bs.find? fun e => e.1 == p).map fun e => bl e.2

/-- The files a change writes: the supplied files whose bytes the base does not
already hold. A file the base holds byte for byte is not written by the change,
whatever its mtime says. -/
def writtenOnly (bs : Basis) (fs : List (List String × Bytes)) : List (List String × Bytes) :=
  fs.filter fun f => basisGet bs f.1 != some f.2

/-- The supplied files the gate reads. Without a base to compare against there
is no written set, so the scope is the full one: a missing or stale
`status-basis` can only make the gate read more, never less. -/
def scopedFiles (sc : Scope) (bs : Option Basis) (fs : List (List String × Bytes)) :
    List (List String × Bytes) :=
  match sc, bs with
  | .written, some bs => writtenOnly bs fs
  | _, _ => fs

theorem scopedFiles_all (bs : Option Basis) (fs : List (List String × Bytes)) :
    scopedFiles .all bs fs = fs := by cases bs <;> rfl

theorem scopedFiles_noBasis (sc : Scope) (fs : List (List String × Bytes)) :
    scopedFiles sc none fs = fs := by cases sc <;> rfl

theorem writtenOnly_sublist (bs : Basis) (fs : List (List String × Bytes)) :
    (writtenOnly bs fs).Sublist fs := List.filter_sublist

theorem scopedFiles_sublist (sc : Scope) (bs : Option Basis) (fs : List (List String × Bytes)) :
    (scopedFiles sc bs fs).Sublist fs := by
  cases sc with
  | all => rw [scopedFiles_all]; exact List.Sublist.refl fs
  | written => cases bs with
    | none => rw [scopedFiles_noBasis]; exact List.Sublist.refl fs
    | some bs => exact writtenOnly_sublist bs fs

/-- The gate's finding over the files the scope selects. -/
def findingFor (sc : Scope) (bs : Option Basis) (fs : List (List String × Bytes)) :
    Option Finding := filesFinding (scopedFiles sc bs fs)

/-- **The default is the old gate, exactly.** -/
theorem findingFor_all (bs : Option Basis) (fs : List (List String × Bytes)) :
    findingFor .all bs fs = filesFinding fs := by
  simp only [findingFor, scopedFiles_all]

theorem findingFor_noBasis (sc : Scope) (fs : List (List String × Bytes)) :
    findingFor sc none fs = filesFinding fs := by
  simp only [findingFor, scopedFiles_noBasis]

theorem findSome?_of_sublist {a b : Type} {f : a -> Option b} {l1 l2 : List a}
    (h : l1.Sublist l2) {v : b} (hv : l1.findSome? f = some v) :
    (l2.findSome? f).isSome := by
  induction h with
  | slnil => simp at hv
  | cons x _ ih =>
    rw [List.findSome?_cons]
    cases hx : f x with
    | none => simpa only using ih hv
    | some _ => simp only [Option.isSome_some]
  | cons_cons x _ ih =>
    rw [List.findSome?_cons] at hv
    rw [List.findSome?_cons]
    cases hx : f x with
    | none => rw [hx] at hv; simp only at hv; exact ih hv
    | some _ => simp only [Option.isSome_some]

/-- **Soundness: a scopedFiles refusal is one the full check makes too.** Whatever
the setting, the gate only ever refuses a file it was given. -/
theorem findingFor_sound {sc : Scope} {bs : Option Basis} {fs : List (List String × Bytes)}
    {v : Finding} (h : findingFor sc bs fs = some v) : (filesFinding fs).isSome :=
  findSome?_of_sublist (scopedFiles_sublist sc bs fs) h

/-- `(x != y) = false` is `x = y`, without naming a `bne` lemma. -/
theorem eq_of_bne_false {a : Type} [BEq a] [LawfulBEq a] {x y : a}
    (h : (x != y) = false) : x = y := by
  cases h' : (x == y) with
  | true => exact eq_of_beq h'
  | false => simp only [bne, h', Bool.not_false] at h; exact absurd h (by simp)

/-- **Conditional completeness, the obligation `scope written` takes on.** If
every file the base holds is clean -- which is what a history that landed
through this gate gives -- then a clean scopedFiles check means a clean full check:
a file the scope left out is one the base holds byte for byte. -/
theorem findingFor_written_complete {bs : Basis} {fs : List (List String × Bytes)}
    (hb : ∀ p b, basisGet bs p = some b → fileFinding p b.toByteArray = none)
    (h : findingFor .written (some bs) fs = none) : filesFinding fs = none := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases hw : (basisGet bs f.1 != some f.2) = true
    · simp only [findingFor, scopedFiles, writtenOnly, List.filter_cons, hw, ↓reduceIte,
        filesFinding, List.findSome?_cons] at h
      cases hf : fileFinding f.1 f.2.toByteArray with
      | some v => simp only [hf] at h; exact absurd h (by simp)
      | none =>
        simp only [hf] at h
        simp only [filesFinding, List.findSome?_cons, hf]
        exact ih h
    · have hw' : (basisGet bs f.1 != some f.2) = false := by
        simpa only [Bool.not_eq_true] using hw
      have hf : fileFinding f.1 f.2.toByteArray = none :=
        hb f.1 f.2 (eq_of_bne_false hw')
      simp only [findingFor, scopedFiles, writtenOnly, List.filter_cons, hw',
        Bool.false_eq_true, ↓reduceIte] at h
      simp only [filesFinding, List.findSome?_cons, hf]
      exact ih h

/-- The gate on a local command: what the shell has in hand before it plans. -/
def findingCmd (sc : Scope) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × Bytes)) : Option Finding :=
  if checked cmd then findingFor sc bs fs else none

/-- **The local gate at the default setting is the server's gate.** -/
theorem findingCmd_all (bs : Option Basis) (cmd : ACmd) (inp : Input) :
    findingCmd .all bs cmd inp.files = finding (.agent cmd inp) := by
  simp only [findingCmd, finding, findingFor_all]

/-- The refusal a local command prints: the server's message, as actions. -/
def refusalFor (sc : Scope) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × Bytes)) (json : Bool) : Option (List Action) :=
  (findingCmd sc bs cmd fs).map fun v => failA json (message v)

/-- **A refused land changes nothing**: the message and its exit code, no store
append, no workspace write, no removal, no event. -/
theorem refusalFor_no_effect {sc : Scope} {bs : Option Basis} {cmd : ACmd}
    {fs : List (List String × Bytes)} {json : Bool} {acts : List Action}
    (h : refusalFor sc bs cmd fs json = some acts) : NoEffect acts := by
  simp only [refusalFor, Option.map_eq_some_iff] at h
  obtain ⟨v, _, hv⟩ := h
  subst hv
  exact noEffect_of_replyOnly (failA_replyOnly json (message v))

/-! ## The same, on byte arrays

The client holds each file once as a `ByteArray` (C31-G5) and the gate reads
them there, so the scope is taken on byte arrays too rather than rendering
3,922 files as byte lists to decide which 941 to read. `findingForB_eq` says
it is the same answer. -/

def basisGetB (bs : Basis) (p : List String) : Option ByteArray :=
  (bs.find? fun e => e.1 == p).map fun e => e.2

def writtenOnlyB (bs : Basis) (fs : List (List String × ByteArray)) :
    List (List String × ByteArray) :=
  fs.filter fun f => match basisGetB bs f.1 with
    | some b => !Mochi.Impl.Fast.eqB b f.2
    | none => true

def scopedFilesB (sc : Scope) (bs : Option Basis) (fs : List (List String × ByteArray)) :
    List (List String × ByteArray) :=
  match sc, bs with
  | .written, some bs => writtenOnlyB bs fs
  | _, _ => fs

def findingForB (sc : Scope) (bs : Option Basis) (fs : List (List String × ByteArray)) :
    Option Finding := filesFindingB (scopedFilesB sc bs fs)

theorem basisGet_eq (bs : Basis) (p : List String) :
    basisGet bs p = (basisGetB bs p).map bl := by
  simp only [basisGet, basisGetB, Option.map_map]
  rfl

theorem writtenOnlyB_eq (bs : Basis) (fs : List (List String × ByteArray)) :
    writtenOnly bs (fs.map fun f => (f.1, bl f.2)) =
      (writtenOnlyB bs fs).map fun f => (f.1, bl f.2) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, writtenOnly, writtenOnlyB, List.filter_cons] at *
    have hp : (basisGet bs f.1 != some (bl f.2)) =
        (match basisGetB bs f.1 with
          | some b => !Mochi.Impl.Fast.eqB b f.2
          | none => true) := by
      cases hb : basisGetB bs f.1 with
      | none => simp only [basisGet_eq, hb, Option.map_none]; rfl
      | some b =>
        simp only [basisGet_eq, hb, Option.map_some]
        apply Bool.eq_iff_iff.2
        constructor
        · intro h
          simp only [bne_iff_ne, ne_eq, Option.some.injEq] at h
          simp only [Bool.not_eq_true']
          exact Bool.eq_false_iff.2 fun hx => h (by
            simpa only [bl, ← BA.toList_eq] using (Mochi.Impl.Fast.eqB_iff b f.2).1 hx)
        · intro h
          simp only [Bool.not_eq_true'] at h
          simp only [bne_iff_ne, ne_eq, Option.some.injEq]
          intro hx
          exact absurd ((Mochi.Impl.Fast.eqB_iff b f.2).2
            (by simpa only [bl, ← BA.toList_eq] using hx)) (by simp only [h]; simp)
    rw [hp]
    cases (match basisGetB bs f.1 with
      | some b => !Mochi.Impl.Fast.eqB b f.2
      | none => true) with
    | true => simp only [↓reduceIte, List.map_cons, ih]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]

theorem findingForB_eq (sc : Scope) (bs : Option Basis) (fs : List (List String × ByteArray)) :
    findingForB sc bs fs = findingFor sc bs (fs.map fun f => (f.1, bl f.2)) := by
  cases sc with
  | all => simp only [findingForB, findingFor, scopedFilesB, scopedFiles_all, filesFindingB_eq]
  | written => cases bs with
    | none => simp only [findingForB, findingFor, scopedFilesB, scopedFiles_noBasis,
        filesFindingB_eq]
    | some bs =>
      simp only [findingForB, findingFor, scopedFilesB, scopedFiles, writtenOnlyB_eq,
        filesFindingB_eq]

def findingCmdB (sc : Scope) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × ByteArray)) : Option Finding :=
  if checked cmd then findingForB sc bs fs else none

theorem findingCmdB_eq (sc : Scope) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × ByteArray)) :
    findingCmdB sc bs cmd fs = findingCmd sc bs cmd (fs.map fun f => (f.1, bl f.2)) := by
  simp only [findingCmdB, findingCmd, findingForB_eq]

def refusalForB (sc : Scope) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × ByteArray)) (json : Bool) : Option (List Action) :=
  (findingCmdB sc bs cmd fs).map fun v => failA json (message v)

theorem refusalForB_eq (sc : Scope) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × ByteArray)) (json : Bool) :
    refusalForB sc bs cmd fs json = refusalFor sc bs cmd (fs.map fun f => (f.1, bl f.2)) json := by
  simp only [refusalForB, refusalFor, findingCmdB_eq]

theorem refusalForB_no_effect {sc : Scope} {bs : Option Basis} {cmd : ACmd}
    {fs : List (List String × ByteArray)} {json : Bool} {acts : List Action}
    (h : refusalForB sc bs cmd fs json = some acts) : NoEffect acts :=
  refusalFor_no_effect (by rw [← refusalForB_eq]; exact h)

/-- The gate as a project set it: off, or the scope it chose. -/
def refusalSet (st : Setting) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × Bytes)) (json : Bool) : Option (List Action) :=
  if st.on then refusalFor st.scope bs cmd fs json else none

def refusalSetB (st : Setting) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × ByteArray)) (json : Bool) : Option (List Action) :=
  if st.on then refusalForB st.scope bs cmd fs json else none

/-- **The default setting is the server's gate.** -/
theorem refusalSet_default (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × Bytes)) (json : Bool) :
    refusalSet {} bs cmd fs json = (finding (.agent cmd {files := fs})).map
      fun v => failA json (message v) := by
  simp only [refusalSet, refusalFor, if_true, ite_true]
  rw [findingCmd_all (inp := { files := fs })]

theorem refusalSetB_eq (st : Setting) (bs : Option Basis) (cmd : ACmd)
    (fs : List (List String × ByteArray)) (json : Bool) :
    refusalSetB st bs cmd fs json = refusalSet st bs cmd (fs.map fun f => (f.1, bl f.2)) json := by
  simp only [refusalSetB, refusalSet, refusalForB_eq]

theorem refusalSet_no_effect {st : Setting} {bs : Option Basis} {cmd : ACmd}
    {fs : List (List String × Bytes)} {json : Bool} {acts : List Action}
    (h : refusalSet st bs cmd fs json = some acts) : NoEffect acts := by
  simp only [refusalSet] at h
  cases hst : st.on with
  | false =>
    rw [hst] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h (by simp)
  | true =>
    rw [hst] at h
    simp only [↓reduceIte] at h
    exact refusalFor_no_effect h

theorem refusalSetB_no_effect {st : Setting} {bs : Option Basis} {cmd : ACmd}
    {fs : List (List String × ByteArray)} {json : Bool} {acts : List Action}
    (h : refusalSetB st bs cmd fs json = some acts) : NoEffect acts :=
  refusalSet_no_effect (by rw [← refusalSetB_eq]; exact h)

#print axioms refusalSet_default
#print axioms refusalSetB_eq
#print axioms refusalSet_no_effect
#print axioms refusalSetB_no_effect
#print axioms findingFor_all
#print axioms findingCmd_all
#print axioms findingFor_sound
#print axioms findingFor_written_complete
#print axioms findingForB_eq
#print axioms refusalForB_eq
#print axioms refusalFor_no_effect
#print axioms refusalForB_no_effect

end Mochi.Remote.TextGate
