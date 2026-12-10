import Mochi.Git.HistoryFast

/-!
# History import with each change labelled by its commit (C22)

`HistoryFast` records each commit with agent `(headerValue "author" hd).getD "git"` (the whole
author line: name, address, time) and intent `git <hash>`. This file is the same import with the
label a parameter (`lab : Label`), every definition and theorem restated for any label and proved
the same way: `importDisk_twinL`, `importMem_diskL`, `importMemB_eqL`, `importWindow_twinL`. The
existing definitions are unchanged. `gitLabel`: the author's name as agent and the message's first
line (the subject) as intent, `"git"` and `git <hash>` when missing; `gitLabelH` adds the commit's short hash to the subject (C22-D); `mogi import --mochi` runs
`importWindowL gitLabelH`.
-/

namespace Mochi.Git

open Mochi.Impl Mochi.Impl.Cli

/-- A change's agent and intent, from the commit's header and hash. -/
abbrev Label := Headed → Bytes → String × String

/-- The `mochi snapshot` command recording commit `c` under label `lab`. -/
def commitCmdL (lab : Label) (hd : Headed) (c : Bytes) : Cmd :=
  .snapshot "." none (lab hd c).1 (lab hd c).2 []

/-- Bytes as text: UTF-8, or one character per byte when not valid UTF-8. -/
def textOf (b : Bytes) : String :=
  match String.fromUTF8? b.toByteArray with
  | some s => s
  | none => String.ofList (b.map fun u => Char.ofNat u.toNat)

/-- The author's name: the `author` header up to ` <`. -/
def authorName (hd : Headed) : Option String :=
  (headerValue "author" hd).bind fun a =>
    let n := ((a.splitOn " <").headD "").trimAscii.toString
    if n.isEmpty then none else some n

/-- The commit message's first line. -/
def subject (hd : Headed) : Option String :=
  let s := (textOf (hd.message.takeWhile (· != 0x0a))).trimAscii.toString
  if s.isEmpty then none else some s

/-- Agent: the author's name; intent: the subject. -/
def gitLabel : Label := fun hd c =>
  ((authorName hd).getD "git", (subject hd).getD s!"git {hexString c}")

/-- Agent: the author's name; intent: the subject and the commit's short hash, so a change can be
found by hash (`<subject> (git <12-hex>)`), or `git <hash>` when there is no subject. -/
def gitLabelH : Label := fun hd c =>
  ((authorName hd).getD "git",
    match subject hd with
    | some s => s!"{s} (git {(hexString c).take 12})"
    | none => s!"git {hexString c}")

#guard (gitLabelH ⟨[], ascii "Fix it\n"⟩ (List.replicate 20 0xab)).2 = "Fix it (git abababababab)"

#guard authorName ⟨[ascii "author Kovid Goyal <kovid@kovidgoyal.net> 1700000000 +0530"], []⟩ = some "Kovid Goyal"
#guard subject ⟨[], ascii "Fix the thing\n\nLonger text\n"⟩ = some "Fix the thing"
#guard subject ⟨[], []⟩ = none

/-- Import commits in order through the fast `mochi`, on the repository
files. Each step records the commit, its tree and the files after it. -/
def importDiskL (lab : Label) (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Cache → Disk → List Bytes →
      Except String (Disk × List (Bytes × Headed × List (String × Node) × Disk))
  | _, d, [] => pure (d, [])
  | cache, d, c :: cs => do
    let (hd, es, cache) ← readCommit H fetch cache c
    let acts := Fast.run (commitCmdL lab hd c) d.objs d.log (entriesFiles [] es)
    if anyErr acts then
      throw s!"commit {hexString c}: {String.join (acts.filterMap fun a => match a with
        | .err m => some m | _ => none)}"
    let d₁ := d.performAll acts
    let (d₂, tr) ← importDiskL lab H fetch cache d₁ cs
    pure (d₂, (c, hd, es, d₁) :: tr)

/-- The reference side reports no hash collision on any step of the import
(the assumption `Twin` makes, step by step). -/
def RefOKL (lab : Label) : Disk → List (Bytes × Headed × List (String × Node) × Disk) → Prop
  | _, [] => True
  | rd, (c, hd, es, _) :: tr =>
    let acts := Cli.run (commitCmdL lab hd c) rd.objs rd.log (entriesFiles [] es)
    Action.err "hash collision\n" ∉ acts ∧ RefOKL lab (rd.performAll acts) tr


/-- What each step of the import guarantees: the commit's tree is `es`; the
fast files after it are the twin of the reference files after the same
commands; and the reference store there is one `mochi` could have built,
whose main checks out to exactly the commit's files. -/
def StepsOKL (lab : Label) (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Disk → List (Bytes × Headed × List (String × Node) × Disk) → Prop
  | _, [] => True
  | rd, (c, hd, es, d₁) :: tr =>
    let rd₁ := rd.performAll (Cli.run (commitCmdL lab hd c) rd.objs rd.log (entriesFiles [] es))
    CommitTree H fetch c es ∧ Fast.Twin d₁ rd₁ ∧
      (∃ st, rd₁.load = .ok st ∧ Built st ∧
        ∃ W, checkout st.headView = some W ∧ ∀ x, x ∈ W ↔ x ∈ entriesFiles [] es) ∧
      StepsOKL lab H fetch rd₁ tr


/-- The reference files after the commands of a trace. -/
def refAfterL (lab : Label) : Disk → List (Bytes × Headed × List (String × Node) × Disk) → Disk
  | rd, [] => rd
  | rd, (c, hd, es, _) :: tr =>
    refAfterL lab (rd.performAll (Cli.run (commitCmdL lab hd c) rd.objs rd.log (entriesFiles [] es))) tr

/-- **The fast import is the twin of the proved one, commit by commit.** -/
theorem importDisk_twinL (lab : Label) {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {cache : Cache} (hc : cache.OK H fetch) {d rd : Disk} (ht : Fast.Twin d rd) {cs : List Bytes}
    {d' : Disk} {tr : List (Bytes × Headed × List (String × Node) × Disk)}
    (hi : importDiskL lab H fetch cache d cs = .ok (d', tr)) (hok : RefOKL lab rd tr) :
    tr.map (·.1) = cs ∧ StepsOKL lab H fetch rd tr ∧ Fast.Twin d' (refAfterL lab rd tr) := by
  induction cs generalizing cache d rd d' tr with
  | nil =>
    simp only [importDiskL, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨rfl, trivial, ht⟩
  | cons c cs ih =>
    simp only [importDiskL, bind, Except.bind] at hi
    split at hi
    · cases hi
    · rename_i r hrc
      obtain ⟨hd, es, cache₁⟩ := r
      obtain ⟨hct, hc₁⟩ := readCommit_sound hv hc hrc
      split at hi
      · cases hi
      · rename_i herr
        simp only [Bool.not_eq_true] at herr
        split at hi
        · cases hi
        · rename_i r₂ h₂
          obtain ⟨d₂, tr₂⟩ := r₂
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨hnc, hok'⟩ := hok
          have hw := wfB_of_fast rfl herr
          have hf : Action.err "hash collision\n" ∉ Fast.run (commitCmdL lab hd c) d.objs d.log (entriesFiles [] es) := by
            intro hm
            have : anyErr (Fast.run (commitCmdL lab hd c) d.objs d.log (entriesFiles [] es)) = true :=
              List.any_eq_true.2 ⟨_, hm, rfl⟩
            rw [herr] at this; cases this
          have ht₁ := Fast.Twin.cmd (commitCmdL lab hd c) (entriesFiles [] es) ht hf hnc
          obtain ⟨hmap, hsteps, htw⟩ := ih hc₁ ht₁ h₂ hok'
          exact ⟨by simp [hmap], ⟨hct, ht₁, ref_step (Fast.twin_reach ht) hw hnc, hsteps⟩, htw⟩


/-- `importDiskL lab` with the fast store kept in memory: the actions to perform,
in order, and the commits imported. -/
def importMemL (lab : Label) (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Cache → Fast.FState → List Bytes → Except String (Fast.FState × List Action × List Bytes)
  | _, st, [] => pure (st, [], [])
  | cache, st, c :: cs => do
    let (hd, es, cache) ← readCommit H fetch cache c
    let W := mkWorkspace (entriesFiles [] es)
    unless wfB W do throw s!"commit {hexString c}: the tree is not a valid workspace"
    let cmd := commitCmdL lab hd c
    match cmd with
    | .snapshot _ on ag it rd =>
      match st.doSnapshot W on ag it rd with
      | .error e => throw s!"commit {hexString c}: {e}"
      | .ok (st', acts) =>
        let (st'', rest, done) ← importMemL lab H fetch cache st' cs
        pure (st'', acts ++ rest, c :: done)
    | _ => throw "unreachable"

/-- **The in-memory import writes what `importDiskL lab` writes.** -/
theorem importMem_diskL (lab : Label) {H : HashFn} {fetch : Bytes → Option ByteArray} :
    ∀ (cs : List Bytes) (cache : Cache) (d : Disk) (st st' : Fast.FState) (acts : List Action)
      (done : List Bytes),
    Fast.FState.load d.objs d.log = .ok st → importMemL lab H fetch cache st cs = .ok (st', acts, done) →
    (∃ tr, importDiskL lab H fetch cache d cs = .ok (d.performAll acts, tr) ∧ tr.map (·.1) = cs ∧ done = cs) ∧
      Fast.FState.load (d.performAll acts).objs (d.performAll acts).log = .ok st'
  | [], cache, d, st, st', acts, done, hl, hi => by
    simp only [importMemL, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨⟨[], rfl, rfl, rfl⟩, hl⟩
  | c :: cs, cache, d, st, st'', acts, done, hl, hi => by
    simp only [importMemL, bind, Except.bind] at hi
    split at hi
    · cases hi
    · rename_i r hrc
      obtain ⟨hd, es, cache₁⟩ := r
      split at hi
      · rename_i hw
        simp only [commitCmdL] at hi
        have hw' : wfB (mkWorkspace (entriesFiles [] es)) = true := by simpa using hw
        cases hs : st.doSnapshot (mkWorkspace (entriesFiles [] es)) none (lab hd c).1
            (lab hd c).2 [] with
        | error e => rw [hs] at hi; cases hi
        | ok sa =>
          obtain ⟨st', acts₁⟩ := sa
          rw [hs] at hi
          cases h₂ : importMemL lab H fetch cache₁ st' cs with
          | error e => simp only [h₂] at hi; cases hi
          | ok r₂ =>
            obtain ⟨st₃, rest, done₂⟩ := r₂
            simp only [h₂, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨hl', x, y, m, hacts⟩ := fload_snapshot hl hs
            have hrun : Fast.run (commitCmdL lab hd c) d.objs d.log (entriesFiles [] es) = acts₁ := by
              have hl'' : Fast.FState.load d.objs d.log = .ok st := hl
              simp [Fast.run, commitCmdL, hl'', hw', hs]
            obtain ⟨⟨tr, htr, hmap, hdone⟩, hload⟩ :=
              importMem_diskL lab cs cache₁ (d.performAll acts₁) st' st₃ rest done₂ hl' h₂
            have hload' : Fast.FState.load (d.performAll (acts₁ ++ rest)).objs
                (d.performAll (acts₁ ++ rest)).log = .ok st₃ := by
              simpa [Disk.performAll, List.foldl_append] using hload
            refine ⟨⟨(c, hd, es, d.performAll acts₁) :: tr, ?_, by simp [hmap], by rw [hdone]⟩, hload'⟩
            simp only [importDiskL, bind, Except.bind, hrc, hrun]
            have herr : anyErr acts₁ = false := by
              rw [hacts]; simp [anyErr, say]
            simp only [herr, Bool.false_eq_true, ↓reduceIte]
            rw [htr]
            simp [Disk.performAll, List.foldl_append, pure, Except.pure]
      · cases hi


def importMemBL (lab : Label) (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Cache → Fast.FState → List Bytes → Except String (Fast.FState × List Action × List Bytes)
  | _, st, [] => pure (st, [], [])
  | cache, st, c :: cs => do
    let (hd, es, cache) ← readCommit H fetch cache c
    let W := mkWorkspaceB (entriesFilesB [] es)
    unless wfB W.paths do throw s!"commit {hexString c}: the tree is not a valid workspace"
    let cmd := commitCmdL lab hd c
    match cmd with
    | .snapshot _ on ag it rd =>
      match st.doSnapshotB W on ag it rd with
      | .error e => throw s!"commit {hexString c}: {e}"
      | .ok (st', acts) =>
        let (st'', rest, done) ← importMemBL lab H fetch cache st' cs
        pure (st'', acts ++ rest, c :: done)
    | _ => throw "unreachable"

theorem importMemB_eqL (lab : Label) (H : HashFn) (fetch : Bytes → Option ByteArray) :
    ∀ (cache : Cache) (st : Fast.FState) (cs : List Bytes),
    importMemBL lab H fetch cache st cs = importMemL lab H fetch cache st cs
  | _, _, [] => rfl
  | cache, st, c :: cs => by
    simp only [importMemBL, importMemL]
    have hW : ∀ es, mkWorkspace (entriesFiles [] es) = (mkWorkspaceB (entriesFilesB [] es)).toW := fun es => by
      rw [mkWorkspaceB_toW, entriesFilesB_toW]
    simp only [hW, Fast.wfB_toW, Fast.doSnapshotB_eq, importMemB_eqL lab H fetch]


/-- Import one window of commits, given the `git cat-file --batch` output of
their objects. Returns the next session and the actions to perform. -/
def importWindowL (lab : Label) (s : Session) (commits : List Bytes) (batch : ByteArray) :
    Except String (Session × List Action) := do
  let store := ofBatch s.H batch
  unless chainB s.H store.fetch s.prev commits do throw "the commits are not a first-parent chain"
  let (st', acts, done) ← importMemBL lab s.H store.fetch {} s.st commits
  pure (⟨s.H, st', commits.getLast?.orElse fun _ => s.prev, s.done + done.length⟩, quietActs acts)


/-- **One window of the bounded-memory import.** -/
theorem importWindow_twinL (lab : Label) {s s' : Session} {cs : List Bytes} {batch : ByteArray} {acts : List Action}
    {d rd : Disk} (ht : Fast.Twin d rd) (hl : Fast.FState.load d.objs d.log = .ok s.st)
    (hw : importWindowL lab s cs batch = .ok (s', acts)) :
    chainB s.H (ofBatch s.H batch).fetch s.prev cs = true ∧
    Fast.FState.load (d.performAll acts).objs (d.performAll acts).log = .ok s'.st ∧
    ∃ tr, tr.map (·.1) = cs ∧
      (RefOKL lab rd tr → StepsOKL lab s.H (ofBatch s.H batch).fetch rd tr ∧
        Fast.Twin (d.performAll acts) (refAfterL lab rd tr)) := by
  simp only [importWindowL, bind, Except.bind, importMemB_eqL lab] at hw
  split at hw
  · rename_i hch
    split at hw
    · cases hw
    · rename_i r hm
      obtain ⟨st', acts₀, done⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hch' : chainB s.H (ofBatch s.H batch).fetch s.prev cs = true := by simpa using hch
      obtain ⟨⟨tr, htr, hmap, -⟩, hload⟩ := importMem_diskL lab cs {} d s.st st' acts₀ done hl hm
      refine ⟨hch', by rw [performAll_quiet]; exact hload, tr, hmap, fun hok => ?_⟩
      obtain ⟨-, hsteps, htw⟩ :=
        importDisk_twinL lab (verified_ofBatch s.H batch) (cacheOK_empty _ _) ht htr hok
      exact ⟨hsteps, by rw [performAll_quiet]; exact htw⟩
  · cases hw


end Mochi.Git
