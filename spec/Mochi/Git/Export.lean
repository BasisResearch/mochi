import Mochi.Git.Lens
import Mochi.Impl.Agent.Dropped
import Mochi.Git.Store
import Mochi.Git.History
import Mochi.Impl.Fast.CliRefine
import Mochi.Forge.Json

/-!
# C13 part 5: `mogi export`, the final `main` as a git commit

`mogi export GIT-DIR [--branch B]` (run in the Mochi repository) writes the
files of `main`'s head into the git repository as one commit on branch `B`, so
the same test command grades every arm of the experiment.

The core decides what to write and checks what git did; git is trusted for
nothing but its exit status:

1. `exportFiles`: `main`'s files, the fast checkout of the head (the reference
   checkout of the store `mochi` built: `Fast.FState.sim_checkout_head`). A
   conflicted head is refused: resolve first.
2. `fastImport`: a `git fast-import` stream with those files (mode `100644`:
   Mochi does not record executable bits) and one parentless commit.
3. The shell runs `git fast-import`, asks git for the commit `B` names, and
   reads that commit's objects back (`git rev-list --objects --no-walk |
   git cat-file --batch`).
4. `exportCheck`: the core hashes those objects itself (`ofBatch`, so the
   store is `Verified`), resolves the commit's tree through the proved
   importer, and compares the files it reads back with `main`'s.

`exportCheck_sound`: if the check passes, the commit with that hash has a
tree that the proved importer reads as exactly `main`'s files (as a set of
(path, bytes)), and every object involved hashes to its name. Any git client
checking out that commit gets those files.
-/

namespace Mochi.Git.Export

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- `main`'s files: the head's checkout. -/
def exportFiles (objs log : Bytes) : Except String Workspace :=
  match FState.load objs log with
  | .error e => .error e
  | .ok st => match st.headView.checkout with
    | some W => .ok W
    | none => .error "main has conflicts (see mochi conflicts); resolve them before exporting"

/-- **The mode of each exported path** (C27-R-modes): main's tree says whether a file is
executable or a symlink, and `modeOfKind` says what git calls that. Without this every path
left as `100644` and the mirror's keepmodes was the only thing putting a bit back, which is
the gap the design was written for. A path whose mode two changes dispute has no decided mode
and is exported as a plain file. -/
def modeTable (objs log : Bytes) : List (List String × Tree.Kind) :=
  match FState.load objs log with
  | .error _ => []
  | .ok st =>
    let tops := (st.headView.get treePath).treeOps.toList
    let t := Mochi.Impl.Agent.lenientTree tops
    (Mochi.Impl.liveFiles tops t).filterMap fun (f, p) =>
      (Mochi.Impl.TreeK.modeOf tops f).map fun k => (p, k)

/-- The mode function `fastImport` asks per path. It takes the TABLE, rather than the
store's bytes, because `fastImport` asks it once for every exported path and a table built
inside the closure is rebuilt on every one of those calls: measured on the cove store
(1,295 files, 124 changes), building the table costs 10.6 s and asking a bytes-taking
closure for five paths cost 69 s -- 13.8 s each, the whole table again -- which put a
1,295-path export at about five hours and is why cove's hourly mirror never finished
inside its 30-minute timeout (`exportprof`, C27-R-mirror-export-cost). As a parameter the
table is a value, computed once at the call site, and the export is seconds. -/
def exportModes (tbl : List (List String × Tree.Kind)) : List String → Bytes :=
  fun q => Mochi.Git.modeOfKind ((tbl.lookup q).getD .file)

def bytesOf (s : String) : Bytes := s.toUTF8.toList

/-- A path in `git fast-import`'s quoted form. -/
def quotePath (p : String) : String :=
  "\"" ++ String.join (p.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '\n' then "\\n" else c.toString) ++ "\""

/-- The `git fast-import` stream: every file as a blob, then one parentless
commit on `refs/heads/B` holding exactly those files. -/
def fastImport (W : Workspace) (mode : List String → Bytes) (branch : String) (secs : Nat)
    (msg : String) : Bytes :=
  let blobs := W.zipIdx.flatMap fun ((_, b), i) =>
    bytesOf s!"blob\nmark :{i + 1}\ndata {b.length}\n" ++ b ++ bytesOf "\n"
  let ms := bytesOf msg
  let commit := bytesOf s!"commit refs/heads/{branch}\ncommitter mochi <mochi@localhost> {secs} +0000\ndata {ms.length}\n" ++
    ms ++ bytesOf "\ndeleteall\n" ++
    W.zipIdx.flatMap (fun ((p, _), i) =>
      bytesOf "M " ++ mode p ++ bytesOf s!" :{i + 1} {quotePath (pathStr p)}\n") ++ bytesOf "\n"
  blobs ++ commit

/-- A branch name the core accepts (no ref syntax tricks). -/
def validBranch (b : String) : Bool :=
  !b.isEmpty && b.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '/' || c == '.') &&
    !b.startsWith "/" && !b.endsWith "/" && !b.startsWith "." && decide ((b.splitOn "..").length ≤ 1)

/-- What git has under the commit `hex`, read back through the proved importer. -/
def readBack (H : HashFn) (batch : ByteArray) (hex : String) : Except String Workspace := do
  let some c := unhex (bytesOf hex.trimAscii.toString) | throw "git returned a malformed commit name"
  let s := ofBatch H batch
  let some hd := s.commit H c | throw "git did not return the commit"
  let some t := hd.tree | throw "the commit has no tree"
  let es ← resolve H s.fetch maxDepth t
  pure (entriesFiles [] es)

/-- The check: what git has under `hex` reads back as `W`. -/
def exportCheck (H : HashFn) (batch : ByteArray) (hex : String) (W : Workspace) : Except String Unit := do
  let W' ← readBack H batch hex
  if mkWorkspace W' == mkWorkspace W then pure ()
  else throw "git's commit does not read back as main's files"

/-- `mogi export GIT-DIR [--branch B] [--json]`. -/
def parseExport (args : List String) : Option (String × String × Bool) :=
  let json := args.contains "--json"
  match args.filter (· != "--json") with
  | [dir] => some (dir, "mochi-main", json)
  | [dir, "--branch", b] => if validBranch b then some (dir, b, json) else none
  | _ => none

def exportUsage : String := "usage: mogi export GIT-DIR [--branch B] [--json]  (run in the Mochi repository)\n"

/-- The result line(s) of an export. -/
def exportReport (json ok : Bool) (branch hex msg : String) (n : Nat) : String :=
  if json then
    let j : Mochi.Forge.Json.J := if ok then
        .obj [("ok", .bool true), ("branch", .str branch), ("commit", .str hex.trimAscii.toString), ("files", .num n)]
      else .obj [("ok", .bool false), ("error", .str msg)]
    String.ofList (j.enc ++ ['\n'])
  else if ok then s!"exported {n} files of main to {branch} ({hex.trimAscii.toString})\n"
  else s!"error: {msg}\n"

/-! ## Proofs -/

theorem perm_of_mkWorkspace {A B : Workspace} (h : mkWorkspace A = mkWorkspace B) : A.Perm B := by
  have hA := List.mergeSort_perm A (fun a b => decide (pathStr a.1 ≤ pathStr b.1))
  have hB := List.mergeSort_perm B (fun a b => decide (pathStr a.1 ≤ pathStr b.1))
  unfold mkWorkspace at h
  exact hA.symm.trans (h ▸ hB)

theorem readBack_ok {H : HashFn} {batch : ByteArray} {hex : String} {W' : Workspace}
    (h : readBack H batch hex = .ok W') :
    ∃ c hd t es, unhex (bytesOf hex.trimAscii.toString) = some c ∧
      (ofBatch H batch).commit H c = some hd ∧ hd.tree = some t ∧
      resolve H (ofBatch H batch).fetch maxDepth t = .ok es ∧ W' = entriesFiles [] es := by
  unfold readBack at h
  cases hc : unhex (bytesOf hex.trimAscii.toString) with
  | none => rw [hc] at h; cases h
  | some c =>
  rw [hc] at h
  cases hhd : (ofBatch H batch).commit H c with
  | none => simp only [hhd] at h; cases h
  | some hd =>
  simp only [hhd] at h
  cases ht : hd.tree with
  | none => simp only [ht] at h; cases h
  | some t =>
  simp only [ht] at h
  cases hes : resolve H (ofBatch H batch).fetch maxDepth t with
  | error e => simp only [hes, bind, Except.bind] at h; cases h
  | ok es =>
    simp only [hes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨c, hd, t, es, rfl, hhd, ht, hes, h.symm⟩

/-- **The exported commit holds exactly `main`'s files.** If the check passes,
the commit with hash `c` (the name git gave) is in the store the core hashed
itself (`Verified`: every object hashes to its name), its tree `t` resolves
through the proved importer to entries `es`, `t` is the hash those entries
encode to, and the files of `es` are `W` up to order. -/
theorem exportCheck_sound {H : HashFn} {batch : ByteArray} {hex : String} {W : Workspace}
    (h : exportCheck H batch hex W = .ok ()) :
    Verified H (ofBatch H batch).fetch ∧ ∃ c hd t es, unhex (bytesOf hex.trimAscii.toString) = some c ∧
      (ofBatch H batch).commit H c = some hd ∧ hd.tree = some t ∧
      resolve H (ofBatch H batch).fetch maxDepth t = .ok es ∧
      (encodeNode H (.dir es)).1 = t ∧ (entriesFiles [] es).Perm W := by
  refine ⟨verified_ofBatch H batch, ?_⟩
  unfold exportCheck at h
  cases hr : readBack H batch hex with
  | error e => simp only [hr, bind, Except.bind] at h; cases h
  | ok W' =>
    simp only [hr, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨c, hd, t, es, hc, hhd, ht, hes, rfl⟩ := readBack_ok hr
    refine ⟨c, hd, t, es, hc, hhd, ht, hes, (resolve_sound (verified_ofBatch H batch) hes).1, ?_⟩
    by_cases heq : (mkWorkspace (entriesFiles [] es) == mkWorkspace W) = true
    · exact perm_of_mkWorkspace (beq_iff_eq.1 heq)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- `exportFiles` is the checkout of the head. -/
theorem exportFiles_eq {objs log : Bytes} {W : Workspace} (h : exportFiles objs log = .ok W) :
    ∃ st, FState.load objs log = .ok st ∧ st.headView.checkout = some W := by
  unfold exportFiles at h
  split at h
  · cases h
  next st hl =>
  split at h
  · next W' hW => cases h; exact ⟨st, hl, hW⟩
  · cases h

end Mochi.Git.Export
