import Mochi.Impl.Encode

/-!
# Workspaces: checkout and snapshot

A workspace is a set of files: a path (directory names, then the file name)
and the file's bytes. `checkout` reads a workspace off a view (a concrete
snapshot at every key plus line texts); `snapshot` turns a workspace into a
change against a view. Both are pure; the I/O shell only reads and writes
the bytes.

**Lines.** A file's bytes are split at `\n` (`splitLines`, inverse to
`joinLines`). Snapshotting a file whose view is clean diffs the old lines
against the new: an untrusted LCS (`lcsPairs`) proposes which lines to keep,
`validPairs` checks the proposal, and the ops are deletes of the other old
lines followed by inserts of the new ones, each right after its predecessor
in the new file. Every op sees the whole view and the change's earlier ops,
so the change is a sequence of serial steps on the view's document.

**Trees.** A live entry is kept when its path and kind are still wanted
(files also need a clean line view); other live entries are removed, and
wanted paths with no kept entry are made, parents first. A file whose lines
are conflicted is removed and made again under a new inode, so its new line
history starts clean. A conflicted tree is replaced entirely.

The theorems `diffLines_correct` and `snapshot_correct` are in
`Workspace.lean`; the proof of `snapshot_correct` is in
`Proof/Snapshot*.lean`.
-/

namespace Mochi.Impl

open Mochi.Impl.TreeK Mochi.Impl.LinesS

abbrev Workspace := List (List String × Bytes)

/-! ## Lines of a file -/

def nl : UInt8 := 10

def splitLines (b : Bytes) : List Bytes := b.splitOn nl

def joinLines (ls : List Bytes) : Bytes := [nl].intercalate ls

theorem joinLines_splitLines (b : Bytes) : joinLines (splitLines b) = b :=
  List.intercalate_splitOn nl

/-! ## Views and checkout -/

/-- A concrete snapshot at every key, plus line texts. -/
structure View where
  get : Path → RC
  texts : List (Nat × Bytes)

/-- The names from the root down to `p`, following parents at most `n` times. -/
def pathOf (t : List (Tree.Inode × Tree.Loc)) : Nat → Tree.Parent → Option (List String)
  | _, .root => some []
  | 0, .inode _ => none
  | n + 1, .inode f => do
    let (p, nm) ← t.lookup f
    let ps ← pathOf t n p
    pure (ps ++ [nm])

/-- The live file inodes of a flattened tree, with their paths. -/
def liveFiles (ops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc)) : List (Tree.Inode × List String) :=
  t.filterMap fun (f, _) =>
    if Tree.isFileK (Tree.kindOf ops f) = true then (pathOf t (t.length + 1) (.inode f)).map (f, ·) else none

/-- A file's lines, if its view is clean and every line has a text. -/
def fileLines (v : View) (f : Tree.Inode) : Option (List (Nat × Bytes)) := do
  let d ← flatten (v.get (fileKey f)).asLines
  d.mapM fun x => (v.texts.lookup x).map (x, ·)

def checkout (v : View) : Option Workspace := do
  let tops := (v.get treePath).asTree.ops
  let t ← TreeK.flatten ⟨tops⟩
  (liveFiles tops t).mapM fun (f, path) => do
    let ls ← fileLines v f
    pure (path, joinLines (ls.map (·.2)))

/-! ## Line diff -/

/-- Untrusted: Myers' O(ND) greedy diff of `a` and `b` (a shortest edit
script, so a longest common subsequence), as index pairs. Gives up (no pairs)
past `cap` edits. Correctness never depends on this function: `validPairs`
checks its output. -/
def myersPairs (a b : Array Bytes) (cap : Nat) : List (Nat × Nat) := Id.run do
  let n : Int := a.size
  let m : Int := b.size
  let mx := a.size + b.size
  let off : Int := mx + 1
  let mut v : Array Int := Array.replicate (2 * mx + 3) 0
  let mut trace : Array (Array Int) := #[]
  let mut dEnd : Option Nat := none
  for d in [0:(min mx cap) + 1] do
    if dEnd.isSome then break
    trace := trace.push v
    for kk in [0:d + 1] do
      if dEnd.isSome then break
      let k : Int := 2 * kk - d
      let i := (k + off).toNat
      let mut x : Int := if k == -d || (k != d && v[i - 1]! < v[i + 1]!) then v[i + 1]! else v[i - 1]! + 1
      let mut y : Int := x - k
      while x < n && y < m && a[x.toNat]! == b[y.toNat]! do
        x := x + 1
        y := y + 1
      v := v.set! i x
      if x ≥ n && y ≥ m then dEnd := some d
  let some dE := dEnd | return []
  -- walk back through the trace, collecting the diagonal (matching) moves
  let mut out : List (Nat × Nat) := []
  let mut x : Int := n
  let mut y : Int := m
  for t in [0:dE] do
    let d : Int := dE - t
    let vp := trace[dE - t]!
    let k := x - y
    let pk : Int := if k == -d || (k != d && vp[(k - 1 + off).toNat]! < vp[(k + 1 + off).toNat]!) then k + 1 else k - 1
    let px := vp[(pk + off).toNat]!
    let py := px - pk
    -- the snake after the edit
    let sx := if pk == k + 1 then px else px + 1
    let sy := if pk == k + 1 then py + 1 else py
    while x > sx && y > sy do
      x := x - 1
      y := y - 1
      out := (x.toNat, y.toNat) :: out
    x := px
    y := py
  while x > 0 && y > 0 do
    x := x - 1
    y := y - 1
    out := (x.toNat, y.toNat) :: out
  return out

/-- Untrusted: index pairs of a longest common subsequence of `a` and `b`.
Common prefix and suffix are matched directly, the middle by `myersPairs`. -/
def lcsPairs (a b : List Bytes) : List (Nat × Nat) :=
  let pre := ((a.zip b).takeWhile (fun (x, y) => x == y)).length
  let a' := a.drop pre
  let b' := b.drop pre
  let suf := ((a'.reverse.zip b'.reverse).takeWhile (fun (x, y) => x == y)).length
  let am := (a'.take (a'.length - suf)).toArray
  let bm := (b'.take (b'.length - suf)).toArray
  -- no middle: nothing to match (also lets proofs see through the empty case)
  let mid := if am.isEmpty || bm.isEmpty then [] else
    (myersPairs am bm 20000).map fun (i, j) => (pre + i, pre + j)
  let head := (List.range pre).map fun k => (k, k)
  let tail := (List.range suf).map fun k => (a.length - suf + k, b.length - suf + k)
  head ++ mid ++ tail

/-- The proposal is a common subsequence: strictly increasing, in range,
matching lines. -/
def validPairs (a b : List Bytes) : List (Nat × Nat) → Bool
  | [] => true
  | (i, j) :: rest =>
    (match a[i]?, b[j]? with
      | some x, some y => x == y
      | _, _ => false) &&
    rest.all (fun (i', j') => i < i' && j < j') && validPairs a b rest

/-- The kept old lines for each new line (`none`: a new line). -/
def keepMap (pairs : List (Nat × Nat)) (old : List Lines.OpId) (n : Nat) : List (Option Lines.OpId) :=
  (List.range n).map fun j => (pairs.find? (·.2 == j)).bind fun (i, _) => old[i]?

/-- Deletes of the lines of `ids` not in `kept`; ids from `n`, each op's past
is `past` plus the earlier ops. Returns the ops, the extended past, the next id. -/
def delOps (kept : List Lines.OpId) : List Lines.OpId → List Nat → Nat → List Lines.Op × List Nat × Nat
  | [], past, n => ([], past, n)
  | x :: xs, past, n =>
    if kept.contains x then delOps kept xs past n
    else
      let r := delOps kept xs (past ++ [n]) (n + 1)
      (⟨n, .del x, past⟩ :: r.1, r.2)

/-- Inserts of the new lines (`km[j] = none`), each right after its
predecessor in the new document `doc` and before the next kept line. Returns
the ops, the texts of the inserted lines, and the next id. -/
def insOps (km : List (Option Lines.OpId)) : Nat → List Bytes → List Lines.OpId → List Nat → Nat →
    List Lines.Op × List (Nat × Bytes) × Nat
  | _, [], _, _, n => ([], [], n)
  | j, y :: ys, doc, past, n =>
    match km[j]? with
    | some (some x) => insOps km (j + 1) ys (doc ++ [x]) past n
    | _ =>
      let up : Lines.Anchor := match doc.getLast? with | some z => .atom z | none => .start
      let down : Lines.Anchor := match (km.drop (j + 1)).findSome? id with
        | some z => .atom z
        | none => .stop
      let r := insOps km (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)
      (⟨n, .ins up down, past⟩ :: r.1, (n, y) :: r.2.1, r.2.2)

/-- Ops turning document `old` (with line texts) into lines `new`: deletes of
the old lines not kept, then inserts of the new ones. Ids are drawn from
`next`; every op's past is `base` plus the earlier ops of this list. Returns
the ops, the texts of inserted lines, and the next free id. -/
def diffLines (base : List Nat) (old : List (Lines.OpId × Bytes)) (new : List Bytes) (next : Nat) :
    List Lines.Op × List (Nat × Bytes) × Nat :=
  let a := old.map (·.2)
  let p := lcsPairs a new
  let pairs := if validPairs a new p then p else []
  let ids := old.map (·.1)
  let km := keepMap pairs ids new.length
  let kept := pairs.filterMap fun (i, _) => ids[i]?
  let (dels, past, n) := delOps kept ids base next
  let (ins, texts, n) := insOps km 0 new [] past n
  (dels ++ ins, texts, n)

/-! ## Tree diff and the snapshot change -/

/-- The directories a workspace needs: every proper, nonempty prefix of a
file path. -/
def wantedDirs (W : Workspace) : List (List String) :=
  (W.flatMap fun (path, _) => (List.range path.length).filterMap fun k =>
    if k = 0 then none else some (path.take k)).eraseDups

/-- Op ids in canonical (ascending) order. An op's past is a set; keeping it
sorted makes it a function of the change's causal past, so stores can keep it
implicit (`Fast/Store.lean`). -/
def sortIds (l : List Nat) : List Nat := l.mergeSort fun a b => a ≤ b

/-- State threaded through building a snapshot change. -/
structure Build where
  next : Nat
  tpast : List Nat
  edits : List (Edit repoRegistry)
  texts : List (Nat × Bytes)
  /-- inodes of paths made or kept so far -/
  inodes : List (List String × Tree.Inode)

def Build.treeOp (b : Build) (raw : Tree.Raw) : Build :=
  let o : Tree.Op := ⟨b.next, raw, b.tpast⟩
  -- `tpast` newest first, as `treeExp` builds it: the ops of one change then share one
  -- base instead of each holding a copy (see `treeExp`).
  { b with next := b.next + 1, tpast := b.next :: b.tpast, edits := b.edits ++ [(⟨[], o⟩ : Edit repoRegistry)] }

/-- One mode op as a tree op (C31-R-modes-fold). Named rather than a pattern lambda so the
bridge lemma below can be stated about it. -/
def Build.chmodOp (b : Build) (x : Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind) : Build :=
  b.treeOp (.chmod x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- **Folding mode ops appends TREE edits and nothing else.** `treeOp` appends at path `[]`
while `lineOps` appends at `fileKey f`, so every file key's ops are untouched. This is the
bridge that lets `snapshotM`'s facts come from `snapshot`'s instead of a second copy of a
forty-line proof. -/
theorem Build.chmodOp_fold_edits (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    ∀ b : Build, ∃ ts, (ms.foldl Build.chmodOp b).edits = b.edits ++ ts ∧
      ∀ e ∈ ts, e.path = [] := by
  induction ms with
  | nil => intro b; exact ⟨[], by simp, by simp⟩
  | cons x r ih =>
    intro b
    obtain ⟨ts, h1, h2⟩ := ih (b.chmodOp x)
    refine ⟨(⟨[], ⟨b.next, .chmod x.1 x.2.1 x.2.2.1 x.2.2.2, b.tpast⟩⟩ : Edit repoRegistry) :: ts, ?_, ?_⟩
    · simpa [Build.chmodOp, Build.treeOp] using h1
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact h2 e he

def Build.lineOps (b : Build) (v : View) (f : Tree.Inode) (old : List (Nat × Bytes)) (new : List Bytes) :
    Build :=
  let base := sortIds ((v.get (fileKey f)).asLines.ops.map (·.id))
  let r := diffLines base old new b.next
  let es : List (Edit repoRegistry) := r.1.map fun o => ⟨fileKey f, o⟩
  { b with next := r.2.2, edits := b.edits ++ es, texts := b.texts ++ r.2.1 }

/-- Make the entry at `path` (its parent is already made or kept). -/
def Build.make (b : Build) (v : View) (W : Workspace) (path : List String) : Build :=
  let parent : Tree.Parent := match b.inodes.lookup path.dropLast with
    | some d => .inode d
    | none => .root
  let isFile := (W.lookup path).isSome
  let f := b.next
  let b := b.treeOp (.mk parent (path.getLast?.getD "") (if isFile then .file else .dir))
  let b := { b with inodes := b.inodes ++ [(path, f)] }
  match W.lookup path with
  | some bytes => b.lineOps v f [] (splitLines bytes)
  | none => b

/-- A checked absence is an observation too. It cannot alias a file or the tree.
An unflattenable tree supplies no evidence, even of absence. -/
def observedKey (p : List String) (key : Option Path) : Path :=
  key.getD ("@absent" :: p)

/-- One name in a read list. No path has an empty part, so `"" :: k` names the key `k`
itself: a file the base does not have (`Agent.replacedReads`). -/
def readKey (find : List String → Option Path) : List String → Path
  | "" :: k => k
  | q => observedKey q (find q)

/-- The requested observations in a clean base tree. -/
def readKeys (tops : List Tree.Op) (names : List (List String)) : List Path :=
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t => names.map <| readKey fun q =>
      (t.find? fun e => pathOf t (t.length + 1) (.inode e.1) == some q).map (fileKey ·.1)

/-- The snapshot change turning view `v` into workspace `W`, recording as its
read set the files at the paths `rd` in `v`. -/
def snapshot (v : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) : ChangeObj :=
  let tops := (v.get treePath).asTree.ops
  let wanted : List (List String × Bool) := (wantedDirs W).map (·, false) ++ W.map fun (p, _) => (p, true)
  -- live entries: inode, path, is-file, and the file's clean lines
  let live : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t => t.filterMap fun (f, _) => (pathOf t (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK (Tree.kindOf tops f) = true
        (f, path, isFile, if isFile then fileLines v f else none)
  -- kept: still wanted, clean lines if a file, and every live ancestor is a directory
  let keep (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) : Bool :=
    wanted.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
      live.all fun e' => !(e'.2.1.isPrefixOf e.2.1 && e'.2.1 != e.2.1) || !e'.2.2.1
  let kept := live.filter keep
  -- everything live that is not kept goes; on a conflicted tree, everything placed
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : Build := ⟨next, sortIds (tops.map (·.id)), [], [], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let toMake := (wanted.map (·.1)).filter (fun p => !(kept.any (·.2.1 == p)))
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  -- line diffs of kept files
  let b3 := kept.foldl (fun b e => match e.2.2.2, W.lookup e.2.1 with
    | some old, some bytes => b.lineOps v e.1 old (splitLines bytes)
    | _, _ => b) b2
  ⟨⟨cid, deps, b3.edits, readKeys tops rd, info⟩, b3.texts⟩

/-- `snapshot` with this landing's own mode ops folded in (C31-R-modes-fold). -/
def snapshotM (v : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : ChangeObj :=
  let tops := (v.get treePath).asTree.ops
  let wanted : List (List String × Bool) := (wantedDirs W).map (·, false) ++ W.map fun (p, _) => (p, true)
  -- live entries: inode, path, is-file, and the file's clean lines
  let live : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t => t.filterMap fun (f, _) => (pathOf t (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK (Tree.kindOf tops f) = true
        (f, path, isFile, if isFile then fileLines v f else none)
  -- kept: still wanted, clean lines if a file, and every live ancestor is a directory
  let keep (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) : Bool :=
    wanted.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
      live.all fun e' => !(e'.2.1.isPrefixOf e.2.1 && e'.2.1 != e.2.1) || !e'.2.2.1
  let kept := live.filter keep
  -- everything live that is not kept goes; on a conflicted tree, everything placed
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : Build := ⟨next, sortIds (tops.map (·.id)), [], [], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let toMake := (wanted.map (·.1)).filter (fun p => !(kept.any (·.2.1 == p)))
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  -- line diffs of kept files
  let b3 := kept.foldl (fun b e => match e.2.2.2, W.lookup e.2.1 with
    | some old, some bytes => b.lineOps v e.1 old (splitLines bytes)
    | _, _ => b) b2
  let b4 := ms.foldl Build.chmodOp b3
  ⟨⟨cid, deps, b4.edits, readKeys tops rd, info⟩, b4.texts⟩

/-- **The folded change's edits are the snapshot's plus tree edits only.** With
`Build.chmodOp_fold_edits`, this is what carries every line-op fact across. -/
theorem snapshotM_edits (v : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    ∃ ts, (snapshotM v W cid deps info next rd ms).change.edits
        = (snapshot v W cid deps info next rd).change.edits ++ ts ∧ ∀ e ∈ ts, e.path = [] := by
  unfold snapshotM snapshot
  exact Build.chmodOp_fold_edits ms _

/-- **Every file key's ops are the snapshot's**, because the fold only appends at the tree
path. This is what lets `snapshot_facts` carry over unchanged. -/
theorem snapshotM_opsAt (v : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (k : String) (ks : List String) :
    (snapshotM v W cid deps info next rd ms).change.opsAt (k :: ks)
      = (snapshot v W cid deps info next rd).change.opsAt (k :: ks) := by
  obtain ⟨ts, hts, h0⟩ := snapshotM_edits v W cid deps info next rd ms
  simp only [Change.opsAt, hts, List.filterMap_append]
  have hnil : ts.filterMap
      (fun e => if h : e.path = k :: ks then some (h ▸ e.op) else none) = [] := by
    apply List.filterMap_eq_nil_iff.2
    intro e he
    rw [dif_neg]
    rw [h0 e he]
    simp
  rw [hnil, List.append_nil]

/-- The fold only ADDS tree ops, so every tree op of the snapshot is still there. -/
theorem snapshotM_topsAt_sub (v : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    {q : (repoRegistry.kindOf []).Op} (hq : q ∈ (snapshot v W cid deps info next rd).change.opsAt []) :
    q ∈ (snapshotM v W cid deps info next rd ms).change.opsAt [] := by
  obtain ⟨ts, hts, _⟩ := snapshotM_edits v W cid deps info next rd ms
  simp only [Change.opsAt, hts, List.filterMap_append, List.mem_append]
  exact Or.inl hq

/-- With nothing to fold it is `snapshot` itself. -/
theorem snapshotM_nil (v : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) :
    snapshotM v W cid deps info next rd [] = snapshot v W cid deps info next rd := by
  unfold snapshotM snapshot
  rfl

/-! ## Landing on a base with a conflicted file

`snapshot` keeps a live file only while the view's lines of it are clean, so a
file whose lines are conflicted is removed and made again under a new inode:
landing on such a base settles the conflict, and whichever side the workspace
holds wins. A landing that does not touch the file should leave it alone
instead, conflict and all.

`snapshotU P v W` is `snapshot` against `v.patch P`, the view with the snapshot
at each key `P` answers for replaced by `P`'s. Landings go through it, with `P`
answering at `fileKey f` for a conflicted file the workspace still holds
exactly as the base's first side, and answering with that side -- a landed
change's own clean snapshot of the file, so its lines, their ids and their
texts are the store's (`Agent.sides` computes each side exactly so). Such a
file is then *kept*, and the diff of the side against the workspace's identical
text is empty, so the change says **nothing** about the file: no removal, no
make, no line op, and the conflict stays open byte for byte.

So the two halves of what a landing on a conflicted base does are:
`snapshotU_correct`, the workspace reproduced against the view the landing read
(`snapshot_correct` on `v.patch P`, since everywhere else `snapshotU` is
`snapshot` on a view); and `snapshotU_untouched`, the files `P` answered for
left as they are on `v` itself. With nothing for `P` to answer for the two
views are one and `snapshotU` is `snapshot` (`snapshotU_eq`), so every theorem
about `snapshot` covers a landing with no untouched conflicted file exactly as
it did before.
-/

/-- The view with the snapshot at each key `P` answers for replaced by `P`'s. -/
def View.patch (P : Path → Option RC) (v : View) : View :=
  ⟨fun p => (P p).getD (v.get p), v.texts⟩

/-- **The snapshot change for a landing on a base with conflicted files.** -/
def snapshotU (P : Path → Option RC) (v : View) (W : Workspace) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) : ChangeObj :=
  snapshot (v.patch P) W cid deps info next rd

theorem View.patch_none {P : Path → Option RC} (v : View) (h : ∀ p, P p = none) : v.patch P = v := by
  unfold View.patch
  have : (fun p => (P p).getD (v.get p)) = v.get := by funext p; rw [h p]; rfl
  rw [this]

/-- **With nothing for `P` to answer for, `snapshotU` is `snapshot`** -- so
`snapshot_correct` covers a landing without an untouched conflicted file
exactly as it did before. -/
theorem snapshotU_eq {P : Path → Option RC} {v : View} (h : ∀ p, P p = none) (W : Workspace)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    snapshotU P v W cid deps info next rd = snapshot v W cid deps info next rd := by
  rw [snapshotU, View.patch_none v h]

/-! ## Correctness -/

/-- A workspace on disk: unique paths, nonempty names, and no file path is a
proper prefix of another (a file is not also a directory). -/
def Workspace.WF (W : Workspace) : Prop :=
  (W.map (·.1)).Nodup ∧ (∀ x ∈ W, x.1 ≠ [] ∧ ∀ n ∈ x.1, n ≠ "") ∧
    ∀ x ∈ W, ∀ y ∈ W, x.1 <+: y.1 → x.1 = y.1

/-- Apply a change's ops to a view. -/
def View.apply (v : View) (o : ChangeObj) : View :=
  ⟨fun p => RC.apply p (o.change.opsAt p) (v.get p), o.texts ++ v.texts⟩

/-- What `snapshot` needs of a view: every id below `next`, line snapshots
with `G = canon ops` and well-formed histories, and no lines yet at keys of
inodes `next` and above. -/
structure View.OK (v : View) (next : Nat) : Prop where
  inv : ∀ p, (v.get p).asLines.Inv
  hist : ∀ f, Lines.Hist (v.get (fileKey f)).asLines.ops
  tree_ids : ∀ o ∈ (v.get treePath).asTree.ops, o.id < next ∧ o.inode < next ∧
    ∀ d n, o.effect = some (.inode d, n) → d < next
  line_ids : ∀ p, ∀ o ∈ (v.get p).asLines.ops, o.id < next
  fresh_keys : ∀ f, next ≤ f → (v.get (fileKey f)).asLines.ops = []

end Mochi.Impl
