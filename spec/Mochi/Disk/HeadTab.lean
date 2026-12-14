import Mochi.Foot.After
import Mochi.Impl.Fast.CkptB

/-!
# C31-G7-mapped-indexes: the head's tree, kept on disk

`headSelected R []` is the one term that costs the mapped reader its memory. At
the tree path it is

    R.main.foldl (fun h i => if writers.contains i then ownHead R i [] h else h) (FRC.empty [])

and `ownHead R i [] X` is `FRC.applyTree (topsOf R i) X`, so it decodes **every
change on main that writes the tree** and applies its tree ops in turn. Measured
on a clone of today's production (1,175 landings, 140 MB objects, 10,897 tree ops
at the head): forcing it costs **+1,567 MB and 9.6 s** over the mapped tables,
which is the whole of the mapped daemon's 444 MB -> 2,181 MB boot step and the
whole of `mochi show PATH`'s 2.0 GB. The five per-change tables it was attributed
to are about 135 MB between them.

The result, by contrast, is 10,897 ops. So it is kept on disk beside the writer
tables, in the shape the boot caches already use, and the fold is paid once.

**What makes this provable without a word about hash sets.** The naive table
holds the folded `FRC`, and reconstructing one means arguing that its `has` field
is its ops' ids -- an equality between two `Std.HashSet` values. There is no need:
`FRC.applyTree` is a fold, so it distributes over `++` (`applyTree_append`), and a
fold of `applyTree`s is therefore one `applyTree` of the ops concatenated
(`treeFold_eq_applyTree`). The table holds **that concatenation** -- `allTops`,
the covered changes' tree ops in main's order, no dedup and no set -- and the
reader applies it to an empty tree and folds the tail on. The equality is then
`List.take_append_drop` and `allTops_append`, which is the lead's base+delta.

* `treeStep`, `treeFold`: `headSelected`'s own step and fold at the tree path.
* `allTops`, `allTops_append`: the covered changes' tree ops, concatenated.
* `treeFold_eq_applyTree`: the fold is one `applyTree` of that concatenation.
* `headTreeTab`, **`headTreeTab_eq`**: the table's ops applied, then the tail
  folded on, is the whole fold -- given only that the ops are `allTops` of the
  covered prefix.
* `headTreeDataB`, `HeadTreeStamp`: the payload and the stamp, in
  `BootIndexStamp`'s shape (lengths and hashes of the two store files, a hash of
  the payload) with the covered prefix's length added, so a boot can tell the
  table describes these files and this prefix.

The call sites are in `HeadRead.lean` and `HeadCompact.lean`; this file knows
nothing about them, so that they can import it.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec Mochi.Foot

/-! ## `applyTree` distributes over concatenation -/

/-- **`FRC.applyTree` distributes over `++`**: it is a fold of its ops. -/
theorem applyTree_append (a b : Array Tree.Op) (X : FRC) :
    FRC.applyTree (a ++ b) X = FRC.applyTree b (FRC.applyTree a X) := by
  unfold FRC.applyTree
  cases X <;> simp only [Array.foldl_append]

/-! ## The head's tree as a fold -/

/-- `headSelected`'s own step at the tree path (`ownHead R i [] X` is
`FRC.applyTree (topsOf R i) X`). -/
def treeStep (R : Rd) (ws : Std.HashSet ChangeId) (h : FRC) (i : ChangeId) : FRC :=
  if ws.contains i then FRC.applyTree (topsOf R i) h else h

/-- `headSelected`'s own fold at the tree path. -/
def treeFold (R : Rd) (ws : Std.HashSet ChangeId) (l : List ChangeId) (h : FRC) : FRC :=
  l.foldl (treeStep R ws) h

/-- The tree ops of the changes in `l` that write the tree, in `l`'s order. -/
def allTops (R : Rd) (ws : Std.HashSet ChangeId) (l : List ChangeId) : Array Tree.Op :=
  l.foldl (fun a i => if ws.contains i then a ++ topsOf R i else a) #[]

theorem allTops_from (R : Rd) (ws : Std.HashSet ChangeId) :
    ∀ (l : List ChangeId) (a : Array Tree.Op),
      l.foldl (fun a i => if ws.contains i then a ++ topsOf R i else a) a = a ++ allTops R ws l
  | [], a => by simp [allTops]
  | i :: l, a => by
    unfold allTops
    by_cases h : ws.contains i
    · simp only [List.foldl_cons, h, ↓reduceIte, allTops_from R ws l, Array.empty_append,
        Array.append_assoc]
    · simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte, allTops_from R ws l,
        Array.empty_append]

theorem allTops_nil (R : Rd) (ws : Std.HashSet ChangeId) : allTops R ws [] = #[] := rfl

theorem allTops_cons (R : Rd) (ws : Std.HashSet ChangeId) (i : ChangeId) (l : List ChangeId) :
    allTops R ws (i :: l) =
      (if ws.contains i then topsOf R i else #[]) ++ allTops R ws l := by
  unfold allTops
  by_cases h : ws.contains i
  · simp only [List.foldl_cons, h, ↓reduceIte, allTops_from R ws l, Array.empty_append]
  · simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte, allTops_from R ws l,
      Array.empty_append]

/-- **The covered prefix and the tail, concatenated.** -/
theorem allTops_append (R : Rd) (ws : Std.HashSet ChangeId) (xs ys : List ChangeId) :
    allTops R ws (xs ++ ys) = allTops R ws xs ++ allTops R ws ys := by
  unfold allTops
  rw [List.foldl_append, allTops_from R ws ys, allTops_from R ws xs]
  rfl

/-- **The fold of `applyTree`s is one `applyTree` of the ops concatenated.** -/
theorem treeFold_eq_applyTree (R : Rd) (ws : Std.HashSet ChangeId) :
    ∀ (l : List ChangeId) (a : Array Tree.Op),
      treeFold R ws l (FRC.applyTree a (FRC.empty [])) =
        FRC.applyTree (a ++ allTops R ws l) (FRC.empty [])
  | [], a => by simp [treeFold, allTops_nil]
  | i :: l, a => by
    rw [allTops_cons]
    unfold treeFold
    rw [List.foldl_cons]
    by_cases h : ws.contains i
    · simp only [treeStep, h, ↓reduceIte]
      rw [← applyTree_append]
      have hi := treeFold_eq_applyTree R ws l (a ++ topsOf R i)
      unfold treeFold at hi
      rw [hi, Array.append_assoc]
    · simp only [treeStep, h, Bool.false_eq_true, ↓reduceIte]
      have hi := treeFold_eq_applyTree R ws l a
      unfold treeFold at hi
      rw [hi, Array.empty_append]

theorem treeFold_empty (R : Rd) (ws : Std.HashSet ChangeId) (l : List ChangeId) :
    treeFold R ws l (FRC.empty []) = FRC.applyTree (allTops R ws l) (FRC.empty []) := by
  have h := treeFold_eq_applyTree R ws l #[]
  rw [show FRC.applyTree #[] (FRC.empty []) = FRC.empty [] from rfl, Array.empty_append] at h
  exact h

/-! ## The table -/

/-- The head's tree from a table of the covered prefix's tree ops: those ops
applied to an empty tree, then the changes after the prefix folded on. -/
def headTreeTab (R : Rd) (ws : Std.HashSet ChangeId) (base : Nat) (tops : Array Tree.Op) : FRC :=
  treeFold R ws (R.main.toList.drop base) (FRC.applyTree tops (FRC.empty []))

/-- **The table plus the tail is the whole fold**, given only that the table's
ops are the covered prefix's. This is the lead's base+delta, and it is
`List.take_append_drop` and `allTops_append`. -/
theorem headTreeTab_eq (R : Rd) (ws : Std.HashSet ChangeId) (base : Nat) (tops : Array Tree.Op)
    (h : tops = allTops R ws (R.main.toList.take base)) :
    headTreeTab R ws base tops = treeFold R ws R.main.toList (FRC.empty []) := by
  subst h
  rw [headTreeTab, treeFold_eq_applyTree, ← allTops_append, List.take_append_drop,
    treeFold_empty]

/-- **A reader whose head reads are replaced by something that answers the same
still agrees with the state**, so a shell that serves the head from the table
hands the planners a reader every existing soundness theorem accepts. -/
theorem agrees_head {R : Rd} {st : FState} (hR : R.Agrees st) (g : Path → FRC)
    (hg : ∀ p, g p = R.head p) : ({R with head := g} : Rd).Agrees st :=
  { hR with head := fun p => (hg p).trans (hR.head p) }

/-! ## The head's live files

The ops themselves are not the artefact to keep: measured on a clone of today's
production, `headTreeDataB` of the head's 10,897 tree ops is **177 MB**, because
every `Tree.Op` carries its causal `past` and at the head those lists are the
tree key's whole history. Reading that table back costs more than the fold it
saves (`mochi log`, which never reads the head, went 457 MB -> 2,233 MB with it).

What every consumer of the head's tree actually wants is one step further on:
the tree flattened, and its file inodes with their paths -- 2,423 entries here,
about a hundred kilobytes. That is not extendable over a tail the way the ops
are (`TreeK.flatten` is a merge, not a fold), so this table is keyed on the exact
head and the shell rebuilds it when main moves; `headTreeTab` above stays as the
form that does extend, for a store whose ops carry short pasts. -/

/-- The head's live files: its tree flattened, then the file inodes with their
paths. `none` when the tree does not flatten (a tree conflict on main). -/
def headFilesOf (R : Rd) : Option (List (Tree.Inode × List String)) :=
  let tops := (R.head []).treeOps.toList
  (TreeK.flatten ⟨tops⟩).map (liveFiles tops)

/-- The head's live files from a table of them when it has them, and from the
tree when it does not. -/
def headFilesTab (tab : Option (List (Tree.Inode × List String))) (R : Rd) :
    Option (List (Tree.Inode × List String)) :=
  match tab with
  | some fs => some fs
  | none => headFilesOf R

/-- **The table answers what the tree answers**, given only that it holds the
head's live files -- which is what the shell's stamp certifies, as
`RdTables.Written` certifies the writer tables. -/
theorem headFilesTab_eq {tab : Option (List (Tree.Inode × List String))} {R : Rd}
    (h : ∀ fs, tab = some fs → headFilesOf R = some fs) :
    headFilesTab tab R = headFilesOf R := by
  cases htab : tab with
  | none => rfl
  | some fs => simp only [headFilesTab, htab, (h fs htab)]

/-- The live files as bytes: an inode and its path components. -/
def headFilesDataC : Codec (List (Tree.Inode × List String)) :=
  Codec.list (Codec.prod Codec.nat pathC)

def headFilesDataB : BCodec headFilesDataC :=
  BCodec.list (BCodec.prod BCodec.nat pathB)

theorem headFilesData_roundtrip (l : List (Tree.Inode × List String)) :
    headFilesDataB.decode (headFilesDataB.enc l ByteArray.empty) = some l := by
  rw [BCodec.decode_eq, headFilesDataB.enc_ok]
  simp only [ByteArray.toList_empty, List.nil_append]
  exact Codec.decode_encode _ _

/-! ## The payload and the stamp

The payload is the ops, with the same `Tree.Op` codec the head checkpoint uses
(`topC`); it is written here rather than imported from `Mochi.Remote` so that
`Mochi.Disk` keeps its own dependency closure. The stamp is `BootIndexStamp`'s
shape with the covered prefix's length added. -/

def headTopB : BCodec topC :=
  BCodec.iso (BCodec.prod BCodec.nat (BCodec.prod trawB (BCodec.list BCodec.nat))) _ _ _

def headTreeDataC : Codec (List Tree.Op) := Codec.list topC

def headTreeDataB : BCodec headTreeDataC := BCodec.list headTopB

theorem headTreeData_roundtrip (l : List Tree.Op) :
    headTreeDataB.decode (headTreeDataB.enc l ByteArray.empty) = some l := by
  rw [BCodec.decode_eq, headTreeDataB.enc_ok]
  simp only [ByteArray.toList_empty, List.nil_append]
  exact Codec.decode_encode _ _

/-- What a head-tree table was written from: the two store files it covers, a
hash of the payload, and how many of the store order's changes the ops cover. -/
structure HeadTreeStamp where
  objLen : Nat
  objH : Nat
  logLen : Nat
  logH : Nat
  dataH : Nat
  base : Nat
  deriving Repr, DecidableEq

def headTreeStampC : Codec HeadTreeStamp :=
  Codec.iso (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat
    (Codec.prod Codec.nat (Codec.prod Codec.nat Codec.nat)))))
    (fun (a,b,c,d,e,f) => ⟨a,b,c,d,e,f⟩)
    (fun s => (s.objLen,s.objH,s.logLen,s.logH,s.dataH,s.base)) (fun _ => rfl)

def headTreeStampB : BCodec headTreeStampC :=
  BCodec.iso (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat
    (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat BCodec.nat))))) _ _ _

theorem headTreeStamp_roundtrip (s : HeadTreeStamp) :
    headTreeStampB.decode (headTreeStampB.enc s ByteArray.empty) = some s := by
  rw [BCodec.decode_eq, headTreeStampB.enc_ok]
  simp only [ByteArray.toList_empty, List.nil_append]
  exact Codec.decode_encode _ _

/-- The two store files this stamp covers are still these ones, and the prefix
it names is still inside the store order: the same check the writer tables'
stamp makes (`FootStamp.covers`), with the prefix length. -/
def HeadTreeStamp.covers (s : HeadTreeStamp) (h : ByteArray → Nat) (ob lb : ByteArray)
    (changes : Nat) : Bool :=
  s.objLen ≤ ob.size && s.logLen ≤ lb.size && s.base ≤ changes &&
    s.logH == h (lb.extract 0 s.logLen) && s.objH == h (ob.extract 0 s.objLen)

/-- The two store files are exactly these ones and the store order is exactly
this long: what the live-file table needs, because `TreeK.flatten` is a merge
and not a fold, so there is no tail to extend it over. -/
def HeadTreeStamp.coversExact (s : HeadTreeStamp) (h : ByteArray → Nat) (ob lb : ByteArray)
    (changes : Nat) : Bool :=
  s.objLen == ob.size && s.logLen == lb.size && s.base == changes &&
    s.logH == h lb && s.objH == h ob

#print axioms applyTree_append
#print axioms allTops_cons
#print axioms allTops_append
#print axioms treeFold_eq_applyTree
#print axioms treeFold_empty
#print axioms headTreeTab_eq
#print axioms agrees_head
#print axioms headFilesTab_eq
#print axioms headFilesData_roundtrip
#print axioms headTreeData_roundtrip
#print axioms headTreeStamp_roundtrip

end Mochi.Disk
