import Mochi.Tree.Graph

namespace Mochi.Tree.Tests
open Mochi.Tree Parent Kind

def mk (id : Nat) (p : Parent) (n : Name) (k : Kind) (past : List Nat) : Op := ⟨id, .mk p n k, past⟩
def mv (id f : Nat) (p : Parent) (n : Name) (past : List Nat) : Op := ⟨id, .mv f p n, past⟩
def rm (id f : Nat) (past : List Nat) : Op := ⟨id, .rm f, past⟩

-- base: directories 0 = /a and 1 = /b, file 2 = /a/x
def base : List Op := [mk 0 root "a" dir [], mk 1 root "b" dir [0], mk 2 (inode 0) "x" file [0, 1]]

-- A removes /a/x then /a; B makes /a/y: zombie directory (orphan).
def orphan := base ++ [rm 3 2 [0,1,2], rm 4 0 [0,1,2,3], mk 5 (inode 0) "y" file [0,1,2]]
#guard treeFlatten orphan == none
#guard (specResults orphan).length == 1      -- deterministic, but not a tree
#guard specDenote orphan == none

-- A moves /a into /b; B moves /b into /a: cycle.
def cycle := base ++ [mv 3 0 (inode 1) "a" [0,1,2], mv 4 1 (inode 0) "b" [0,1,2]]
#guard treeFlatten cycle == none
#guard (specResults cycle).length == 1
#guard specDenote cycle == none

-- A renames x to y, B renames x to z: parallel renames.
def parallel := base ++ [mv 3 2 (inode 0) "y" [0,1,2], mv 4 2 (inode 0) "z" [0,1,2]]
#guard treeFlatten parallel == none
#guard (specResults parallel).length == 2

-- Both rename x to y: they agree, so clean (Pijul without dedup flags this).
def sameRename := base ++ [mv 3 2 (inode 0) "y" [0,1,2], mv 4 2 (inode 0) "y" [0,1,2]]
#guard treeFlatten sameRename == some [(0, root, "a"), (1, root, "b"), (2, inode 0, "y")]
#guard specDenote sameRename == treeFlatten sameRename

-- A removes x, B moves it: zombie file (git's rename/delete conflict).
def rmMv := base ++ [rm 3 2 [0,1,2], mv 4 2 (inode 1) "x" [0,1,2]]
#guard treeFlatten rmMv == none
#guard (specResults rmMv).length == 2

-- Both make /b/n: duplicate names.
def dupName := base ++ [mk 3 (inode 1) "n" file [0,1,2], mk 4 (inode 1) "n" dir [0,1,2]]
#guard treeFlatten dupName == none
#guard specDenote dupName == none

-- A moves x into /b, B makes /c: disjoint edits, clean.
def disjoint := base ++ [mv 3 2 (inode 1) "x" [0,1,2], mk 4 root "c" file [0,1,2]]
#guard treeFlatten disjoint == some [(0, root, "a"), (1, root, "b"), (2, inode 1, "x"), (4, root, "c")]
#guard specDenote disjoint == treeFlatten disjoint

-- A removes /b, B moves x into /b: zombie directory.
def mvIntoRemoved := base ++ [rm 3 1 [0,1,2], mv 4 2 (inode 1) "x" [0,1,2]]
#guard treeFlatten mvIntoRemoved == none
#guard specDenote mvIntoRemoved == none

-- Same, but B then moves x back out: clean, /b stays removed.
def mvInAndOut := mvIntoRemoved ++ [mv 5 2 root "x" [0,1,2,4]]
#guard treeFlatten mvInAndOut == some [(0, root, "a"), (2, root, "x")]
#guard specDenote mvInAndOut == treeFlatten mvInAndOut

end Mochi.Tree.Tests
