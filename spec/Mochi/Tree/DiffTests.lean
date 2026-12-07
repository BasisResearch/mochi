import Mochi.Tree.Graph

namespace Mochi.Tree.DiffTests
open Mochi.Tree

#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .rm 0, []⟩, ⟨2, .mv 0 .root "b", [0]⟩, ⟨3, .mv 0 (.inode 0) "b", [0, 1]⟩] == none
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .rm 0, []⟩, ⟨2, .mv 0 .root "b", [0]⟩, ⟨3, .mv 0 (.inode 0) "b", [0, 1]⟩] == none
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .rm 0, []⟩, ⟨2, .mv 0 .root "b", [0]⟩, ⟨3, .mv 0 (.inode 0) "b", [0, 1]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mv 0 (.inode 1) "b", [0, 1, 2, 3]⟩, ⟨5, .mk (.inode 1) "b" .file, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mv 0 (.inode 1) "b", [0, 1, 2, 3]⟩, ⟨5, .mk (.inode 1) "b" .file, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mv 0 (.inode 1) "b", [0, 1, 2, 3]⟩, ⟨5, .mk (.inode 1) "b" .file, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .file, [0, 1, 2]⟩] == some [(2, .root, "a"), (3, (.inode 2), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .file, [0, 1, 2]⟩] == some [(2, .root, "a"), (3, (.inode 2), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .file, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mk .root "b" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0]⟩, ⟨3, .mk .root "a" .dir, [0]⟩] == none
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mk .root "b" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0]⟩, ⟨3, .mk .root "a" .dir, [0]⟩] == none
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mk .root "b" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0]⟩, ⟨3, .mk .root "a" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .mv 2 .root "b", [0, 1, 2]⟩] == some [(2, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .mv 2 .root "b", [0, 1, 2]⟩] == some [(2, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .mv 2 .root "b", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, [0, 1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, [0, 1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "a", []⟩] == some [(0, .root, "a")]
#guard specDenote [⟨0, .mv 0 .root "a", []⟩] == some [(0, .root, "a")]
#guard (specResults [⟨0, .mv 0 .root "a", []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1]⟩] == some [(3, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1]⟩] == some [(3, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == some [(0, .root, "a"), (1, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == some [(0, .root, "a"), (1, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩] == some []
#guard specDenote [⟨0, .rm 0, []⟩] == some []
#guard (specResults [⟨0, .rm 0, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 .root "a", [0]⟩, ⟨3, .mk (.inode 0) "a" .file, [0, 1]⟩] == some [(0, .root, "a"), (3, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 .root "a", [0]⟩, ⟨3, .mk (.inode 0) "a" .file, [0, 1]⟩] == some [(0, .root, "a"), (3, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 .root "a", [0]⟩, ⟨3, .mk (.inode 0) "a" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mk .root "b" .dir, []⟩] == some [(1, .root, "b")]
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mk .root "b" .dir, []⟩] == some [(1, .root, "b")]
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mk .root "b" .dir, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .file, [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1]⟩] == some [(0, .root, "a"), (2, (.inode 0), "a"), (3, (.inode 2), "a")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .file, [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1]⟩] == some [(0, .root, "a"), (2, (.inode 0), "a"), (3, (.inode 2), "a")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .file, [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2, 3]⟩] == some [(1, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2, 3]⟩] == some [(1, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "b", [0]⟩] == some [(0, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "b", [0]⟩] == some [(0, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "b", [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0, 1]⟩] == some []
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0, 1]⟩] == some []
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩, ⟨3, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨4, .mk (.inode 0) "b" .file, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩, ⟨3, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨4, .mk (.inode 0) "b" .file, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩, ⟨3, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨4, .mk (.inode 0) "b" .file, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "a", []⟩, ⟨3, .rm 0, [0, 1]⟩] == none
#guard specDenote [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "a", []⟩, ⟨3, .rm 0, [0, 1]⟩] == none
#guard (specResults [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "a", []⟩, ⟨3, .rm 0, [0, 1]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩, ⟨4, .mk .root "a" .dir, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩, ⟨4, .mk .root "a" .dir, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩, ⟨4, .mk .root "a" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1]⟩, ⟨4, .mv 3 .root "a", [0, 1, 3]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1]⟩, ⟨4, .mv 3 .root "a", [0, 1, 3]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1]⟩, ⟨4, .mv 3 .root "a", [0, 1, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, []⟩, ⟨2, .mv 0 (.inode 1) "b", [1]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, []⟩, ⟨2, .mv 0 (.inode 1) "b", [1]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, []⟩, ⟨2, .mv 0 (.inode 1) "b", [1]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩] == some [(0, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩] == some [(0, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == some [(0, .root, "a"), (1, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == some [(0, .root, "a"), (1, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩] == some []
#guard specDenote [⟨0, .rm 0, []⟩] == some []
#guard (specResults [⟨0, .rm 0, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩] == some []
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩] == some []
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .rm 0, []⟩, ⟨3, .rm 0, []⟩, ⟨4, .mk (.inode 0) "a" .dir, [1, 3]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .rm 0, []⟩, ⟨3, .rm 0, []⟩, ⟨4, .mk (.inode 0) "a" .dir, [1, 3]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .rm 0, []⟩, ⟨3, .rm 0, []⟩, ⟨4, .mk (.inode 0) "a" .dir, [1, 3]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩] == some [(0, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩] == some [(0, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨4, .mk (.inode 1) "a" .dir, [0, 1]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨4, .mk (.inode 1) "a" .dir, [0, 1]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨4, .mk (.inode 1) "a" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk .root "a" .dir, []⟩, ⟨2, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨3, .mv 1 (.inode 1) "b", [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk .root "a" .dir, []⟩, ⟨2, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨3, .mv 1 (.inode 1) "b", [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk .root "a" .dir, []⟩, ⟨2, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨3, .mv 1 (.inode 1) "b", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .mv 2 .root "b", [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .mv 2 .root "b", [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .mv 2 .root "b", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(4, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(4, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == none
#guard specDenote [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == none
#guard (specResults [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk .root "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "a", [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a"), (3, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "a", [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a"), (3, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "a", [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "b" .file, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "b" .file, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "b" .file, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mv 0 (.inode 0) "a", [0, 1]⟩] == none
#guard specDenote [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mv 0 (.inode 0) "a", [0, 1]⟩] == none
#guard (specResults [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mv 0 (.inode 0) "a", [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mv 1 .root "b", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "b", [0, 1, 2]⟩] == some [(0, (.inode 1), "b"), (1, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mv 1 .root "b", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "b", [0, 1, 2]⟩] == some [(0, (.inode 1), "b"), (1, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mv 1 .root "b", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "b", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "a" .dir, [0, 1, 2]⟩] == some [(2, .root, "a"), (3, .root, "b"), (4, (.inode 2), "a")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "a" .dir, [0, 1, 2]⟩] == some [(2, .root, "a"), (3, .root, "b"), (4, (.inode 2), "a")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "a" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 .root "b", []⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(4, .root, "b")]
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 .root "b", []⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(4, .root, "b")]
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 .root "b", []⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩] == some [(2, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩] == some [(2, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mv 0 .root "b", []⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mv 0 .root "b", []⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mv 0 .root "b", []⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .rm 2, [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0]⟩, ⟨3, .mk .root "b" .dir, [0, 2]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (2, (.inode 0), "a"), (3, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0]⟩, ⟨3, .mk .root "b" .dir, [0, 2]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (2, (.inode 0), "a"), (3, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0]⟩, ⟨3, .mk .root "b" .dir, [0, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩] == some [(0, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩] == some [(0, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩, ⟨2, .mv 0 (.inode 0) "b", []⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩, ⟨2, .mv 0 (.inode 0) "b", []⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩, ⟨2, .mv 0 (.inode 0) "b", []⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (2, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (2, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .rm 0, [0]⟩]).length == 2
#guard treeFlatten [⟨0, .mv 0 .root "a", []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩] == none
#guard specDenote [⟨0, .mv 0 .root "a", []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩] == none
#guard (specResults [⟨0, .mv 0 .root "a", []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩] == some [(2, .root, "a"), (3, (.inode 2), "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩] == some [(2, .root, "a"), (3, (.inode 2), "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2]⟩, ⟨5, .rm 0, [0, 1, 2, 4]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2]⟩, ⟨5, .rm 0, [0, 1, 2, 4]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2]⟩, ⟨5, .rm 0, [0, 1, 2, 4]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩, ⟨2, .rm 0, [1]⟩, ⟨3, .mv 0 (.inode 0) "a", [0]⟩] == none
#guard specDenote [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩, ⟨2, .rm 0, [1]⟩, ⟨3, .mv 0 (.inode 0) "a", [0]⟩] == none
#guard (specResults [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 (.inode 0) "b", []⟩, ⟨2, .rm 0, [1]⟩, ⟨3, .mv 0 (.inode 0) "a", [0]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨4, .mk (.inode 1) "b" .file, [0, 1]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨4, .mk (.inode 1) "b" .file, [0, 1]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨4, .mk (.inode 1) "b" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 .root "b", [0]⟩] == some [(0, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 .root "b", [0]⟩] == some [(0, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 .root "b", [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk .root "b" .dir, []⟩] == none
#guard specDenote [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk .root "b" .dir, []⟩] == none
#guard (specResults [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk .root "b" .dir, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 1) "a", [0, 1, 2]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (2, (.inode 1), "a")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 1) "a", [0, 1, 2]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (2, (.inode 1), "a")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 1) "a", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mv 2 .root "a", [0, 1, 2, 3]⟩] == some [(2, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mv 2 .root "a", [0, 1, 2, 3]⟩] == some [(2, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mv 2 .root "a", [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, []⟩, ⟨2, .mk (.inode 0) "b" .dir, [1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 0), "b")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, []⟩, ⟨2, .mk (.inode 0) "b" .dir, [1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 0), "b")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, []⟩, ⟨2, .mk (.inode 0) "b" .dir, [1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩] == some [(0, .root, "a"), (1, .root, "b"), (2, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩] == some [(0, .root, "a"), (1, .root, "b"), (2, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mv 0 .root "b", [0]⟩, ⟨3, .mk .root "a" .file, [0, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mv 0 .root "b", [0]⟩, ⟨3, .mk .root "a" .file, [0, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mv 0 .root "b", [0]⟩, ⟨3, .mk .root "a" .file, [0, 2]⟩]).length == 2
#guard treeFlatten [⟨0, .rm 0, []⟩] == some []
#guard specDenote [⟨0, .rm 0, []⟩] == some []
#guard (specResults [⟨0, .rm 0, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩] == some [(2, .root, "b"), (3, (.inode 2), "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩] == some [(2, .root, "b"), (3, (.inode 2), "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 0) "a" .file, [0, 1, 2]⟩] == some [(0, .root, "a"), (2, .root, "b"), (3, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 0) "a" .file, [0, 1, 2]⟩] == some [(0, .root, "a"), (2, .root, "b"), (3, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 0) "a" .file, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "b", []⟩, ⟨3, .mk .root "b" .dir, [0, 1]⟩, ⟨4, .rm 3, []⟩] == none
#guard specDenote [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "b", []⟩, ⟨3, .mk .root "b" .dir, [0, 1]⟩, ⟨4, .rm 3, []⟩] == none
#guard (specResults [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "b", []⟩, ⟨3, .mk .root "b" .dir, [0, 1]⟩, ⟨4, .rm 3, []⟩]).length == 4
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2]⟩] == some []
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2]⟩] == some []
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩] == some [(0, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩] == some [(0, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "a", []⟩, ⟨3, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨4, .mv 3 .root "a", [0, 1, 3]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "a", []⟩, ⟨3, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨4, .mv 3 .root "a", [0, 1, 3]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mv 0 (.inode 0) "a", []⟩, ⟨3, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨4, .mv 3 .root "a", [0, 1, 3]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "a" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "a" .dir, [0, 1, 2, 3]⟩] == some [(2, .root, "b"), (3, .root, "a"), (4, (.inode 2), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "a" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "a" .dir, [0, 1, 2, 3]⟩] == some [(2, .root, "b"), (3, .root, "a"), (4, (.inode 2), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "a" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 2) "a" .dir, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨4, .rm 0, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨4, .rm 0, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨4, .rm 0, [0, 1, 2]⟩]).length == 2
#guard treeFlatten [⟨0, .mv 0 .root "a", []⟩] == some [(0, .root, "a")]
#guard specDenote [⟨0, .mv 0 .root "a", []⟩] == some [(0, .root, "a")]
#guard (specResults [⟨0, .mv 0 .root "a", []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩] == some [(0, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩] == some [(0, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩] == some [(0, .root, "a"), (2, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩] == some [(0, .root, "a"), (2, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩] == none
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩] == none
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mv 0 (.inode 0) "a", [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩] == some []
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩] == some []
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .mv 2 .root "b", [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2]⟩, ⟨5, .rm 2, [0, 1, 2, 3]⟩] == some []
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .mv 2 .root "b", [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2]⟩, ⟨5, .rm 2, [0, 1, 2, 3]⟩] == some []
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .mv 2 .root "b", [0, 1, 2]⟩, ⟨4, .rm 2, [0, 1, 2]⟩, ⟨5, .rm 2, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 (.inode 0) "a", []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 1 .root "a", []⟩] == none
#guard specDenote [⟨0, .mv 0 (.inode 0) "a", []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 1 .root "a", []⟩] == none
#guard (specResults [⟨0, .mv 0 (.inode 0) "a", []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 1 .root "a", []⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .rm 0, [0, 1]⟩] == some [(1, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .rm 0, [0, 1]⟩] == some [(1, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .rm 0, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩] == none
#guard specDenote [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩] == none
#guard (specResults [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 0, [0]⟩] == some [(1, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 0, [0]⟩] == some [(1, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 0, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a"), (2, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a"), (2, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mk .root "a" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .mv 0 .root "b", []⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .mv 0 .root "b", []⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .mv 0 .root "b", []⟩]).length == 3
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .dir, [0]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .dir, [0]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(2, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(2, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, []⟩, ⟨3, .mk .root "a" .dir, [2]⟩, ⟨4, .rm 1, [2]⟩] == none
#guard specDenote [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, []⟩, ⟨3, .mk .root "a" .dir, [2]⟩, ⟨4, .rm 1, [2]⟩] == none
#guard (specResults [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, []⟩, ⟨3, .mk .root "a" .dir, [2]⟩, ⟨4, .rm 1, [2]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩] == some [(2, .root, "b"), (3, .root, "a")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩] == some [(2, .root, "b"), (3, .root, "a")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mv 1 .root "a", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "a" .file, [0, 1, 2]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "b"), (4, (.inode 1), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mv 1 .root "a", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "a" .file, [0, 1, 2]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "b"), (4, (.inode 1), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mv 1 .root "a", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "a" .file, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .mv 0 .root "b", []⟩, ⟨2, .mv 0 .root "a", []⟩, ⟨3, .rm 0, []⟩] == none
#guard specDenote [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .mv 0 .root "b", []⟩, ⟨2, .mv 0 .root "a", []⟩, ⟨3, .rm 0, []⟩] == none
#guard (specResults [⟨0, .mk (.inode 0) "a" .dir, []⟩, ⟨1, .mv 0 .root "b", []⟩, ⟨2, .mv 0 .root "a", []⟩, ⟨3, .rm 0, []⟩]).length == 4
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "b", [0, 1, 2]⟩] == some [(0, (.inode 1), "b"), (1, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "b", [0, 1, 2]⟩] == some [(0, (.inode 1), "b"), (1, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "b", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mk .root "a" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 0) "a" .file, [0, 1, 2, 3]⟩] == some [(0, .root, "b"), (1, (.inode 0), "b"), (3, .root, "a"), (4, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mk .root "a" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 0) "a" .file, [0, 1, 2, 3]⟩] == some [(0, .root, "b"), (1, (.inode 0), "b"), (3, .root, "a"), (4, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mk .root "a" .file, [0, 1, 2]⟩, ⟨4, .mk (.inode 0) "a" .file, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩] == none
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩] == none
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1, 2, 3]⟩] == some [(3, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1, 2, 3]⟩] == some [(3, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "a", []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .mv 1 .root "b", [1]⟩, ⟨3, .mv 1 (.inode 1) "a", [0]⟩, ⟨4, .mv 1 (.inode 1) "b", []⟩] == none
#guard specDenote [⟨0, .mv 0 .root "a", []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .mv 1 .root "b", [1]⟩, ⟨3, .mv 1 (.inode 1) "a", [0]⟩, ⟨4, .mv 1 (.inode 1) "b", []⟩] == none
#guard (specResults [⟨0, .mv 0 .root "a", []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .mv 1 .root "b", [1]⟩, ⟨3, .mv 1 (.inode 1) "a", [0]⟩, ⟨4, .mv 1 (.inode 1) "b", []⟩]).length == 3
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2]⟩] == some [(1, .root, "a"), (2, (.inode 1), "a"), (4, (.inode 1), "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2]⟩] == some [(1, .root, "a"), (2, (.inode 1), "a"), (4, (.inode 1), "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩] == some [(0, .root, "b"), (1, (.inode 0), "b"), (2, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩] == some [(0, .root, "b"), (1, (.inode 0), "b"), (2, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩, ⟨2, .mk (.inode 0) "a" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩] == some [(2, .root, "a")]
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩] == some [(2, .root, "a")]
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mv 1 .root "b", [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2, 3]⟩] == some [(1, .root, "b"), (4, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mv 1 .root "b", [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2, 3]⟩] == some [(1, .root, "b"), (4, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mv 1 .root "b", [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 1) "b", [0, 1, 2]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 1) "b", [0, 1, 2]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 1) "b", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk (.inode 0) "a" .dir, []⟩] == none
#guard specDenote [⟨0, .mk (.inode 0) "a" .dir, []⟩] == none
#guard (specResults [⟨0, .mk (.inode 0) "a" .dir, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩] == some [(2, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩] == some [(2, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .rm 0, [0]⟩] == some []
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .rm 0, [0]⟩] == some []
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .rm 0, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mk .root "a" .dir, []⟩] == some [(1, .root, "a")]
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mk .root "a" .dir, []⟩] == some [(1, .root, "a")]
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mk .root "a" .dir, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .rm 0, [0]⟩] == some []
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .rm 0, [0]⟩] == some []
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .rm 0, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk .root "a" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, [0, 1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, [0, 1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (2, (.inode 1), "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mk (.inode 1) "a" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2, 3]⟩, ⟨5, .mv 1 (.inode 0) "a", [0, 1, 2, 3, 4]⟩] == some [(0, .root, "a"), (1, (.inode 0), "a"), (4, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2, 3]⟩, ⟨5, .mv 1 (.inode 0) "a", [0, 1, 2, 3, 4]⟩] == some [(0, .root, "a"), (1, (.inode 0), "a"), (4, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩, ⟨4, .mk .root "b" .dir, [0, 1, 2, 3]⟩, ⟨5, .mv 1 (.inode 0) "a", [0, 1, 2, 3, 4]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "b", []⟩] == some [(0, .root, "b")]
#guard specDenote [⟨0, .mv 0 .root "b", []⟩] == some [(0, .root, "b")]
#guard (specResults [⟨0, .mv 0 .root "b", []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (4, (.inode 1), "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1]⟩] == some [(0, .root, "b"), (1, .root, "a"), (4, (.inode 1), "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk (.inode 0) "b" .dir, []⟩, ⟨2, .mv 1 .root "b", [0]⟩, ⟨3, .mv 1 (.inode 1) "a", [0, 1]⟩] == none
#guard specDenote [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk (.inode 0) "b" .dir, []⟩, ⟨2, .mv 1 .root "b", [0]⟩, ⟨3, .mv 1 (.inode 1) "a", [0, 1]⟩] == none
#guard (specResults [⟨0, .mv 0 .root "b", []⟩, ⟨1, .mk (.inode 0) "b" .dir, []⟩, ⟨2, .mv 1 .root "b", [0]⟩, ⟨3, .mv 1 (.inode 1) "a", [0, 1]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩] == some [(0, .root, "a"), (1, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩] == some [(0, .root, "a"), (1, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mk (.inode 0) "a" .dir, [0, 1, 2]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (3, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mk (.inode 0) "a" .dir, [0, 1, 2]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b"), (3, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mv 1 (.inode 0) "b", [0, 1]⟩, ⟨3, .mk (.inode 0) "a" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .dir, []⟩, ⟨4, .mv 3 (.inode 2) "a", [0, 3]⟩] == some [(0, .root, "b"), (2, .root, "a"), (3, (.inode 2), "a")]
#guard specDenote [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .dir, []⟩, ⟨4, .mv 3 (.inode 2) "a", [0, 3]⟩] == some [(0, .root, "b"), (2, .root, "a"), (3, (.inode 2), "a")]
#guard (specResults [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .dir, []⟩, ⟨4, .mv 3 (.inode 2) "a", [0, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩] == some [(0, .root, "a"), (3, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩] == some [(0, .root, "a"), (3, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == none
#guard specDenote [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == none
#guard (specResults [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mk (.inode 0) "a" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "b" .file, [0]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "b" .file, [0]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mk .root "b" .file, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(2, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(2, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .rm 0, [0, 1]⟩] == some []
#guard specDenote [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .rm 0, [0, 1]⟩] == some []
#guard (specResults [⟨0, .mv 0 (.inode 0) "b", []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .rm 0, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩] == some [(0, .root, "a"), (1, (.inode 0), "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .file, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(0, .root, "a"), (2, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩] == some [(0, .root, "a"), (2, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0]⟩] == some [(0, (.inode 1), "b"), (1, .root, "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0]⟩] == some [(0, (.inode 1), "b"), (1, .root, "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1]⟩, ⟨4, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1]⟩, ⟨4, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk .root "b" .file, [0, 1]⟩, ⟨4, .mk (.inode 2) "b" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, []⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, []⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .rm 0, []⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2, 3]⟩, ⟨5, .mv 0 .root "b", [0, 1, 2]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a"), (2, (.inode 0), "b"), (4, (.inode 1), "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2, 3]⟩, ⟨5, .mv 0 .root "b", [0, 1, 2]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a"), (2, (.inode 0), "b"), (4, (.inode 1), "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0, 1]⟩, ⟨3, .mv 0 .root "b", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2, 3]⟩, ⟨5, .mv 0 .root "b", [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .dir, [0, 1, 2]⟩] == some [(2, .root, "b"), (3, (.inode 2), "a")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .dir, [0, 1, 2]⟩] == some [(2, .root, "b"), (3, (.inode 2), "a")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk .root "b" .dir, [0, 1]⟩, ⟨3, .mk (.inode 2) "a" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mk .root "a" .dir, []⟩] == some [(1, .root, "a")]
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mk .root "a" .dir, []⟩] == some [(1, .root, "a")]
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mk .root "a" .dir, []⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1, 2, 3]⟩] == some []
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1, 2, 3]⟩] == some []
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .rm 1, [0, 1]⟩, ⟨3, .mv 0 .root "a", [0, 1, 2]⟩, ⟨4, .rm 0, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .rm 0, [0]⟩, ⟨2, .mk (.inode 0) "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mv 1 (.inode 1) "b", []⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mv 1 (.inode 1) "b", []⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mv 1 (.inode 1) "b", []⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩] == some [(0, .root, "a")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩] == some [(0, .root, "a")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .rm 1, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 0) "b", [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1, 2, 3]⟩] == some [(0, .root, "a"), (2, (.inode 0), "b")]
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 0) "b", [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1, 2, 3]⟩] == some [(0, .root, "a"), (2, (.inode 0), "b")]
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩, ⟨2, .mk .root "b" .file, [0, 1]⟩, ⟨3, .mv 2 (.inode 0) "b", [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mk .root "b" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0]⟩, ⟨3, .mv 0 (.inode 1) "b", [0]⟩, ⟨4, .mv 2 (.inode 0) "a", [0, 2]⟩] == some [(0, (.inode 1), "b"), (1, .root, "b"), (2, (.inode 0), "a")]
#guard specDenote [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mk .root "b" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0]⟩, ⟨3, .mv 0 (.inode 1) "b", [0]⟩, ⟨4, .mv 2 (.inode 0) "a", [0, 2]⟩] == some [(0, (.inode 1), "b"), (1, .root, "b"), (2, (.inode 0), "a")]
#guard (specResults [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mk .root "b" .dir, []⟩, ⟨2, .mk .root "b" .dir, [0]⟩, ⟨3, .mv 0 (.inode 1) "b", [0]⟩, ⟨4, .mv 2 (.inode 0) "a", [0, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 1) "a" .file, [0, 1]⟩] == some [(0, .root, "b"), (1, (.inode 0), "b"), (2, (.inode 1), "b"), (3, (.inode 1), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 1) "a" .file, [0, 1]⟩] == some [(0, .root, "b"), (1, (.inode 0), "b"), (2, (.inode 1), "b"), (3, (.inode 1), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 1) "a" .file, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mv 0 .root "a", []⟩, ⟨1, .rm 0, []⟩, ⟨2, .mv 0 .root "a", [0]⟩] == none
#guard specDenote [⟨0, .mv 0 .root "a", []⟩, ⟨1, .rm 0, []⟩, ⟨2, .mv 0 .root "a", [0]⟩] == none
#guard (specResults [⟨0, .mv 0 .root "a", []⟩, ⟨1, .rm 0, []⟩, ⟨2, .mv 0 .root "a", [0]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "a", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2, 3]⟩] == some [(0, (.inode 1), "a"), (1, .root, "a"), (4, (.inode 1), "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "a", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2, 3]⟩] == some [(0, (.inode 1), "a"), (1, .root, "a"), (4, (.inode 1), "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "b", [0, 1]⟩, ⟨3, .mv 0 (.inode 1) "a", [0, 1, 2]⟩, ⟨4, .mk (.inode 1) "b" .dir, [0, 1, 2, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 0) "b" .file, [0, 1]⟩, ⟨4, .mk (.inode 0) "a" .dir, [0, 1, 3]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 0) "b" .file, [0, 1]⟩, ⟨4, .mk (.inode 0) "a" .dir, [0, 1, 3]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mv 0 .root "a", [0]⟩, ⟨2, .mk (.inode 0) "a" .dir, [0, 1]⟩, ⟨3, .mk (.inode 0) "b" .file, [0, 1]⟩, ⟨4, .mk (.inode 0) "a" .dir, [0, 1, 3]⟩]).length == 1
#guard treeFlatten [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == none
#guard specDenote [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩] == none
#guard (specResults [⟨0, .mk (.inode 0) "b" .dir, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mv 0 .root "a", [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2, 3]⟩, ⟨5, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(4, .root, "a"), (5, .root, "b")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mv 0 .root "a", [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2, 3]⟩, ⟨5, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(4, .root, "a"), (5, .root, "b")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mv 0 .root "b", [0]⟩, ⟨2, .mv 0 .root "a", [0, 1]⟩, ⟨3, .rm 0, [0, 1, 2]⟩, ⟨4, .mk .root "a" .file, [0, 1, 2, 3]⟩, ⟨5, .mk .root "b" .dir, [0, 1, 2]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .mk .root "a" .dir, [0]⟩] == none
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .mk .root "a" .dir, [0]⟩] == none
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk .root "a" .file, [0]⟩, ⟨2, .mk .root "a" .dir, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .rm 0, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mv 1 .root "b", [0]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1, 2]⟩, ⟨4, .mv 3 (.inode 3) "b", [0, 1, 2, 3]⟩] == none
#guard specDenote [⟨0, .rm 0, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mv 1 .root "b", [0]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1, 2]⟩, ⟨4, .mv 3 (.inode 3) "b", [0, 1, 2, 3]⟩] == none
#guard (specResults [⟨0, .rm 0, []⟩, ⟨1, .mk (.inode 0) "a" .dir, [0]⟩, ⟨2, .mv 1 .root "b", [0]⟩, ⟨3, .mk (.inode 1) "b" .dir, [0, 1, 2]⟩, ⟨4, .mv 3 (.inode 3) "b", [0, 1, 2, 3]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 1) "a" .dir, [0, 1]⟩] == some [(0, .root, "a"), (1, .root, "b"), (2, (.inode 1), "b"), (3, (.inode 1), "a")]
#guard specDenote [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 1) "a" .dir, [0, 1]⟩] == some [(0, .root, "a"), (1, .root, "b"), (2, (.inode 1), "b"), (3, (.inode 1), "a")]
#guard (specResults [⟨0, .mk .root "a" .file, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mk (.inode 1) "b" .file, [0, 1]⟩, ⟨3, .mk (.inode 1) "a" .dir, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mk (.inode 0) "b" .dir, [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mk (.inode 0) "b" .dir, [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mk .root "b" .dir, [0]⟩, ⟨2, .mv 0 (.inode 1) "a", [0, 1]⟩, ⟨3, .mk (.inode 0) "b" .dir, [0, 1, 2]⟩, ⟨4, .rm 1, [0, 1]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .rm 0, []⟩, ⟨3, .rm 0, [2]⟩, ⟨4, .mv 0 (.inode 0) "a", [2, 3]⟩] == none
#guard specDenote [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .rm 0, []⟩, ⟨3, .rm 0, [2]⟩, ⟨4, .mv 0 (.inode 0) "a", [2, 3]⟩] == none
#guard (specResults [⟨0, .mk .root "a" .dir, []⟩, ⟨1, .mv 0 (.inode 0) "a", []⟩, ⟨2, .rm 0, []⟩, ⟨3, .rm 0, [2]⟩, ⟨4, .mv 0 (.inode 0) "a", [2, 3]⟩]).length == 2
#guard treeFlatten [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard specDenote [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩] == some [(0, .root, "b"), (1, (.inode 0), "a")]
#guard (specResults [⟨0, .mk .root "b" .dir, []⟩, ⟨1, .mk (.inode 0) "a" .file, [0]⟩]).length == 1
#guard treeFlatten [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(1, .root, "a"), (3, .root, "b")]
#guard specDenote [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mk .root "b" .dir, [0, 1, 2]⟩] == some [(1, .root, "a"), (3, .root, "b")]
#guard (specResults [⟨0, .mk .root "b" .file, []⟩, ⟨1, .mk .root "a" .dir, [0]⟩, ⟨2, .rm 0, [0, 1]⟩, ⟨3, .mk .root "b" .dir, [0, 1, 2]⟩]).length == 1
end Mochi.Tree.DiffTests
