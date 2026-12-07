import Mochi.Lines.Graggle

namespace Mochi.Lines.DiffTests
open Mochi.Lines Anchor

#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == some [3, 1, 2, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == [[3, 1, 2, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == some [3, 1, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == [[3, 1, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩] == some [2, 3, 0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩] == [[2, 3, 0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .ins start stop, [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .ins start stop, [0, 1]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩, ⟨4, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩, ⟨4, .ins (atom 1) (atom 0), [0, 1, 2]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1]⟩, ⟨4, .ins (atom 1) stop, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1]⟩, ⟨4, .ins (atom 1) stop, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1]⟩, ⟨4, .ins (atom 1) stop, [0, 1, 2]⟩] == [[3, 1, 4]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩, ⟨4, .ins start (atom 1), [0, 1, 3]⟩] == some [4, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩, ⟨4, .ins start (atom 1), [0, 1, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩, ⟨4, .ins start (atom 1), [0, 1, 3]⟩] == [[4, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩] == some [2, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩] == [[2, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2, 3]⟩] == some [1, 3, 2, 4, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2, 3]⟩] == [[1, 3, 2, 4, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .ins start stop, [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .ins start stop, [0, 1]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == some [4, 1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 0) (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == [[4, 1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == some [1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == [[1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .ins (atom 0) (atom 1), [0, 1, 2]⟩, ⟨5, .del 1, [0, 1, 2, 3]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .ins (atom 0) (atom 1), [0, 1, 2]⟩, ⟨5, .del 1, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .ins (atom 0) (atom 1), [0, 1, 2]⟩, ⟨5, .del 1, [0, 1, 2, 3]⟩] == [[0, 4]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins (atom 0) stop, [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins (atom 0) stop, [0]⟩] == [[1, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩] == some [3, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩] == [[3, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == some [5, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .ins (atom 1) (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == [[5, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == some [0, 3, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == [[0, 3, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == some [2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩] == some [1, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩] == [[1, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == some [2, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == [[2, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 2), [0, 1, 2]⟩, ⟨4, .del 3, [0, 1, 2, 3]⟩] == some [2, 0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 2), [0, 1, 2]⟩, ⟨4, .del 3, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 2), [0, 1, 2]⟩, ⟨4, .del 3, [0, 1, 2, 3]⟩] == [[2, 0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩] == some [2, 3, 1, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩] == [[2, 3, 1, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩] == some [0, 1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩] == [[0, 1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩] == some [1, 0, 3, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩] == [[1, 0, 3, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == some [2, 3, 1, 4, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == [[2, 3, 1, 4, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩] == some [0, 1, 3, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩] == [[0, 1, 3, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == some [2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 2), [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 2), [0, 1, 2]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 2) stop, [0, 1, 2, 3]⟩, ⟨5, .del 1, [0, 1, 2, 3]⟩] == some [2, 4]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 2) stop, [0, 1, 2, 3]⟩, ⟨5, .del 1, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 2) stop, [0, 1, 2, 3]⟩, ⟨5, .del 1, [0, 1, 2, 3]⟩] == [[2, 4]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 1, [0, 1]⟩] == some [0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 1, [0, 1]⟩] == [[0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩, ⟨4, .ins start (atom 1), [0, 1, 2]⟩, ⟨5, .ins start (atom 1), [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩, ⟨4, .ins start (atom 1), [0, 1, 2]⟩, ⟨5, .ins start (atom 1), [0, 1, 2]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .ins start (atom 0), [0, 1, 2, 3]⟩] == some [5, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .ins start (atom 0), [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .ins start (atom 0), [0, 1, 2, 3]⟩] == [[5, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == some [2, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == [[2, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .del 0, [0, 1, 2, 4]⟩] == some [3, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .del 0, [0, 1, 2, 4]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩, ⟨5, .del 0, [0, 1, 2, 4]⟩] == [[3, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩] == some [2, 0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩] == [[2, 0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩] == some [0, 3]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩] == [[0, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩] == some [0, 2, 3, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩] == [[0, 2, 3, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩, ⟨4, .del 3, [0, 1, 3]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩, ⟨4, .del 3, [0, 1, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩, ⟨4, .del 3, [0, 1, 3]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨4, .ins (atom 3) (atom 1), [0, 1, 2, 3]⟩] == some [3, 4, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨4, .ins (atom 3) (atom 1), [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨4, .ins (atom 3) (atom 1), [0, 1, 2, 3]⟩] == [[3, 4, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩] == some [0, 3]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩] == [[0, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩] == [[1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .ins start (atom 0), [0, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .ins start (atom 0), [0, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .ins start (atom 0), [0, 2]⟩] == [[3, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 1, [0, 1]⟩] == some [0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 1, [0, 1]⟩] == [[0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2, 3]⟩, ⟨5, .ins (atom 3) stop, [0, 1, 2, 3, 4]⟩] == some [2, 1, 3, 5]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2, 3]⟩, ⟨5, .ins (atom 3) stop, [0, 1, 2, 3, 4]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2, 3]⟩, ⟨5, .ins (atom 3) stop, [0, 1, 2, 3, 4]⟩] == [[2, 1, 3, 5]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩] == some [3, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩] == [[3, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1]⟩] == [[3, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1]⟩] == [[3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1]⟩] == [[1, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == some [2, 1, 3, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == [[2, 1, 3, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == some [3, 1, 2, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == [[3, 1, 2, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩] == some [3, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩] == [[3, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == some [2, 1, 3, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == [[2, 1, 3, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩] == some [1, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩] == [[1, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .ins start (atom 2), [0, 2]⟩] == some [3, 2, 0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .ins start (atom 2), [0, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .ins start (atom 2), [0, 2]⟩] == [[3, 2, 0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == some [2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2]⟩] == some [3, 2, 4, 0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins start (atom 2), [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2]⟩] == [[3, 2, 4, 0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨5, .ins (atom 2) (atom 0), [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨5, .ins (atom 2) (atom 0), [0, 1, 2]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == some [2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨5, .ins (atom 0) stop, [0, 1, 2, 3, 4]⟩] == some [4, 1, 0, 5]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨5, .ins (atom 0) stop, [0, 1, 2, 3, 4]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨5, .ins (atom 0) stop, [0, 1, 2, 3, 4]⟩] == [[4, 1, 0, 5]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩] == some [2, 1, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩] == [[2, 1, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == some [1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == [[1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩] == some [1, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩] == [[1, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 0, [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 0, [0]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1, 2]⟩] == [[4, 2, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == some [0, 3, 1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == [[0, 3, 1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨5, .ins (atom 2) stop, [0, 1, 2, 3]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨5, .ins (atom 2) stop, [0, 1, 2, 3]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 1, [0, 1]⟩, ⟨4, .del 1, [0, 1]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 1, [0, 1]⟩, ⟨4, .del 1, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 1, [0, 1]⟩, ⟨4, .del 1, [0, 1]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩, ⟨4, .del 1, [0, 1, 3]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩, ⟨4, .del 1, [0, 1, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 0, [0, 1]⟩, ⟨4, .del 1, [0, 1, 3]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins start stop, [0, 2]⟩] == some [3]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins start stop, [0, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins start stop, [0, 2]⟩] == [[3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2, 3]⟩] == some [2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2, 3]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == some [0, 3, 1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == [[0, 3, 1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == some []
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩] == [[]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == [[2, 0, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2, 3]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2, 3]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == some [0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == [[0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == some [1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == [[1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .del 0, [0]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩, ⟨4, .del 3, [0, 1, 3]⟩] == some [1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩, ⟨4, .del 3, [0, 1, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1]⟩, ⟨4, .del 3, [0, 1, 3]⟩] == [[1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == some [2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .ins start (atom 1), [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .ins start (atom 1), [0, 1, 2]⟩] == [[4, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2]⟩, ⟨5, .ins (atom 1) stop, [0, 1, 2, 4]⟩] == some [2, 1, 5]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2]⟩, ⟨5, .ins (atom 1) stop, [0, 1, 2, 4]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩, ⟨4, .del 0, [0, 1, 2]⟩, ⟨5, .ins (atom 1) stop, [0, 1, 2, 4]⟩] == [[2, 1, 5]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 2), [0, 1, 2]⟩] == some [1, 4, 2, 3, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 2), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨4, .ins (atom 1) (atom 2), [0, 1, 2]⟩] == [[1, 4, 2, 3, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩] == some [2, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩] == [[2, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩] == some [1, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩] == [[1, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == some [1, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 2, [0, 1, 2]⟩] == [[1, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == some [2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .ins start stop, [0, 1]⟩] == [[2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩] == some [0, 2, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩] == [[0, 2, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == some [3, 1, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == [[3, 1, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨4, .ins (atom 0) stop, [0, 1]⟩] == some [2, 3, 1, 0, 4]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨4, .ins (atom 0) stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 1), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 1), [0, 1, 2]⟩, ⟨4, .ins (atom 0) stop, [0, 1]⟩] == [[2, 3, 1, 0, 4]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 0, [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 0, [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0]⟩, ⟨3, .del 0, [0]⟩] == [[1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins start (atom 0), [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins start (atom 0), [0]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0]⟩, ⟨3, .ins start (atom 0), [0]⟩] == [[3, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩, ⟨4, .ins (atom 3) (atom 0), [0, 1, 2, 3]⟩, ⟨5, .del 0, [0, 1, 2]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩, ⟨4, .ins (atom 3) (atom 0), [0, 1, 2, 3]⟩, ⟨5, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩, ⟨4, .ins (atom 3) (atom 0), [0, 1, 2, 3]⟩, ⟨5, .del 0, [0, 1, 2]⟩] == [[1, 3, 4, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 0), [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 0), [0]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩] == some [0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .del 2, [0, 1, 2, 3]⟩] == [[0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == some [1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .del 0, [0, 1, 2]⟩] == [[1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 1) stop, [0, 1]⟩] == some [1, 3]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 1) stop, [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .del 0, [0, 1]⟩, ⟨3, .ins (atom 1) stop, [0, 1]⟩] == [[1, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 1, [0, 1]⟩, ⟨4, .ins start (atom 1), [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 1, [0, 1]⟩, ⟨4, .ins start (atom 1), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .del 1, [0, 1]⟩, ⟨4, .ins start (atom 1), [0, 1]⟩] == [[4, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩] == some [1, 2, 0]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩] == [[1, 2, 0]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == some [0, 3, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 2), [0, 1, 2]⟩, ⟨4, .del 1, [0, 1, 2]⟩] == [[0, 3, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 2) (atom 0), [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1]⟩]).length == 3
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == some [1, 3, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins (atom 1) (atom 0), [0, 1, 2]⟩] == [[1, 3, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 0), [0]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins start (atom 0), [0]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2, 3]⟩, ⟨5, .ins start (atom 1), [0, 1, 2]⟩] == some [5, 1, 2, 4, 0, 3]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2, 3]⟩, ⟨5, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 1) (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .ins (atom 2) (atom 0), [0, 1, 2, 3]⟩, ⟨5, .ins start (atom 1), [0, 1, 2]⟩] == [[5, 1, 2, 4, 0, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 2) stop, [0, 1, 2]⟩] == some [0, 1, 2, 3]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 2) stop, [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins (atom 2) stop, [0, 1, 2]⟩] == [[0, 1, 2, 3]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1, 2]⟩] == some [4, 0, 3, 2, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 2), [0, 1, 2]⟩, ⟨4, .ins start (atom 0), [0, 1, 2]⟩] == [[4, 0, 3, 2, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == some [3, 1, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == [[3, 1, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .del 2, [0, 2]⟩] == some [0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .del 2, [0, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0]⟩, ⟨3, .del 2, [0, 2]⟩] == [[0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩] == some [3, 0, 1, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 1) stop, [0, 1]⟩, ⟨3, .ins start (atom 0), [0, 1, 2]⟩] == [[3, 0, 1, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩] == some [2, 0, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩] == [[2, 0, 1]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .ins (atom 0) stop, [0, 1]⟩] == none
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .del 1, [0, 1]⟩, ⟨3, .ins (atom 0) stop, [0, 1, 2]⟩, ⟨4, .ins (atom 0) stop, [0, 1]⟩]).length == 2
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == some [3, 1, 0, 2]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins start (atom 0), [0]⟩, ⟨2, .ins (atom 0) stop, [0, 1]⟩, ⟨3, .ins start (atom 1), [0, 1, 2]⟩] == [[3, 1, 0, 2]]
#guard graggleFlatten [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == some [2, 0, 3, 1]
#guard (specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩]).length == 1
#guard specResults [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins start (atom 0), [0, 1]⟩, ⟨3, .ins (atom 0) (atom 1), [0, 1, 2]⟩] == [[2, 0, 3, 1]]
end Mochi.Lines.DiffTests
