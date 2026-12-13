import Lake
open Lake DSL
package treeduptrace
require mochi from "../../../../spec"
lean_exe tree_dup_trace where
  root := `Trace
lean_exe tree_dup_objects where
  root := `ObjectCausality

lean_exe tree_dup_replay699 where
  root := `Replay699

lean_exe tree_dup_repaircheck where
  root := `RepairCheck
