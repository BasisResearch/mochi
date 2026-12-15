import Lake
open Lake DSL
package land_memory_checks
require mochi from "../../../spec"
lean_exe land_memory where
  root := `LandMemory

lean_exe land_memory_check where
  root := `LandMemoryCheck

lean_exe batch_shared_check where
  root := `BatchSharedCheck

lean_exe borrowed_shape_check where
  root := `BorrowedShapeCheck

lean_exe packet_plan_check where
  root := `PacketPlanCheck
