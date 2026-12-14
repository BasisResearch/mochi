import Lake
open Lake DSL
package land_memory_checks
require mochi from "../../../spec"
lean_exe land_memory where
  root := `LandMemory

lean_exe land_memory_check where
  root := `LandMemoryCheck
