import Lake
open Lake DSL
package flagsextend
require mochi from "../../../spec"
lean_lib FlagExtendBaseline
lean_lib FlagMemoBaseline
lean_exe flags_extend_profile where
  root := `FlagExtendProfile
lean_exe flags_extend_capture where
  root := `FlagExtendCapture
lean_exe flags_extend_check where
  root := `FlagExtendCheck
