import Lake
open Lake DSL
package request_scale_checks
require mochi from "../../../spec"
lean_exe clone_scale_check where
  root := `CloneScaleCheck
