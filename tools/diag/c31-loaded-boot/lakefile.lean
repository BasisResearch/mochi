import Lake
open Lake DSL
package loadedbootcheck
require mochi from "../../../spec"
lean_exe loaded_boot_profile where
  root := `Main
