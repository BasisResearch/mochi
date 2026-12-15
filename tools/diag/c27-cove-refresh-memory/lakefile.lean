import Lake
open Lake DSL
package cove_refresh_memory_checks
require mochi from "../../../spec"
lean_lib Reference
lean_exe refresh_memory_check where
  root := `Check
  moreLinkArgs := #["../../../spec/.lake/build/lib/libmochimmap.a",
    "../../../spec/.lake/build/lib/libmochifs.a"]
