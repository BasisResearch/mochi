import Lake
open Lake DSL
package cove_dogfood_checks
require mochi from "../../../spec"
lean_exe append_check where
  root := `AppendCheck
  moreLinkArgs := #["../../../spec/.lake/build/lib/libmochimmap.a",
    "../../../spec/.lake/build/lib/libmochifs.a"]
