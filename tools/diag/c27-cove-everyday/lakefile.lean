import Lake
open Lake DSL
package cove_everyday_checks
require mochi from "../../../spec"
lean_exe snapshot_check where
  root := `SnapshotCheck
  moreLinkArgs := #["../../../spec/.lake/build/lib/libmochimmap.a",
    "../../../spec/.lake/build/lib/libmochifs.a"]
