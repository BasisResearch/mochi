import Lake
open Lake DSL
package biglandtrace
require mochi from "../../../spec"
lean_exe tree_names_check where
  root := `TreeBench
lean_exe capfix_fixture where
  root := `Fixture
