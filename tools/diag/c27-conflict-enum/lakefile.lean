import Lake
open Lake DSL
package conflictenumtrace
require mochi from "../../../spec"
lean_exe conflict_names_check where
  root := `ConflictNames
lean_exe clean_refresh_fixture where
  root := `Fixture
