import Lake
open Lake DSL
package spanranks
require mochi from "../../../spec"
lean_lib SpanRanksBaseline
lean_exe span_ranks_check where
  root := `SpanRanksCheck
lean_exe decl_span_profile where
  root := `DeclSpanProfile
