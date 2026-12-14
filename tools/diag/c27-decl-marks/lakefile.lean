import Lake
open Lake DSL
package declmarks
require mochi from "../../../spec"
lean_lib DeclMarksBaseline
lean_exe decl_marks_profile where
  root := `DeclMarksProfile
lean_exe decl_marks_check where
  root := `DeclMarksCheck
