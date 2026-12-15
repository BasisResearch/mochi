import Lake
open Lake DSL
package native_land_memory_checks
require mochi from "../../../spec"
lean_exe native_land_memory_check where
  root := `Check

lean_exe native_decl_reads_probe where
  root := `DeclReadsProbe

lean_exe native_land_drops_check where
  root := `CheckDrops

lean_exe native_land_span_check where
  root := `CheckSpan

lean_exe native_land_append_check where
  root := `CheckAppend

lean_exe native_land_delta_check where
  root := `CheckDelta

lean_exe native_report_flags_check where
  root := `CheckReportFlags
