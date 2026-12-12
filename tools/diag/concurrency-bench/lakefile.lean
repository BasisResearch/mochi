import Lake
open Lake DSL
package concurrencyBench
require mochi from "../../../spec"
@[default_target]
lean_exe concurrencybench where
  root := `ConcurrencyBench
  moreLinkArgs := #["-Wl,--whole-archive", "../../../spec/.lake/build/lib/libmochifs.a", "../../../spec/.lake/build/lib/libmochimmap.a", "-Wl,--no-whole-archive"]
