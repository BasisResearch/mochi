import Lake
open Lake DSL

/-- C28: Mochi's history compressed with the vendored lean-zip: the segment format and its
round-trip theorem (`ZipBench/Segment.lean`), and the benchmark (`zipbench`,
docs/history-compression.md). Not part of Mochi's build: it requires both Mochi's spec
and lean-zip by path. -/
package zipbench

require mochi from ".." / ".." / "spec"
require «lean-zip» from ".." / "lean-zip"

lean_lib ZipBench

lean_exe zipbench where
  root := `ZipBench.Main
