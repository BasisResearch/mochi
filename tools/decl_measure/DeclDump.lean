import Mochi.Search.Lean

/-- Print `Search.fileDecls` for each file named on the command line, one
declaration per line, as `name<TAB>kind<TAB>line<TAB>nids`. The reference the
Python port in tools/decl_measure is tested against. -/
def main (args : List String) : IO UInt32 := do
  for f in args do
    let raw ← IO.FS.readBinFile f
    let bytes := raw.toList
    -- split on '\n' exactly as the Python port does
    let lines := bytes.splitOn 10
    let numbered := (List.range lines.length).zip lines
    let ds := Mochi.Search.fileDecls [f] numbered
    for d in ds do
      IO.println s!"{f}\t{".".intercalate d.name}\t{d.kind}\t{d.line}\t{d.ids.length}"
  return 0
