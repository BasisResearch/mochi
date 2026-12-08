import Lean
/-!
# W4: where each theorem's proof is, from Lean's own parser

  lake env lean --run SorryOut.lean FILE.lean   (from the Lake package's root)

Elaborates FILE (so that the notation it and its imports define parses) and prints one JSON line
per `theorem` or `lemma` command: its full name, and the byte range of its `declVal` (the
`:= proof`, `| eqns` or `where` part). Everything before `val_start` is the statement and stays
byte-identical when `sorry_out.py` replaces the range with `:= by sorry`.
-/
open Lean Elab Frontend

/-- The `declVal` of a theorem/lemma command, if it is one: the child of the declaration's
theorem/lemma group whose kind is one of the three `declVal` forms. -/
partial def theoremVal (cmd : Syntax) : Option (Syntax × Syntax) := Id.run do
  let isVal (s : Syntax) := s.getKind == ``Lean.Parser.Command.declValSimple ||
    s.getKind == ``Lean.Parser.Command.declValEqns || s.getKind == ``Lean.Parser.Command.whereStructInst
  -- `theorem`: declaration [mods, theorem ["theorem", declId, declSig, declVal]]
  -- `lemma` (Mathlib): lemma [mods, group ["lemma", declId, declSig, declVal]]
  let groups : Array Syntax :=
    if cmd.getKind == ``Lean.Parser.Command.declaration then #[cmd[1]] else
    if cmd.getKind.toString.endsWith "lemma" then #[cmd[1]] else #[]
  for g in groups do
    let kw := g[0]
    let isThm := (kw.isAtom && (kw.getAtomVal == "theorem" || kw.getAtomVal == "lemma"))
    if isThm then
      let id := g[1]
      for i in [0:g.getNumArgs] do
        if isVal g[i] then return some (id, g[i])
  return none

unsafe def main (args : List String) : IO UInt32 := do
  let file := args.head!
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx
  let opts := Options.empty.setBool `Elab.async false
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages opts)
  let env := s.commandState.env
  -- full names by the position of their declId (the declaration's selection range)
  let mut byPos : Std.HashMap Nat Name := {}
  for (n, _) in env.constants.map₂.toList do
    if let some r := declRangeExt.find? (level := .private) env n then
      let p := inputCtx.fileMap.ofPosition r.selectionRange.pos
      byPos := byPos.insert p.byteIdx n
  let mut bad := 0
  for cmd in s.commands do
    if let some (id, val) := theoremVal cmd then
      let (some vs, some ve, some ip) := (val.getPos?, val.getTailPos?, id.getPos?) | continue
      let name := (byPos.get? ip.byteIdx).map toString |>.getD ""
      if name == "" then bad := bad + 1
      let cs := (cmd.getPos?.getD 0).byteIdx
      let line := (inputCtx.fileMap.toPosition vs).line
      let eline := (inputCtx.fileMap.toPosition ve).line
      IO.println (Json.compress (Json.mkObj [("name", name), ("file", file), ("cmd_start", cs),
        ("val_start", vs.byteIdx), ("val_end", ve.byteIdx), ("line", line), ("end_line", eline)]))
  for m in s.commandState.messages.toList do
    if m.severity == .error then
      IO.eprintln s!"error: {← m.toString}"
      bad := bad + 1
  return if bad == 0 then 0 else 1
