import Mochi.Impl.Agent.NextAction

/-! `mochi REPLY --json | mochi next`: the shell of `Impl/Agent/NextAction.lean`.

Reads one JSON reply on standard input and prints one JSON object. It opens no
file, takes no lock, starts no process and uses no network, and `main` runs it
before telemetry and the release check.

`Forge.Json.parse` is the proved reader, but it recurses once per character of a
string and holds the input as a character list, which a reply with long diff
lines overflows. The one below walks the bytes and recurses only on nesting depth.
It is not trusted: `parse` keeps its value only if the proved encoder prints it
back as the input (`NextAction.accept_sound`: then it is `Forge.Json.parse`'s).
So only Mochi's own encoding is read, not reformatted JSON. -/
-- Constants are built when used, not at the start of every `mochi` command.
set_option compiler.extract_closed false

namespace Mochi.Shell.NextAction
open Mochi.Forge.Json (J encS hexVal)
open Mochi.Impl.Agent.NextAction

def maxInput : Nat := 16 * 1024 * 1024
def maxDepth : Nat := 64

/-- The closing quote of the string body at `i`, and whether it has escapes. -/
partial def strEnd (b : ByteArray) (i : Nat) (esc : Bool) : Option (Nat × Bool) :=
  if i ≥ b.size then none
  else if b[i]! == 34 then some (i, esc)
  else if b[i]! == 92 then strEnd b (i + 2) true
  else if b[i]! < 32 then none
  else strEnd b (i + 1) esc

def hex4 (b : ByteArray) (i : Nat) : Option Nat :=
  [0, 1, 2, 3].foldlM (init := 0) fun n k =>
    (hexVal (Char.ofNat b[i + k]!.toNat)).map fun d => 16 * n + d

/-- The bytes `[i, stop)` of a string body with its escapes decoded. -/
partial def unescape (b : ByteArray) (i stop : Nat) (out : ByteArray) : Option ByteArray :=
  if i ≥ stop then some out
  else if b[i]! != 92 then unescape b (i + 1) stop (out.push b[i]!)
  else
    let c := b[i + 1]!
    if c == 34 || c == 92 then unescape b (i + 2) stop (out.push c)
    else if c == 117 && i + 6 ≤ stop then
      match hex4 b (i + 2) with
      | none => none
      | some n =>
        if n ≥ 32 then none  -- the encoder escapes only control characters this way
        else unescape b (i + 6) stop (out.push n.toUInt8)
    else none

/-- The string whose body starts at `i`, and the index after its closing quote. -/
def str (b : ByteArray) (i : Nat) : Option (String × Nat) :=
  match strEnd b i false with
  | none => none
  | some (e, esc) =>
    let body := if esc then unescape b i e ByteArray.empty else some (b.extract i e)
    match body.bind String.fromUTF8? with
    | some s => some (s, e + 1)
    | none => none

partial def digits (b : ByteArray) (i n : Nat) : Nat × Nat :=
  if i < b.size && 48 ≤ b[i]! && b[i]! ≤ 57 then digits b (i + 1) (10 * n + (b[i]!.toNat - 48))
  else (n, i)

def word (b : ByteArray) (i : Nat) (w : String) (v : J) : Option (J × Nat) :=
  let k := w.utf8ByteSize
  if b.extract i (i + k) == w.toUTF8 then some (v, i + k) else none

mutual
partial def value (b : ByteArray) (i depth : Nat) : Option (J × Nat) :=
  if i ≥ b.size then none
  else
    let c := b[i]!
    if c == 34 then (str b (i + 1)).map fun (s, k) => (.str s, k)
    else if c == 91 then
      let k := i + 1
      if depth == 0 || k ≥ b.size then none
      else if b[k]! == 93 then some (.arr [], k + 1)
      else elems b k (depth - 1) #[]
    else if c == 123 then
      let k := i + 1
      if depth == 0 || k ≥ b.size then none
      else if b[k]! == 125 then some (.obj [], k + 1)
      else members b k (depth - 1) #[]
    else if c == 110 then word b i "null" .null
    else if c == 116 then word b i "true" (.bool true)
    else if c == 102 then word b i "false" (.bool false)
    else if 48 ≤ c && c ≤ 57 then
      let (n, k) := digits b i 0
      some (.num n, k)
    else none

partial def elems (b : ByteArray) (i depth : Nat) (acc : Array J) : Option (J × Nat) :=
  match value b i depth with
  | none => none
  | some (v, k) =>
    if k ≥ b.size then none
    else if b[k]! == 44 then elems b (k + 1) depth (acc.push v)
    else if b[k]! == 93 then some (.arr (acc.push v).toList, k + 1)
    else none

partial def members (b : ByteArray) (i depth : Nat) (acc : Array (String × J)) : Option (J × Nat) :=
  if i ≥ b.size || b[i]! != 34 then none
  else match str b (i + 1) with
  | none => none
  | some (key, k) =>
    if k ≥ b.size || b[k]! != 58 then none
    else match value b (k + 1) depth with
    | none => none
    | some (v, k) =>
      if k ≥ b.size then none
      else if b[k]! == 44 then members b (k + 1) depth (acc.push (key, v))
      else if b[k]! == 125 then some (.obj (acc.push (key, v)).toList, k + 1)
      else none
end

/-- The input as a value and nothing after it but the newline replies end with. -/
def parse (b : ByteArray) : Option J :=
  let b := if b.size > 0 && b[b.size - 1]! == 10 then b.extract 0 (b.size - 1) else b
  match value b 0 maxDepth, String.fromUTF8? b with
  | some (j, k), some s => if k == b.size then accept j s else none
  | _, _ => none

def usage : String :=
  "usage: mochi next [--workspace WS] [--limit N] < REPLY.json  " ++
  s!"(the next commands from one land, resolve, refresh, conflicts, conflict or status reply made with --json; N ≤ {maxLimit})\n"

def parseOpts (o : Opts) : List String → Option Opts
  | [] => some o
  | "--limit" :: n :: r => match n.toNat? with
    | some k => if k ≤ maxLimit then parseOpts { o with limit := k } r else none
    | none => none
  | "--workspace" :: w :: r =>
    if Mochi.Impl.Agent.validWsName w then parseOpts { o with workspace := some w } r else none
  | _ => none

/-- Standard input, or `none` once it passes `maxInput`. -/
partial def readAll (h : IO.FS.Stream) (acc : ByteArray) : IO (Option ByteArray) := do
  if acc.size > maxInput then return none
  let c ← h.read 65536
  if c.isEmpty then return some acc
  readAll h (acc ++ c)

def fail (msg : String) : IO UInt32 := do
  (← IO.getStdout).putStrLn (encS (.obj [("ok", .bool false), ("error", .str msg), ("exit", .num 1)]) "")
  return 1

/-- `mochi next`: exits with the reply's own code, so a pipeline keeps it. -/
def main (args : List String) : IO UInt32 := do
  let some o := parseOpts {} args | (← IO.getStderr).putStr usage; return 2
  let some b ← readAll (← IO.getStdin) ByteArray.empty |
    return ← fail s!"mochi next: the reply is over {maxInput} bytes; read it directly"
  if b.isEmpty then
    return ← fail "mochi next: no reply on standard input; the command before it failed or ran without --json"
  let some j := parse b | return ← fail "mochi next: standard input is not one mochi --json reply"
  let some (r, code) := answer o j | return ← fail "mochi next: no next action is defined for this reply"
  (← IO.getStdout).putStrLn (encS r "")
  return code.toUInt32

end Mochi.Shell.NextAction
