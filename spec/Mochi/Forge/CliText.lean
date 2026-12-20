import Mochi.Forge.Json

/-!
# The client's text for the forge's reads (C31-G6, C27-T-D1)

`mochi log`, `history` and `blame` print the forge's JSON answers as text with
these functions (a copy of `ForgeCli` in `Main.lean`, kept identical; the local
reader's tables are rendered with them, so `mread` prints the same bytes).
-/

namespace Mochi.Forge.CliText

open Mochi.Forge.Json

def field (j : J) (k : String) : Option J := match j with
  | .obj kvs => (kvs.find? (·.1 == k)).map (·.2) | _ => none
def str (j : J) (k : String) : String := match field j k with | some (.str s) => s | some (.num n) => toString n | _ => ""
def arr (j : J) (k : String) : List J := match field j k with | some (.arr xs) => xs | _ => []
def who (a : String) : String := ((a.splitOn " <").headD a).trimAscii.toString
def pad (n : Nat) (s : String) : String := s ++ String.mk (List.replicate (n - s.length) ' ')
def lpad (n : Nat) (s : String) : String := String.mk (List.replicate (n - s.length) ' ') ++ s
def changeLine (c : J) : String :=
  let i := (str c "intent").replace "\n" " "
  s!"{lpad 5 (str c "id")} {pad 14 (who (str c "agent"))} {if i.length > 160 then (i.take 157).toString ++ "..." else i}"
def blameText (j : J) : String := String.join <| (arr j "hunks").flatMap fun h =>
  (arr h "lines").map fun l => s!"{lpad 5 (str h "change")} {pad 14 (who (str h "agent"))} | {str l "text"}\n"

/-- `mochi log`'s lines, newest first (all of them; `-n N` prints the first N). -/
def logLines (j : J) : List String :=
  (((arr j "changes").filter fun c =>
    (match field c "landed" with | some (.bool false) => false | _ => true)).reverse).map (changeLine · ++ "\n")

/-- `mochi history PATH`'s text. -/
def historyText (j : J) : String := String.join (((arr j "changes").reverse).map (changeLine · ++ "\n"))

/-- A path's parts as the forge writes them (`strsJ`). -/
def strs (j : J) : List String := match j with
  | .arr xs => xs.map fun x => match x with | .str s => s | _ => ""
  | _ => []

/-- `mochi show N`'s text: the change's log line, then each edit: `--- PATH`
(the file's path on main; `(tree)` or `(KEY)` when it is not a live file), its
deleted lines with `-` and its inserted lines with `+`. Empty when there is no
such change. -/
def changeText (j : J) : String :=
  match field j "info" with
  | some info@(.obj _) =>
    changeLine info ++ "\n" ++ String.join ((arr j "edits").map fun e =>
      let lab := match field e "path" with
        | some p@(.arr _) => "/".intercalate (strs p)
        | _ => match field e "tree" with
          | some (.bool true) => "(tree)"
          | _ => "(" ++ "/".intercalate (strs ((field e "key").getD (.arr []))) ++ ")"
      s!"--- {lab}\n" ++ String.join ((arr e "ops").map fun o => str o "text" ++ "\n") ++
        String.join ((arr e "del").map fun l => "-" ++ str l "text" ++ "\n") ++
        String.join ((arr e "ins").map fun l => "+" ++ str l "text" ++ "\n"))
  | _ => ""

/-- A `show` argument: a change number, or a path (`./N` for a file named by digits). -/
def showArg (x : String) : Sum Nat String :=
  if x.startsWith "./" then .inr (x.drop 2).toString
  else match x.toNat? with
    | some n => if x.all Char.isDigit then .inl n else .inr x
    | none => .inr x

/-- The bytes of a `raw` answer (`none`: no bytes, the file is conflicted). -/
def rawBytes (j : J) : Option ByteArray := match field j "raw" with
  | some (.arr xs) => some ⟨(xs.map fun x => match x with | .num n => n.toUInt8 | _ => 0).toArray⟩
  | _ => none

end Mochi.Forge.CliText
