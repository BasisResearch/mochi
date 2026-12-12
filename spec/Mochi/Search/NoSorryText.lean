import Mochi.Search.ScriptChars

/-! The lexical rule of tools/no_sorry_text.py, independently of elaboration.
The recursive reader specifies comment/string erasure. The accumulator reader
and direct token search implement it, with equality proofs below. -/
namespace Mochi.Search.TextGate
set_option maxRecDepth 10000

inductive Mode where
  | code | line | quoted | block (extra : Nat)
  deriving DecidableEq, Repr

/-- The script's code_only: delimiters/strings vanish; block interiors become
spaces except newlines; three-character character literals vanish too. -/
def erase : Mode → List Char → List Char
  | _, [] => []
  | .code, '/'::'-'::cs => erase (.block 0) cs
  | .code, '-'::'-'::cs => erase .line cs
  | .code, '"'::cs => erase .quoted cs
  | .code, '\''::_::'\''::cs => erase .code cs
  | .code, c::cs => c :: erase .code cs
  | .line, '\n'::cs => '\n' :: erase .code cs
  | .line, _::cs => erase .line cs
  | .quoted, '\\'::_::cs => erase .quoted cs
  | .quoted, '"'::cs => erase .code cs
  | .quoted, _::cs => erase .quoted cs
  | .block n, '/'::'-'::cs => erase (.block (n+1)) cs
  | .block 0, '-'::'/'::cs => erase .code cs
  | .block (n+1), '-'::'/'::cs => erase (.block n) cs
  | .block n, c::cs => (if c == '\n' then '\n' else ' ') :: erase (.block n) cs

def eraseAcc : Mode → List Char → List Char → List Char
  | _, [], acc => acc.reverse
  | .code, '/'::'-'::cs, acc => eraseAcc (.block 0) cs acc
  | .code, '-'::'-'::cs, acc => eraseAcc .line cs acc
  | .code, '"'::cs, acc => eraseAcc .quoted cs acc
  | .code, '\''::_::'\''::cs, acc => eraseAcc .code cs acc
  | .code, c::cs, acc => eraseAcc .code cs (c::acc)
  | .line, '\n'::cs, acc => eraseAcc .code cs ('\n'::acc)
  | .line, _::cs, acc => eraseAcc .line cs acc
  | .quoted, '\\'::_::cs, acc => eraseAcc .quoted cs acc
  | .quoted, '"'::cs, acc => eraseAcc .code cs acc
  | .quoted, _::cs, acc => eraseAcc .quoted cs acc
  | .block n, '/'::'-'::cs, acc => eraseAcc (.block (n+1)) cs acc
  | .block 0, '-'::'/'::cs, acc => eraseAcc .code cs acc
  | .block (n+1), '-'::'/'::cs, acc => eraseAcc (.block n) cs acc
  | .block n, c::cs, acc => eraseAcc (.block n) cs ((if c == '\n' then '\n' else ' ')::acc)

theorem eraseAcc_eq (m : Mode) (cs acc : List Char) :
    eraseAcc m cs acc = acc.reverse ++ erase m cs := by
  fun_induction eraseAcc m cs acc <;>
    simp_all [eraseAcc,erase,List.reverse_cons,List.append_assoc]

def codeOnly (s : String) : List Char := eraseAcc .code s.toList []

theorem codeOnly_eq (s : String) : codeOnly s = erase .code s.toList := by
  simp only [codeOnly,eraseAcc_eq,List.reverse_nil,List.nil_append]

inductive Keyword where
  | sorryK | admitK | nativeK
  deriving DecidableEq, Repr

def keyword : List Char → Option (Keyword × List Char)
  | 's'::'o'::'r'::'r'::'y'::cs => some (.sorryK,cs)
  | 'a'::'d'::'m'::'i'::'t'::cs => some (.admitK,cs)
  | 'n'::'a'::'t'::'i'::'v'::'e'::'_'::'d'::'e'::'c'::'i'::'d'::'e'::cs => some (.nativeK,cs)
  | _ => none

def leftOK (prev : Option Char) : Bool :=
  prev.all fun c => c != '.' && c != '\'' && !word c

def rightOK (cs : List Char) : Bool :=
  cs.head?.all fun c => c != '\'' && !word c

/-- TOK's negative lookbehind/lookahead, including the asymmetric dot rule. -/
def tokenAt (prev : Option Char) (cs : List Char) : Option Keyword :=
  (keyword cs).bind fun (k,rest) => if leftOK prev && rightOK rest then some k else none

/-- All possible starting positions of the regex, in source order. -/
def positions : Option Char → List Char → List (Option Char × List Char)
  | _, [] => []
  | prev, cs@(c::rest) => (prev,cs) :: positions (some c) rest

def regex (cs : List Char) : Option Keyword :=
  (positions none cs).findSome? fun (prev,rest) => tokenAt prev rest

def firstToken : Option Char → List Char → Option Keyword
  | _, [] => none
  | prev, cs@(c::rest) => match tokenAt prev cs with
    | some k => some k
    | none => firstToken (some c) rest

theorem firstToken_eq (prev : Option Char) (cs : List Char) :
    firstToken prev cs = (positions prev cs).findSome? (fun p => tokenAt p.1 p.2) := by
  induction cs generalizing prev with
  | nil => rfl
  | cons c cs ih =>
    simp only [firstToken,positions,List.findSome?_cons]
    cases h : tokenAt prev (c::cs) <;> simp only [h,ih]

/-- The script permits admit as an identifier; it flags that match only when
its entire stripped line is whitespace, admit, whitespace. -/
def onlyAdmit (cs : List Char) : Bool :=
  match cs.dropWhile space with
  | 'a'::'d'::'m'::'i'::'t'::rest => rest.all space
  | _ => false

def badMatch (line : List Char) : Option Keyword → Bool
  | none => false
  | some .admitK => onlyAdmit line
  | some _ => true

def badLine (line : List Char) : Bool := badMatch line (firstToken none line)

def scriptLine (line : List Char) : Bool := badMatch line (regex line)

theorem badLine_eq (line : List Char) : badLine line = scriptLine line := by
  simp only [badLine,scriptLine,regex,firstToken_eq]

/-- code_only, split by newline, TOK.search, then the script's admit filter. -/
def scriptRule (s : String) : Bool :=
  ((erase .code s.toList).splitOn '\n').any scriptLine

def check (s : String) : Bool := (codeOnly s |>.splitOn '\n').any badLine

theorem check_eq_scriptRule (s : String) : check s = scriptRule s := by
  have h : badLine = scriptLine := funext badLine_eq
  simp only [check,codeOnly_eq,h,scriptRule]

theorem check_iff (s : String) : check s = true ↔
    ∃ line ∈ (erase .code s.toList).splitOn '\n', scriptLine line = true := by
  rw [check_eq_scriptRule]
  exact List.any_eq_true

/-- Python's text-mode read uses universal newlines before code_only. -/
def newlines : List Char → List Char
  | '\r'::'\n'::cs => '\n' :: newlines cs
  | '\r'::cs => '\n' :: newlines cs
  | c::cs => c :: newlines cs
  | [] => []

def newlinesAcc : List Char → List Char → List Char
  | '\r'::'\n'::cs, acc => newlinesAcc cs ('\n'::acc)
  | '\r'::cs, acc => newlinesAcc cs ('\n'::acc)
  | c::cs, acc => newlinesAcc cs (c::acc)
  | [], acc => acc.reverse

theorem newlinesAcc_eq (cs acc : List Char) :
    newlinesAcc cs acc = acc.reverse ++ newlines cs := by
  fun_induction newlinesAcc cs acc <;>
    simp_all [newlinesAcc,newlines,List.reverse_cons,List.append_assoc]

def fileCheck (s : String) : Bool := check (String.ofList (newlinesAcc s.toList []))

def scriptFileRule (s : String) : Bool := scriptRule (String.ofList (newlines s.toList))

theorem fileCheck_eq_scriptFileRule (s : String) : fileCheck s = scriptFileRule s := by
  simp only [fileCheck,newlinesAcc_eq,List.reverse_nil,List.nil_append,check_eq_scriptRule,scriptFileRule]

example : fileCheck "-- comment\rsorry" = true := by decide

example : check "theorem t : True := by\n  trivial\n  all_goals sorry\n" = true := by decide
example : check "-- sorry\n/- admit /- native_decide -/ -/\ndef s := \"sorry\"\n" = false := by decide
example : check "A.sorry sorry' sorryAx" = false := by decide
example : check "  admit  " = true := by decide
example : check "def admit (x : Nat) := x" = false := by decide
example : check "all_goals native_decide" = true := by decide
end Mochi.Search.TextGate
