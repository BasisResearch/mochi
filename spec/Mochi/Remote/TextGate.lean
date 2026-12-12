import Mochi.Remote.ReqDecB
import Mochi.Remote.Server
import Mochi.Search.NoSorryText

/-! Admission before either landing or resolving. The check does not depend
on elaborated facts, policy labels, or a proof being executed. -/
namespace Mochi.Remote.TextGate
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent

inductive Reason where
  | forbidden | invalidUTF8
  deriving DecidableEq, Repr

structure Finding where
  path : List String
  reason : Reason
  deriving DecidableEq, Repr

def leanPath (p : List String) : Bool :=
  p.getLast?.any (·.endsWith ".lean") &&
    !(p.any fun c => [".lake", ".mochi", "lake-packages"].contains c)

def fileFinding (p : List String) (b : ByteArray) : Option Finding :=
  if leanPath p then
    match String.fromUTF8? b with
    | none => some ⟨p,.invalidUTF8⟩
    | some s => if Mochi.Search.TextGate.fileCheck s then some ⟨p,.forbidden⟩ else none
  else none

theorem fileFinding_utf8 (p : List String) (b : ByteArray) (s : String)
    (h : String.fromUTF8? b = some s) :
    fileFinding p b = if leanPath p && Mochi.Search.TextGate.scriptFileRule s then
      some ⟨p,.forbidden⟩ else none := by
  simp only [fileFinding,h,Mochi.Search.TextGate.fileCheck_eq_scriptFileRule]
  cases leanPath p <;> rfl

def filesFindingB (fs : List (List String × ByteArray)) : Option Finding :=
  fs.findSome? fun (p,b) => fileFinding p b

def filesFinding (fs : List (List String × Bytes)) : Option Finding :=
  fs.findSome? fun (p,b) => fileFinding p b.toByteArray

theorem bl_toByteArray (b : ByteArray) : (bl b).toByteArray = b := by
  simpa only [bl,← BA.toList_eq] using BA.toByteArray_toList b

theorem filesFindingB_eq (fs : List (List String × ByteArray)) :
    filesFinding (fs.map fun f => (f.1,bl f.2)) = filesFindingB fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨p,b⟩
    simp only [filesFinding,filesFindingB,List.map_cons,List.findSome?_cons,bl_toByteArray] at *
    rw [ih]

def checked : ACmd → Bool
  | .land .. | .resolve .. => true
  | _ => false

def finding : Req → Option Finding
  | .agent cmd inp => if checked cmd then filesFinding inp.files else none
  | _ => none

def findingB : ReqB → Option Finding
  | .agent cmd inp => if checked cmd then filesFindingB inp.files else none
  | .other r => finding r

theorem findingB_eq (r : ReqB) : findingB r = finding r.toReq := by
  cases r with
  | other r => rfl
  | agent cmd inp => simp only [findingB,finding,ReqB.toReq,InputB.toInput,filesFindingB_eq]

def message (v : Finding) : String :=
  "refused: Lean text gate: " ++ pathStr v.path ++
    match v.reason with
    | .forbidden => " contains a token forbidden by tools/no_sorry_text.py (sorry/admit/native_decide)\n"
    | .invalidUTF8 => " is not valid UTF-8 Lean source\n"

def refusal (r : Req) : Option Resp := (finding r).map fun v => .fail (message v)

def refusalB (r : ReqB) : Option Resp := (findingB r).map fun v => .fail (message v)

theorem refusalB_eq (r : ReqB) : refusalB r = refusal r.toReq := by
  simp only [refusalB,refusal,findingB_eq]

/-- A rejected request has no batch and no server actions. -/
def guard (r : Req) (p : Plan) : Plan :=
  match refusal r with
  | none => p
  | some reply => ⟨none,[],reply⟩

theorem guard_clean (r : Req) (p : Plan) (h : refusal r = none) : guard r p = p := by
  simp only [guard,h]

theorem guard_rejected (r : Req) (p : Plan) (reply : Resp) (h : refusal r = some reply) :
    (guard r p).batch = none ∧ (guard r p).server = [] ∧ (guard r p).reply = reply := by
  simp only [guard,h,and_self]
end Mochi.Remote.TextGate
