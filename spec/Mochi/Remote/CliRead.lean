import Mochi.Forge.CliLoaded
import Mochi.Remote.WireB

/-! Additive text/binary CLI endpoints. Existing JSON endpoints are unchanged.
The returned success bytes equal the existing client's JSON-to-text result. -/
namespace Mochi.Remote.CliRead
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Wire

inductive Target where
  | log (n : Nat)
  | raw (path : String)
  | change (id : Nat)
  deriving Repr, DecidableEq

def parse (h : Http.Head) : Option Target :=
  if h.method != "GET" then none else
  match splitPath ((h.target.splitOn "?").headD "") with
  | ["api", "cli", "log", n] => n.toNat?.map .log
  | ["api", "cli", "change", n] => n.toNat?.map .change
  | "api" :: "cli" :: "raw" :: p => (Http.pctDecode ("/".intercalate p)).map .raw
  | _ => none

def displayLog (s : String) : String := if s.isEmpty then "no changes\n" else s

def changeBody (a : Answer) : Option ByteArray :=
  let s := match a with | .change _ info edits => CliTyped.changeText info edits | _ => ""
  if s.isEmpty then none else some s.toUTF8

theorem changeBody_eq (a : Answer) : changeBody a =
    (let s := CliText.changeText (toJ a); if s.isEmpty then none else some s.toUTF8) := by
  cases a <;> try rfl
  rename_i i info edits
  exact congrArg (fun s : String => if s.isEmpty then none else some s.toUTF8)
    (CliTyped.changeText_eq i info edits)

def body (st : FState) : Target → Option ByteArray
  | .log n => some (displayLog (CliLoaded.logText n st)).toUTF8
  | .raw p => CliLoaded.raw st p
  | .change i => changeBody (Flat.changeFl st (CliLoaded.paths st) i)

/-- The existing CLI renderer applied to the existing typed forge answers. -/
def reference (st : FState) : Target → Option ByteArray
  | .log n => some (displayLog (String.join
      ((CliText.logLines (toJ (.changes (LogF.changesF st)))).take n))).toUTF8
  | .raw p => CliText.rawBytes (toJ (Api.answer (LogF.srcH st) (.raw p)))
  | .change i =>
    let s := CliText.changeText (toJ (Flat.changeFl st (Flat.Flat.of st) i))
    if s.isEmpty then none else some s.toUTF8

theorem body_eq (st : FState) (t : Target) : body st t = reference st t := by
  cases t with
  | log n =>
    unfold body reference
    dsimp only
    rw [CliLoaded.logText_eq, CliTyped.logText_eq]
  | raw p => exact CliLoaded.raw_eq st p
  | change i =>
    unfold body reference
    dsimp only
    rw [CliLoaded.change_eq]
    exact changeBody_eq _

/-- The live paths supplied by the loaded daemon's pinned generation. -/
def bodyPaths (st : FState) (fs : Option (List (Nat × List String))) : Target → Option ByteArray
  | .log n => some (displayLog (CliLoaded.logText n st)).toUTF8
  | .raw p => do
    let f ← (fs.bind fun xs => xs.find? (pathStr ·.2 == p)).map (·.1)
    let b ← Views.rawOf (LogF.srcH st) f
    pure b.toByteArray
  | .change i => changeBody (Flat.changeFl st
      ⟨st.storeOrder.size, st.main.size, fs, {}, []⟩ i)

theorem bodyPaths_eq (st : FState) (t : Target) :
    bodyPaths st (Repo.files (LogF.srcH st)) t = body st t := by
  cases t <;> rfl

def replyWith (get : FState → Target → Option ByteArray) (st : Except String FState) (t : Target) : ByteArray :=
  match st with
  | .error _ => responseB 503 "text/plain" "the store is not loaded\n".toUTF8
  | .ok st =>
    let needsTree := match t with | .log _ => false | _ => true
    if needsTree && (Repo.files (LogF.srcH st)).isNone then
      responseB 500 "text/plain" "main has no directory-tree flattening\n".toUTF8
    else match get st t with
      | none => responseB 404 "text/plain" "no readable file or change\n".toUTF8
      | some b => responseB 200 "application/octet-stream" b

def reply (st : Except String FState) (t : Target) : ByteArray := replyWith body st t

theorem reply_eq (st : Except String FState) (t : Target) :
    reply st t = replyWith reference st t := by
  have he : body = reference := funext fun s => funext fun q => body_eq s q
  simp only [reply, he]

def replyPaths (st : Except String FState) (t : Target)
    (fs : Option (List (Nat × List String))) : ByteArray :=
  match st with
  | .error _ => responseB 503 "text/plain" "the store is not loaded\n".toUTF8
  | .ok st =>
    let needsTree := match t with | .log _ => false | _ => true
    if needsTree && fs.isNone then
      responseB 500 "text/plain" "main has no directory-tree flattening\n".toUTF8
    else match bodyPaths st fs t with
      | none => responseB 404 "text/plain" "no readable file or change\n".toUTF8
      | some b => responseB 200 "application/octet-stream" b

theorem replyPaths_eq (st : Except String FState) (t : Target) (fs)
    (h : ∀ s, st = .ok s → fs = Repo.files (LogF.srcH s)) :
    replyPaths st t fs = reply st t := by
  cases st with
  | error e => rfl
  | ok s =>
    rw [h s rfl]
    simp only [replyPaths, reply, replyWith, bodyPaths_eq]

#guard parse ⟨"GET", "/api/cli/log/20", 0, false, none⟩ == some (.log 20)
#guard parse ⟨"GET", "/api/cli/raw/spec/a.lean", 0, false, none⟩ == some (.raw "spec/a.lean")
#guard parse ⟨"GET", "/api/cli/change/795", 0, false, none⟩ == some (.change 795)
#guard parse ⟨"GET", "/api/forge/raw/spec/a.lean", 0, false, none⟩ == none
#guard parse ⟨"POST", "/api/cli/log/20", 0, false, none⟩ == none

#print axioms body_eq
#print axioms reply_eq
#print axioms bodyPaths_eq
#print axioms replyPaths_eq
end Mochi.Remote.CliRead
