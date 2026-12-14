import Mochi.Hot.ResolveH
import Mochi.Remote.RepairGate
import Mochi.Impl.Agent.RunAU
import Mochi.Impl.Agent.RunAT

/-! A resolution is a transaction: inspect the existing planner's result before
sending its batch to the WAL. The old planner and all its statements stay intact.
Successful results and batchless errors/retries are byte-for-byte unchanged. -/
namespace Mochi.Remote.ResolveAtomic
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Forge.Json

def exitCode (acts : List Action) : Option Nat :=
  (acts.reverse.findSome? fun a => match a with | .exit n => some n | _ => none)

def failed (p : Plan) : Bool :=
  match p.reply with
  | .acts acts => match exitCode acts with | some n => n != exitOk | none => false
  | _ => false

def message (ws : String) : String :=
  "resolve refused: the proposed change would leave conflicts or flags open; no change landed. " ++
  s!"Run mochi refresh {ws}, inspect the conflict sides in {wsDir ws}/.mochi/conflicts/, " ++
  "write the intended resolution, run the tests, then resolve the appropriate file and landing IDs.\n"

def refusal (j : Bool) (ws : String) (code : Nat) : Plan :=
  ⟨none, [], .acts
    [(if j then outJ (.obj [("ok", .bool false), ("error", .str (message ws)),
       ("committed", .bool false), ("exit", .num code)]) else .err (message ws)),
     .exit code]⟩

def guard (cmd : ACmd) (p : Plan) : Plan :=
  match cmd, p.batch with
  | .resolve _ ws _ _ j, some _ =>
    if failed p then
      refusal j ws ((match p.reply with | .acts a => exitCode a | _ => none).getD exitUnresolved)
    else p
  | _, _ => p

def guardB (req : ReqB) (p : Plan) : Plan :=
  match req with
  | .agent cmd _ => guard cmd p
  | .other (.agent cmd _) => guard cmd p
  | _ => p

/-- Local shell make-function, before its existing store protocol sees a batch. -/
def make (cmd : ACmd) (inp : Input) (o l : Bytes) : Option Crash.Batch × List Action :=
  let (b, acts) := Crash.batchOf (runARWU cmd inp o l)
  let p := guard cmd ⟨b, [], .acts acts⟩
  (p.batch, match p.reply with | .acts a => a | .fail e => [.err e, .exit exitFailed] | _ => [])

/-- Keep the local byte-array store reader; only the policy's result is added. -/
def makeA (cmd : ACmd) (inp : Input) (ob lb : ByteArray) : Option Crash.Batch × List Action :=
  let (b, acts) := Crash.batchOf (runARWUA cmd inp ob lb)
  let p := guard cmd ⟨b, [], .acts acts⟩
  (p.batch, match p.reply with | .acts a => a | .fail e => [.err e, .exit exitFailed] | _ => [])

theorem makeA_eq (cmd : ACmd) (inp : Input) (ob lb : ByteArray) :
    makeA cmd inp ob lb = make cmd inp ob.toList lb.toList := by
  simp only [makeA, make, runARWUA_eq]

theorem guard_success (cmd : ACmd) (p : Plan) (h : failed p = false) :
    guard cmd p = p := by
  cases cmd <;> cases hp : p.batch <;> simp [guard, hp, h]

theorem guard_no_batch (cmd : ACmd) (p : Plan) (h : p.batch = none) :
    guard cmd p = p := by cases cmd <;> simp [guard, h]

theorem guard_other (cmd : ACmd) (p : Plan)
    (h : ∀ ids ws it rd j, cmd ≠ .resolve ids ws it rd j) : guard cmd p = p := by
  cases cmd <;> try rfl
  exact False.elim (h _ _ _ _ _ rfl)

/-- An unsuccessful newly planned resolve cannot alter the store, events,
workspace files, read marks, or the workspace's base. Its reply only reports
the refusal and its existing nonzero exit status. -/
theorem failed_no_effects (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (p : Plan) (b : Crash.Batch)
    (hb : p.batch = some b) (hf : failed p = true) :
    (guard (.resolve ids ws it rd j) p).batch = none ∧
    (guard (.resolve ids ws it rd j) p).server = [] ∧
    ∃ code, (guard (.resolve ids ws it rd j) p).reply =
      .acts [(if j then outJ (.obj [("ok", .bool false), ("error", .str (message ws)),
        ("committed", .bool false), ("exit", .num code)]) else .err (message ws)), .exit code] := by
  simp only [guard, hb, hf, ↓reduceIte]
  exact ⟨rfl, rfl, _, rfl⟩

/-- An admitted new resolve has exactly the original complete plan and has
no failing exit. No invariant about the store or the reply is assumed. -/
theorem accepted (ids : List String) (ws it : String) (rd : List (List String))
    (j : Bool) (p : Plan) (b : Crash.Batch)
    (h : (guard (.resolve ids ws it rd j) p).batch = some b) :
    guard (.resolve ids ws it rd j) p = p ∧ failed p = false := by
  cases hb : p.batch with
  | none => simp [guard, hb] at h
  | some b0 =>
    cases hf : failed p
    · exact ⟨guard_success _ p hf, rfl⟩
    · simp [guard, hb, hf, refusal] at h

theorem make_success (cmd : ACmd) (inp : Input) (o l : Bytes)
    (h : failed ⟨(Crash.batchOf (runARWU cmd inp o l)).1, [],
      .acts (Crash.batchOf (runARWU cmd inp o l)).2⟩ = false) :
    make cmd inp o l = Crash.batchOf (runARWU cmd inp o l) := by
  generalize he : Crash.batchOf (runARWU cmd inp o l) = res at *
  obtain ⟨b, acts⟩ := res
  simp only [make, he]
  rw [guard_success _ _ h]

/-- The unchanged reference callback returns success exactly when none of
the named items in its post-state is open. -/
theorem reference_success (now : Nat) (ws : String) (ids : List String)
    (its : List Item) (c : Change R) :
    (resolveExtraOf now ws ids (.ok its) c).2.2 = exitOk ↔
      ∀ id ∈ ids, ∀ item ∈ its, item.id = id → item.isOpen = false := by
  have he : (ids.filter (fun id => its.any fun it => it.id == id && it.isOpen)).isEmpty = true ↔
      ∀ id ∈ ids, ∀ item ∈ its, item.id = id → item.isOpen = false := by
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff]
    constructor
    · intro h id hid item hi eq
      cases ho : item.isOpen
      · rfl
      · apply False.elim
        apply h id hid
        exact List.any_eq_true.2 ⟨item, hi, by simp [eq, ho]⟩
    · intro h id hid ha
      obtain ⟨item, hi, ha⟩ := List.any_eq_true.1 ha
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      have hf := h id hid item hi ha.1
      rw [hf] at ha
      cases ha.2
  rw [← he]
  simp only [resolveExtraOf]
  split <;> simp_all [exitOk, exitUnresolved]
  assumption

#print axioms failed_no_effects
#print axioms accepted
#print axioms make_success
#print axioms reference_success
#print axioms makeA_eq
end Mochi.Remote.ResolveAtomic
