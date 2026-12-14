import Mochi.Remote.ResolveAtomic
import Mochi.Foot.StoreRd

/-! A resolver must have seen the landed writers of every file it explicitly
decides. Otherwise even a clean predicted merge can silently select an unseen
version (for example deleting the only version its old base knew). -/
namespace Mochi.Remote.ResolveSeen
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot Mochi.Forge.Json

def fileId (id : String) : Option Nat :=
  if id.startsWith "F" then (id.drop 1).toString.toNat? else none

def sees (R : Rd) (tip m : Nat) : Bool :=
  tip == m || ((R.anc tip).getD {}).contains m

def contains (R : Rd) : Base → Nat → Bool
  | .change n, m => sees R n m
  | .head fr, m => fr.any (fun n => sees R n m)

def covered (R : Rd) (base : Base) (ids : List String) : Bool :=
  let landed := Std.HashSet.ofList R.main.toList
  ids.all fun id => match fileId id with
    | none => true
    | some f => (R.writers (fileKey f)).all fun i => !landed.contains i || contains R base i

theorem covered_iff (R : Rd) (base : Base) (ids : List String) :
    covered R base ids = true ↔
      ∀ id ∈ ids, ∀ f, fileId id = some f → ∀ i ∈ R.writers (fileKey f),
        i ∈ R.main.toList → contains R base i = true := by
  simp only [covered, List.all_eq_true, Std.HashSet.contains_ofList]
  constructor
  · intro h id hid f hf i hi hm
    have q := h id hid
    rw [hf] at q
    have qi := List.all_eq_true.1 q i hi
    simpa [hm] using qi
  · intro h id hid
    cases hf : fileId id with
    | none => rfl
    | some f =>
      apply List.all_eq_true.2
      intro i hi
      by_cases hm : i ∈ R.main.toList
      · simp [hm, h id hid f hf i hi hm]
      · simp [hm]

theorem covered_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (base : Base) (ids : List String) :
    covered R base ids = covered (Rd.ofState st) base ids := by
  have hc : contains R = contains (Rd.ofState st) := by
    funext b i
    cases b <;> simp [contains, sees, hR.anc, Rd.ofState]
  simp only [covered, hR.main, hR.writers, hc, Rd.ofState]

/-- Also protect edited file keys when a caller omits their F IDs. Decode only
the new batch's compact objects, never old store bodies. -/
def targets (ids : List String) (batch : Crash.Batch) : List String :=
  ids ++ batch.objs.flatMap fun bytes => match cobjC.decode bytes with
    | none => []
    | some o => o.edits.filterMap fun ed => (keyInode ed.key).map fun f => s!"F{f}"

theorem targets_named (ids : List String) (batch : Crash.Batch) (id : String) (h : id ∈ ids) :
    id ∈ targets ids batch := by simp [targets, h]

theorem targets_written (ids : List String) (batch : Crash.Batch) (bytes : Bytes)
    (o : CObj) (ed : CEdit) (f : Nat) (hb : bytes ∈ batch.objs)
    (ho : cobjC.decode bytes = some o) (he : ed ∈ o.edits) (hf : keyInode ed.key = some f) :
    s!"F{f}" ∈ targets ids batch := by
  apply List.mem_append_right
  apply List.mem_flatMap.2
  refine ⟨bytes, hb, ?_⟩
  rw [ho]
  exact List.mem_filterMap.2 ⟨ed, he, by simp [hf]⟩

/-- Repeated line edits need only one context check per file ID. -/
def coveredUnique (R : Rd) (base : Base) (ids : List String) : Bool :=
  covered R base (Agent.dedupH ids)

@[simp] theorem coveredUnique_eq (R : Rd) (base : Base) (ids : List String) :
    coveredUnique R base ids = covered R base ids := by
  apply Bool.eq_iff_iff.2
  simp [coveredUnique, covered_iff, Agent.dedupH_eq]

/-- One metadata index shared by every file check in this request. -/
def loadedReads (st : FState) : Rd :=
  let writers := writersIx st
  { Rd.ofState st with writers := fun p => writers.getD p [] }

@[simp] theorem loadedReads_eq (st : FState) : loadedReads st = Rd.ofState st := rfl

def message (ws : String) : String :=
  "resolve refused: this workspace has not seen every landed version of the named files; no change landed. " ++
  s!"Run mochi refresh {ws}, inspect {wsDir ws}/.mochi/conflicts/, write the intended result, " ++
  "run the tests, then resolve the appropriate file and landing IDs.\n"

def refusal (j : Bool) (ws : String) : Plan :=
  ⟨none, [], .acts
    [(if j then outJ (.obj [("ok", .bool false), ("error", .str (message ws)),
       ("committed", .bool false), ("exit", .num exitUnresolved)]) else .err (message ws)),
     .exit exitUnresolved]⟩

def guard (cmd : ACmd) (base : Bytes) (R : Rd) (p : Plan) : Plan :=
  match cmd, p.batch with
  | .resolve ids ws _ _ j, some batch =>
    match Base.parse base with
    | some b => if coveredUnique R b (targets ids batch) then p else refusal j ws
    | none => refusal j ws
  | _, _ => p

def loadedCmd (cmd : ACmd) (base : Bytes) (state : Thunk (Except String FState)) (p : Plan) : Plan :=
  match cmd, p.batch with
  | .resolve _ ws _ _ j, some _ =>
    match state.get with
    | .ok st => guard cmd base (loadedReads st) p
    | .error _ => refusal j ws
  | _, _ => p

def loaded (req : ReqB) (state : Thunk (Except String FState)) (p : Plan) : Plan :=
  match req with
  | .agent cmd inp => loadedCmd cmd (bl inp.base) state p
  | _ => p

def reads (req : ReqB) (state : Except String StoreRd) (p : Plan) : Plan :=
  match req, p.batch with
  | .agent cmd inp, some _ =>
    match cmd with
    | .resolve _ ws _ _ j =>
      match state with
      | .ok D => guard cmd (bl inp.base) D.reads p
      | .error _ => refusal j ws
    | _ => p
  | _, _ => p

theorem guard_eq_old (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (base : Bytes) (R : Rd) (p : Plan) (b : Base)
    (hp : Base.parse base = some b)
    (hc : ∀ batch, p.batch = some batch → covered R b (targets ids batch) = true) :
    guard (.resolve ids ws it rd j) base R p = p := by
  cases hb : p.batch with
  | none => simp [guard, hb]
  | some batch => simp [guard, hb, hp, hc batch hb]

theorem guard_no_batch (cmd : ACmd) (base : Bytes) (R : Rd) (p : Plan) (hb : p.batch = none) :
    guard cmd base R p = p := by cases cmd <;> simp [guard, hb]

theorem guard_agrees {R : Rd} {st : FState} (hR : R.Agrees st)
    (cmd : ACmd) (base : Bytes) (p : Plan) :
    guard cmd base R p = guard cmd base (Rd.ofState st) p := by
  cases cmd <;> cases hb : p.batch <;> simp only [guard, coveredUnique_eq, covered_eq hR]

theorem reads_eq_loaded {D : StoreRd} {st : FState} (hD : D.Agrees st)
    (req : ReqB) (p : Plan) :
    reads req (.ok D) p = loaded req (Thunk.pure (.ok st)) p := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases hp : p.batch <;> cases cmd <;>
      simp [reads, loaded, loadedCmd, hp, Thunk.get, Thunk.pure, guard_agrees hD.reads]

theorem accepted (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (base : Bytes) (R : Rd) (p : Plan) (batch : Crash.Batch)
    (h : (guard (.resolve ids ws it rd j) base R p).batch = some batch) :
    ∃ b, Base.parse base = some b ∧ covered R b (targets ids batch) = true ∧
      guard (.resolve ids ws it rd j) base R p = p := by
  cases hb : p.batch with
  | none => simp [guard, hb] at h
  | some b0 =>
    cases hp : Base.parse base with
    | none => simp [guard, hb, hp, refusal] at h
    | some b =>
      cases hc : covered R b (targets ids b0)
      · simp [guard, hb, hp, hc, refusal] at h
      · have eq : guard (.resolve ids ws it rd j) base R p = p := by
          simp [guard, hb, hp, hc]
        rw [eq, hb] at h
        cases h
        exact ⟨b, rfl, hc, eq⟩

theorem rejects_no_effects (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (base : Bytes) (R : Rd) (p : Plan) (batch : Crash.Batch) (b : Base)
    (hb : p.batch = some batch) (hp : Base.parse base = some b) (hc : covered R b (targets ids batch) = false) :
    guard (.resolve ids ws it rd j) base R p = refusal j ws := by
  simp [guard, hb, hp, hc]

#print axioms coveredUnique_eq
#print axioms loadedReads_eq
#print axioms targets_named
#print axioms targets_written
#print axioms guard_agrees
#print axioms reads_eq_loaded
#print axioms covered_iff
#print axioms covered_eq
#print axioms accepted
#print axioms rejects_no_effects
end Mochi.Remote.ResolveSeen
