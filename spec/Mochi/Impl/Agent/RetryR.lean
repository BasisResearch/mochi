import Mochi.Remote.Idem
import Mochi.Remote.WsNewB
import Mochi.Hot.MergeOn

/-!
# C15c-R2: a retried landing reports what the landing reported

A `land` or `resolve` whose reply was lost is sent again; the server recognises
it (`priorLanding`) and answers from the store as it was just after that landing
(`retryActs`, C18), writing nothing. That answer was given no extra: so the
typed field report (`field_conflicts`, `field_merged`, `field_unparsed`) and
`build_reads` of the first reply were missing from it, and a field conflict could
go unreported (W3).

`retryFix` answers a retry with the first reply's extra: the field status and the
build-graph reads on the state just before the landing (`statePre`: the log before
the landing's submit record, which the same batch wrote). Off a retry it is
`none` and the plan is the one before. Proved: a retry still writes nothing
(`retryFix_neutral`), and the plan it replaces had no batch either
(`runAOnF_retry`), so the store's history is the same (`runAR_batch`).

`refreshSides`: `refresh` of a workspace with no edits onto a conflicted head
now writes every side of each conflicted file under `.mochi/conflicts/`, as a
checkout does (`fileActs`); client writes only (`refreshSides_batch`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json Mochi.Remote

/-- The state just before the landing of `cid`: the store with the log up to the
record before its `land` record (the landing's `submit`, in the same batch). -/
def statePre (o l : Bytes) (cid : ChangeId) : Option FState :=
  let recs := readLog l
  match recs.findIdx? (· == (Record.codec Codec.bytes).enc (.land cid)) with
  | some (i + 1) => (FState.load o (frames (recs.take i))).toOption
  | _ => none

/-- The extra a landing's first reply had (`runAOn`: `withBuildReads` of
`withFields`), on the state just before it; `extra` alone if that state does not load. -/
def retryFields (inp : Input) (json : Bool) (o l : Bytes) (b : Base) (c : ChangeId) (rd : List (List String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat :=
  match statePre o l c with
  | none => extra
  | some st0 =>
    let on := (baseOn st0 b).1
    let rd := rd ++ parseReads inp.reads
    let gr := buildReads inp st0 on rd
    let fs := fieldStatus st0 on inp.files
    withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 extra)

/-- A retried `land` or `resolve`, answered with its first reply's extra; `none` if
the command is not a retry. The store files are read only for a retry. -/
def retryFix (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : Option (List Action) :=
  let json := cmd.json
  match cmd with
  | .land ws ag it rd _ =>
    let dir := wsDir ws
    if (splitPath dir).contains ".mochi" then none else
    match Base.parse inp.base with
    | none => none
    | some b =>
      (priorLanding st (ag.getD (wsId ws)) it b inp.files).map fun c =>
        retryActs inp json (wsId ws) dir o.get l.get b c
          (retryFields inp json o.get l.get b c rd fun _ _ _ _ => ([], [], exitOk))
  | .resolve ids ws it rd _ =>
    let dir := wsDir ws
    if (splitPath dir).contains ".mochi" then none else
    match Base.parse inp.base with
    | none => none
    | some b =>
      let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
      (priorLanding st (wsId ws) rit b inp.files).map fun c =>
        retryActs inp json (wsId ws) dir o.get l.get b c
          (retryFields inp json o.get l.get b c rd (resolveExtra inp.now (wsId ws) ids))
  | _ => none

theorem retryFields_all (inp : Input) (json : Bool) (o l : Bytes) (b : Base) (c : ChangeId)
    (rd : List (List String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (h : ∀ st S c r, (extra st S c r).1.all neutralB = true) :
    ∀ st S c' r, (retryFields inp json o l b c rd extra st S c' r).1.all neutralB = true := by
  unfold retryFields
  cases statePre o l c with
  | none => exact h
  | some st0 =>
    exact withBuildReads_all _ _ _ (withFields_all _ _ _ _ _ _ h)

/-- **A retry's answer writes nothing.** -/
theorem retryFix_neutral {cmd : ACmd} {inp : Input} {o l : Thunk Bytes} {st : FState} {acts : List Action}
    (h : retryFix cmd inp o l st = some acts) : acts.all neutralB = true := by
  cases cmd with
  | land ws ag it rd j =>
    simp only [retryFix] at h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact retryActs_all _ _ _ _ _ _ _ _ _ (retryFields_all _ _ _ _ _ _ _ _ (fun _ _ _ _ => rfl))
  | resolve ids ws it rd j =>
    simp only [retryFix] at h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact retryActs_all _ _ _ _ _ _ _ _ _ (retryFields_all _ _ _ _ _ _ _ _ (resolveExtra_all _ _ _))
  | _ => simp [retryFix] at h

theorem retryFix_batch {cmd : ACmd} {inp : Input} {o l : Thunk Bytes} {st : FState} {acts : List Action}
    (h : retryFix cmd inp o l st = some acts) : (Crash.batchOf acts).1 = none :=
  batchOf_neutral (retryFix_neutral h)

/-- **On a retry the plan it replaces wrote nothing either** (it answered with
`retryActs`, without the extra). -/
theorem runAOnF_retry {cmd : ACmd} {inp : Input} {o l : Bytes} {st : FState} {acts : List Action}
    (h : retryFix cmd inp (Thunk.pure o) (Thunk.pure l) st = some acts) :
    (Crash.batchOf (runAOnF cmd inp o l st)).1 = none := by
  cases cmd with
  | land ws ag it rd j =>
    simp only [retryFix] at h
    split at h
    · cases h
    · next hd =>
      split at h
      · cases h
      · next b hb =>
        obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 h
        simp only [runAOnF, hd, hb, hc, Bool.false_eq_true, ↓reduceIte]
        exact batchOf_neutral (retryActs_all _ _ _ _ _ _ _ _ _ (fun _ _ _ _ => rfl))
  | resolve ids ws it rd j =>
    simp only [retryFix] at h
    split at h
    · cases h
    · next hd =>
      split at h
      · cases h
      · next b hb =>
        obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 h
        simp only [runAOnF, hd, hb, hc, Bool.false_eq_true, ↓reduceIte]
        exact batchOf_neutral (retryActs_all _ _ _ _ _ _ _ _ _ (resolveExtra_all _ _ _))
  | _ => simp [retryFix] at h

/-! ## Refresh with no edits writes the sides -/

/-- Every side of each conflicted file `fs` of view `v`, under `dir/.mochi/conflicts/`,
as a checkout writes them (`fileActs`). -/
def sideWrites (st : FState) (v : FView) (dir : String) (fs : List (Nat × List String)) : List Action :=
  (fs.filter fun (f, _) => (v.fileLines f).isNone).flatMap fun (f, p) =>
    (sides st f).flatMap fun (i, b) =>
      [mkParent dir (".mochi" :: "conflicts" :: p),
       safeWrite (underDir dir (".mochi" :: "conflicts" :: p.dropLast ++ [s!"{p.getLast?.getD ""}.{i}"])) b]

def endsOk (acts : List Action) : Bool :=
  match acts.getLast? with
  | some (.exit c) => c == exitOk
  | _ => false

/-- The head a `refresh` moves to, and the state it is in: the head, or with
several heads the merge change `refreshActs` lands first, on the state extended
by it (`mergeHeadsOn`, `afterOn`: no reload of the store). -/
def refreshTarget (ws : String) (st : FState) : Option (FState × ChangeId) :=
  match st.frontier with
  | [h] => some (st, h)
  | _ =>
    match afterOn st (mergeHeadsOn st (wsId ws) "merge heads") with
    | some (.ok st1) => some (st1, st1.nextChange - 1)
    | _ => none

/-- `refresh` of a workspace with no edits onto a conflicted head (it moves by
sync, `refreshOn`): the plan, then the sides of the head's conflicted files, as a
checkout of it writes them. The exit code stays the plan's (the last `exit`). -/
def refreshSides (cmd : ACmd) (inp : Input) (st : FState) (acts : List Action) : List Action :=
  match cmd with
  | .refresh ws _ =>
    if !endsOk acts then acts else
    match Base.parse inp.base, refreshTarget ws st with
    | some (.change n), some (s, h) =>
      let uh := undecided s (some h) []
      if uh.isEmpty then acts else
      let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
      if mine != viewFilesAny s (s.changeView n) then acts else
      acts ++ sideWrites s (s.changeView h) (wsDir ws) uh
    | _, _ => acts
  | _ => acts

theorem sideWrites_notAppend (st : FState) (v : FView) (dir : String) (fs : List (Nat × List String)) :
    (sideWrites st v dir fs).all WsNewB.notAppend = true := by
  simp only [sideWrites, List.all_flatMap, List.all_eq_true]
  intro _ _ _ _ a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rfl
  · exact WsNewB.safeWrite_notAppend _ _

theorem appendedTo_noAppend {post : List Action} (h : post.all WsNewB.notAppend = true) (f : String) :
    appendedTo f post = [] := by
  unfold appendedTo
  rw [List.filterMap_eq_nil_iff.2]
  · rfl
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a <;> simp_all [WsNewB.notAppend]

theorem appendedTo_append (f : String) (a b : List Action) :
    appendedTo f (a ++ b) = appendedTo f a ++ appendedTo f b := by
  unfold appendedTo; rw [List.filterMap_append, List.flatten_append]

theorem batchOf_post {acts post : List Action} (h : post.all WsNewB.notAppend = true) :
    (Crash.batchOf (acts ++ post)).1 = (Crash.batchOf acts).1 := by
  have e : ∀ f, appendedTo f (acts ++ post) = appendedTo f acts := fun f => by
    rw [appendedTo_append, appendedTo_noAppend h, List.append_nil]
  have hA : ∀ A, (Crash.batchOf A).1 =
      (if (appendedTo objFile A).isEmpty ∧ (appendedTo logFile A).isEmpty then none
       else if Crash.valid (appendedTo objFile A) = appendedTo objFile A ∧
          Crash.valid (appendedTo logFile A) = appendedTo logFile A then
         some ⟨readLog (appendedTo objFile A), readLog (appendedTo logFile A)⟩
       else none) := by
    intro A; unfold Crash.batchOf; dsimp only
    split
    · next hc => exact (ite_eq_left_of_eq_true _ _ (eq_true hc)).symm
    · next hc =>
      refine Eq.trans ?_ (ite_eq_right_of_eq_false _ _ (eq_false hc)).symm
      split
      · next hv => exact (ite_eq_left_of_eq_true _ _ (eq_true hv)).symm
      · next hv => exact (ite_eq_right_of_eq_false _ _ (eq_false hv)).symm
  rw [hA, hA, e, e]

/-- **The sides are client writes**: the batch is the plan's. -/
theorem refreshSides_batch (cmd : ACmd) (inp : Input) (st : FState) (acts : List Action) :
    (Crash.batchOf (refreshSides cmd inp st acts)).1 = (Crash.batchOf acts).1 := by
  unfold refreshSides
  split
  · split
    · rfl
    · split
      · simp only []
        split
        · rfl
        · split
          · rfl
          · exact batchOf_post (sideWrites_notAppend _ _ _ _)
      · rfl
  · rfl

/-! ## The client -/

/-- `runA` (as the compiler runs it, `runAF`) with a retry answered by `retryFix`
and refresh's sides. -/
def runAR (cmd : ACmd) (inp : Input) (o l : Bytes) : List Action :=
  match FState.load o l with
  | .error e => failA cmd.json e
  | .ok st =>
    match retryFix cmd inp (Thunk.pure o) (Thunk.pure l) st with
    | some acts => acts
    | none => refreshSides cmd inp st (runAOnF cmd inp o l st)

/-- **The client writes to the store what it wrote before.** -/
theorem runAR_batch (cmd : ACmd) (inp : Input) (o l : Bytes) :
    (Crash.batchOf (runAR cmd inp o l)).1 = (Crash.batchOf (runA cmd inp o l)).1 := by
  rw [runA_eq_runAF]
  unfold runAR runAF
  cases hl : FState.load o l with
  | error e => rfl
  | ok st =>
    dsimp only
    cases hr : retryFix cmd inp (Thunk.pure o) (Thunk.pure l) st with
    | some acts => rw [retryFix_batch hr, runAOnF_retry hr]
    | none => exact refreshSides_batch _ _ _ _

end Mochi.Impl.Agent
