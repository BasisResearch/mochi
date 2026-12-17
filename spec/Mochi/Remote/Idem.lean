import Mochi.Remote.Proof
import Mochi.Impl.Agent.CliProof
import Mochi.Impl.Agent.PreHint

/-!
# Landing twice is landing once (C18)

A landing whose reply is lost (the connection drops, or `mochid` is killed or
the server loses power after the landing's batch is durable and before the
reply is sent) is retried by the client with the same request: its base
marker and captured reads are as they were, because only the reply moves
them. The request is the landing's idempotency key: the agent, the intent,
the base and the exact workspace. It is recorded durably in the landing's own
batch, because it is the change the landing makes. `Agent.priorLanding` finds
it, and a landing is made only if a retry would find it (`Agent.landChecked`).

* `land_twice`, `resolve_twice`: if `land` (or `resolve`) appends batch `b`
  to the store `o`/`l`, the same command with the same input on the store
  with `b` appended appends nothing. It replies as a retry
  (`Agent.retryActs`) of the change `st.nextChange` the landing made: the same
  change id, the base moved to it, and the report recomputed on the store as
  it was just after the landing (`storePrefix`). The one exception is a
  workspace that P4 rewrote, where the snapshot is not the workspace.
* `retry_no_batch`: a retry appends nothing, so the log stays as it was after
  one landing.

The store with `b` appended is what the server holds after the landing:
straight away, or after any number of crashes, since an acknowledged batch
is whole in every later recovery (`acked_survives`, `reply_survives`, from
`t10`). A crash before the batch is acknowledged leaves at most an
unacknowledged part of it, and the protocol never acknowledges that part.
Then no landing exists, and the retry is an ordinary landing.

Brute-force evidence: `tools/remote/retry_test.sh` (retries right after the
landing, after other landings, of `resolve`, through `mochid`; the replies are
byte-identical and the store files unchanged) and
`tools/remote/crash_test.sh` (an agent retries each landing until its reply
arrives while `mochid` processes are SIGKILLed; no landing is made twice).
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

theorem no_appends {acts : List Action} (h : acts.all neutralB = true) (f : String) : appendedTo f acts = [] := by
  unfold appendedTo
  rw [List.filterMap_eq_nil_iff.2]
  · rfl
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a <;> simp_all [neutralB]

/-- Actions that leave the store files alone have no batch. -/
theorem batchOf_neutral {acts : List Action} (h : acts.all neutralB = true) : (Crash.batchOf acts).1 = none := by
  have ho := no_appends h objFile
  have hl := no_appends h logFile
  unfold appendedTo at ho hl
  unfold Crash.batchOf
  simp only
  split
  · rfl
  · rename_i hn; exact (hn ⟨List.isEmpty_iff.2 ho, List.isEmpty_iff.2 hl⟩).elim

theorem batchOf_appended {acts : List Action} {b : Crash.Batch} {msgs : List Action}
    (h : Crash.batchOf acts = (some b, msgs)) :
    frames b.objs = appendedTo objFile acts ∧ frames b.recs = appendedTo logFile acts :=
  Crash.batchOf_frames h

theorem batchOf_empty {acts : List Action}
    (h : (appendedTo objFile acts).isEmpty = true ∧ (appendedTo logFile acts).isEmpty = true) :
    (Crash.batchOf acts).1 = none := by
  unfold appendedTo at h
  unfold Crash.batchOf
  simp only
  split
  · rfl
  · rename_i hn; exact (hn h).elim

/-- **A retry appends nothing.** -/
theorem retry_no_batch (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes) (b : Base) (c : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat)
    (hx : ∀ st S c r, (extra st S c r).1.all neutralB = true) :
    (Crash.batchOf (retryActs inp json ws dir o l b c extra)).1 = none :=
  batchOf_neutral (retryActs_all inp json ws dir o l b c extra hx)

theorem batchOf_readLog {acts : List Action} {b : Crash.Batch} {msgs : List Action}
    (h : Crash.batchOf acts = (some b, msgs)) :
    b.objs = readLog (appendedTo objFile acts) ∧ b.recs = readLog (appendedTo logFile acts) := by
  unfold Crash.batchOf at h
  simp only at h
  split at h
  · cases h
  · split at h
    · obtain ⟨e, _⟩ := Prod.mk.inj h
      cases Option.some.inj e
      exact ⟨rfl, rfl⟩
    · cases h

/-- A refused landing appends nothing, so it has no batch. -/
theorem not_batchOf_failA {json : Bool} {m : String} {bt : Crash.Batch} {msgs : List Action}
    (h : Crash.batchOf (failA json m) = (some bt, msgs)) : False := by
  have := batchOf_neutral (failA_all json m)
  rw [h] at this; cases this

/-- The landing a check on the batch's own final state found is found again on
the store the batch leaves (C27-R-modes-land: the batch is the landing's, or the
landing's with the mode change after it). -/
theorem found_of_check {o l : Bytes} {acts : List Action} {st stA : FState} {ag it : String}
    {b : Base} {files : List (List String × Bytes)} {cid : ChangeId}
    {bt : Crash.Batch} {msgs : List Action} (hst : FState.load o l = .ok st)
    (hb : Crash.batchOf acts = (some bt, msgs))
    (hl : st.extend (readLog (appendedTo objFile acts)) (readLog (appendedTo logFile acts)) = .ok stA)
    (hp : priorLanding stA ag it b files = some cid) :
    ∃ st2, FState.load (o ++ frames bt.objs) (l ++ frames bt.recs) = .ok st2 ∧
      priorLanding st2 ag it b files = some cid := by
  obtain ⟨h1, h2⟩ := batchOf_readLog hb
  exact ⟨stA, by rw [load_append hst, h1, h2]; exact hl, hp⟩

/-- **A checked landing with a batch is found again** on the store with the batch
appended, P4's included (D17). -/
theorem checked_found_all {inp : Input} {json : Bool} {ws : String} {o l : Bytes} {dir ag it : String}
    {rd : List (List String)} {b : Base} {on : Option ChangeId} {cid : ChangeId}
    {extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat}
    {bt : Crash.Batch} {msgs : List Action} {st : FState} (hst : FState.load o l = .ok st)
    (h : Crash.batchOf (landChecked inp json ws o l st dir ag it rd b on cid extra) = (some bt, msgs)) :
    ∃ st2, FState.load (o ++ frames bt.objs) (l ++ frames bt.recs) = .ok st2 ∧
      priorLanding st2 ag it b inp.files = some cid := by
  revert h
  unfold landChecked
  dsimp only
  generalize hacts : landWith inp json ws o l dir ag it rd on cid extra = acts
  intro h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have := batchOf_empty hc; rw [h] at this; cases this
  · repeat' split at h
    all_goals
      first
        | exact (not_batchOf_failA h).elim
        | exact found_of_check hst h (by assumption)
            (by rw [← priorLandingW_hint hst (by assumption) cid]; assumption)
        | exact found_of_check hst h (by assumption)
            (by rw [← priorLandingW_hint2 hst (by assumption) cid]; assumption)

/-- A checked landing with a batch is found again on the store with the batch
appended (unless P4 rewrote the workspace; since D17 also then: `checked_found_all`). -/
theorem checked_found {inp : Input} {json : Bool} {ws : String} {o l : Bytes} {dir ag it : String}
    {rd : List (List String)} {b : Base} {on : Option ChangeId} {cid : ChangeId}
    {extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat}
    {bt : Crash.Batch} {msgs : List Action} {st : FState} (hst : FState.load o l = .ok st)
    (h : Crash.batchOf (landChecked inp json ws o l st dir ag it rd b on cid extra) = (some bt, msgs)) :
    (p4Files o l inp.files on).2 ≠ [] ∨
      ∃ st2, FState.load (o ++ frames bt.objs) (l ++ frames bt.recs) = .ok st2 ∧
        priorLanding st2 ag it b inp.files = some cid :=
  .inr (checked_found_all hst h)

/-- **Landing twice is landing once** (`mochi land`). -/
theorem land_twice {ws : String} {ag : Option String} {it : String} {rd : List (List String)} {j : Bool}
    {inp : Input} {o l : Bytes} {bt : Crash.Batch} {msgs : List Action}
    (h : Crash.batchOf (runA (.land ws ag it rd j) inp o l) = (some bt, msgs))
    (inp' : Input) (hfi : inp'.files = inp.files) (hb' : inp'.base = inp.base) :
    ∃ st b, FState.load o l = .ok st ∧ Base.parse inp.base = some b ∧
      ((p4Files o l inp.files (baseOn st b).1).2 ≠ [] ∨
       runA (.land ws ag it rd j) inp' (o ++ frames bt.objs) (l ++ frames bt.recs) =
         retryActs inp' j (wsId ws) (wsDir ws) (o ++ frames bt.objs) (l ++ frames bt.recs) b st.nextChange
           (fun _ _ _ _ => ([], [], exitOk))) := by
  have nf : ∀ (m : String), Crash.batchOf (failA j m) ≠ (some bt, msgs) := fun m e => by
    have := batchOf_neutral (failA_all j m); rw [e] at this; cases this
  unfold runA runAOn at h
  cases hl : FState.load o l with
  | error e => rw [hl] at h; exact absurd h (nf _)
  | ok st =>
  rw [hl] at h
  dsimp only at h
  split at h
  · exact absurd h (nf _)
  rename_i hdir
  split at h
  · exact absurd h (nf _)
  rename_i b hb
  split at h
  · rename_i c _
    have := retry_no_batch inp (ACmd.land ws ag it rd j).json (wsId ws) (wsDir ws) o l b c (fun _ _ _ _ => ([], [], exitOk)) (fun _ _ _ _ => rfl)
    rw [h] at this; cases this
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  rcases checked_found hl h with hp | ⟨st2, hl2, hf⟩
  · exact ⟨st, b, rfl, hb, Or.inl hp⟩
  · refine ⟨st, b, rfl, hb, Or.inr ?_⟩
    unfold runA runAOn
    rw [hl2]
    dsimp only
    rw [if_neg hdir, hb', hb]
    dsimp only
    rw [hfi, hf]
    rfl

/-- **Resolving twice is resolving once** (`mochi resolve`). -/
theorem resolve_twice {ids : List String} {ws it : String} {rd : List (List String)} {j : Bool}
    {inp : Input} {o l : Bytes} {bt : Crash.Batch} {msgs : List Action}
    (h : Crash.batchOf (runA (.resolve ids ws it rd j) inp o l) = (some bt, msgs))
    (inp' : Input) (hfi : inp'.files = inp.files) (hb' : inp'.base = inp.base) :
    ∃ st b, FState.load o l = .ok st ∧ Base.parse inp.base = some b ∧
      ((p4Files o l inp.files (baseOn st b).1).2 ≠ [] ∨
       runA (.resolve ids ws it rd j) inp' (o ++ frames bt.objs) (l ++ frames bt.recs) =
         retryActs inp' j (wsId ws) (wsDir ws) (o ++ frames bt.objs) (l ++ frames bt.recs) b st.nextChange
           (resolveExtra inp'.now (wsId ws) ids)) := by
  have nf : ∀ (m : String), Crash.batchOf (failA j m) ≠ (some bt, msgs) := fun m e => by
    have := batchOf_neutral (failA_all j m); rw [e] at this; cases this
  unfold runA runAOn at h
  cases hl : FState.load o l with
  | error e => rw [hl] at h; exact absurd h (nf _)
  | ok st =>
  rw [hl] at h
  dsimp only at h
  split at h
  · exact absurd h (nf _)
  rename_i hdir
  split at h
  · exact absurd h (nf _)
  rename_i b hb
  split at h
  · rename_i c _
    have := retry_no_batch inp (ACmd.resolve ids ws it rd j).json (wsId ws) (wsDir ws) o l b c
      (resolveExtra inp.now (wsId ws) ids) (resolveExtra_all _ _ _)
    rw [h] at this; cases this
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  rcases checked_found hl h with hp | ⟨st2, hl2, hf⟩
  · exact ⟨st, b, rfl, hb, Or.inl hp⟩
  · refine ⟨st, b, rfl, hb, Or.inr ?_⟩
    unfold runA runAOn
    rw [hl2]
    dsimp only
    rw [if_neg hdir, hb', hb]
    dsimp only
    rw [hfi, hf]
    rfl

/-- **Landing twice is landing once** (`mochi land`), for every landing, P4's included (D17). -/
theorem land_twice_all {ws : String} {ag : Option String} {it : String} {rd : List (List String)} {j : Bool}
    {inp : Input} {o l : Bytes} {bt : Crash.Batch} {msgs : List Action}
    (h : Crash.batchOf (runA (.land ws ag it rd j) inp o l) = (some bt, msgs))
    (inp' : Input) (hfi : inp'.files = inp.files) (hb' : inp'.base = inp.base) :
    ∃ st b, FState.load o l = .ok st ∧ Base.parse inp.base = some b ∧
      runA (.land ws ag it rd j) inp' (o ++ frames bt.objs) (l ++ frames bt.recs) =
         retryActs inp' j (wsId ws) (wsDir ws) (o ++ frames bt.objs) (l ++ frames bt.recs) b st.nextChange
           (fun _ _ _ _ => ([], [], exitOk)) := by
  have nf : ∀ (m : String), Crash.batchOf (failA j m) ≠ (some bt, msgs) := fun m e => by
    have := batchOf_neutral (failA_all j m); rw [e] at this; cases this
  unfold runA runAOn at h
  cases hl : FState.load o l with
  | error e => rw [hl] at h; exact absurd h (nf _)
  | ok st =>
  rw [hl] at h
  dsimp only at h
  split at h
  · exact absurd h (nf _)
  rename_i hdir
  split at h
  · exact absurd h (nf _)
  rename_i b hb
  split at h
  · rename_i c _
    have := retry_no_batch inp (ACmd.land ws ag it rd j).json (wsId ws) (wsDir ws) o l b c (fun _ _ _ _ => ([], [], exitOk)) (fun _ _ _ _ => rfl)
    rw [h] at this; cases this
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  obtain ⟨st2, hl2, hf⟩ := checked_found_all hl h
  refine ⟨st, b, rfl, hb, ?_⟩
  unfold runA runAOn
  rw [hl2]
  dsimp only
  rw [if_neg hdir, hb', hb]
  dsimp only
  rw [hfi, hf]
  rfl

/-- **Resolving twice is resolving once** (`mochi resolve`), for every landing, P4's included (D17). -/
theorem resolve_twice_all {ids : List String} {ws it : String} {rd : List (List String)} {j : Bool}
    {inp : Input} {o l : Bytes} {bt : Crash.Batch} {msgs : List Action}
    (h : Crash.batchOf (runA (.resolve ids ws it rd j) inp o l) = (some bt, msgs))
    (inp' : Input) (hfi : inp'.files = inp.files) (hb' : inp'.base = inp.base) :
    ∃ st b, FState.load o l = .ok st ∧ Base.parse inp.base = some b ∧
      runA (.resolve ids ws it rd j) inp' (o ++ frames bt.objs) (l ++ frames bt.recs) =
         retryActs inp' j (wsId ws) (wsDir ws) (o ++ frames bt.objs) (l ++ frames bt.recs) b st.nextChange
           (resolveExtra inp'.now (wsId ws) ids) := by
  have nf : ∀ (m : String), Crash.batchOf (failA j m) ≠ (some bt, msgs) := fun m e => by
    have := batchOf_neutral (failA_all j m); rw [e] at this; cases this
  unfold runA runAOn at h
  cases hl : FState.load o l with
  | error e => rw [hl] at h; exact absurd h (nf _)
  | ok st =>
  rw [hl] at h
  dsimp only at h
  split at h
  · exact absurd h (nf _)
  rename_i hdir
  split at h
  · exact absurd h (nf _)
  rename_i b hb
  split at h
  · rename_i c _
    have := retry_no_batch inp (ACmd.resolve ids ws it rd j).json (wsId ws) (wsDir ws) o l b c
      (resolveExtra inp.now (wsId ws) ids) (resolveExtra_all _ _ _)
    rw [h] at this; cases this
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  split at h
  · exact absurd h (nf _)
  obtain ⟨st2, hl2, hf⟩ := checked_found_all hl h
  refine ⟨st, b, rfl, hb, ?_⟩
  unfold runA runAOn
  rw [hl2]
  dsimp only
  rw [if_neg hdir, hb', hb]
  dsimp only
  rw [hfi, hf]
  rfl



/-! ## Through `mochid`, and across a crash -/

/-- The workspace a landing names. -/
def cmdWs : ACmd → String
  | .land ws .. | .resolve _ ws .. => ws
  | _ => ""

/-- A landing through `mochid`: the agent commands that land. -/
def Lands (cmd : ACmd) : Prop :=
  (∃ ws ag it rd j, cmd = .land ws ag it rd j) ∨ ∃ ids ws it rd j, cmd = .resolve ids ws it rd j

/-- **A retried remote landing is not landed again.** If `mochid` planned
batch `b` for a landing on the store `o`/`l`, then the same request at any
later time on the store holding `b` (the store after the landing, or after any
crash that recovered `b`: always, once the reply was sent, `reply_survives`)
plans no batch, so the log stays as it was after one landing, and replies
with the retry's messages: the original change id, and the base moved to it.
Except a workspace that P4 rewrote. -/
theorem remote_land_twice {now now' : Nat} {ck : Bytes} {cmd : ACmd} (hc : Lands cmd) {inp : Input} {o l : Bytes}
    {bt : Crash.Batch} (h : (plan now ck (.agent cmd inp) o l).batch = some bt) :
    ∃ st b, FState.load o l = .ok st ∧ Base.parse inp.base = some b ∧
      ((p4Files o l inp.files (baseOn st b).1).2 ≠ [] ∨
       ∃ extra, (∀ st S c r, (extra st S c r).1.all neutralB = true) ∧
        plan now' ck (.agent cmd inp) (o ++ frames bt.objs) (l ++ frames bt.recs) =
          let (b2, msgs) := Crash.batchOf (retryActs { inp with now := now' } cmd.json (wsId (cmdWs cmd)) (wsDir (cmdWs cmd))
            (o ++ frames bt.objs) (l ++ frames bt.recs) b st.nextChange extra)
          ⟨b2, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩) := by
  simp only [plan, agentPlan] at h ⊢
  generalize hr : Crash.batchOf (runA cmd { inp with now := now } o l) = r at h
  obtain ⟨b1, msgs⟩ := r
  simp only at h
  subst h
  rcases hc with ⟨ws, ag, it, rd, j, rfl⟩ | ⟨ids, ws, it, rd, j, rfl⟩
  · obtain ⟨st, b, hl, hb, hp⟩ := land_twice hr { inp with now := now' } rfl rfl
    refine ⟨st, b, hl, hb, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨_, fun _ _ _ _ => rfl, by rw [hp]; rfl⟩
  · obtain ⟨st, b, hl, hb, hp⟩ := resolve_twice hr { inp with now := now' } rfl rfl
    refine ⟨st, b, hl, hb, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨_, resolveExtra_all _ _ _, by rw [hp]; rfl⟩

end Mochi.Remote
