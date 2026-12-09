import Mochi.Remote.Proc
import Mochi.Remote.Idem
import Mochi.Impl.Fast.LoadAppend
import Mochi.Forge.BlameF

/-!
# `mochid` as one long-running process (C18 daemon)

The daemon boots once (the store protocol's boot and recovery), keeps the
store loaded in memory as a `Snap`, answers reads from the current `Snap`, and
runs landings one at a time through the engine and the protocol's serve loop.

* **The cache.** A `Snap` holds the store bytes and their loaded state;
  `SnapOK S` says the state is `FState.load` of the bytes. The boot snapshot
  is the load of what recovery reported, and after each acknowledged batch the
  daemon extends its snapshot by that batch (`Snap.extendBy`, which replays
  only the batch). `extendBy_ok`, from `load_append`: extending keeps `SnapOK`.
* **Plans from the cache.** `planOn` answers a request from a `Snap`.
  `planOn_agent`, `planOn_pull`, `planOn_forge`: on a `SnapOK` snapshot these
  are exactly the one-shot server's plans (`plan`) and the forge's
  specification (`Forge.Api.serve`), so `remote_eq_local` and `land_twice`
  carry over. `planOn_error`: a snapshot that does not load plans no batch,
  so the store never changes under it.
* **The machine.** `dNext mk` is the daemon's whole control, as a pure
  machine, like `pNext` for one-shot processes; the shell
  (`spec/Mochid.lean`, `serve`) interprets its actions. It waits for a landing
  only when the protocol waits for a batch, and it delivers a landing's reply,
  publishing the extended snapshot, only right after the batch's `ack`.
  - `daemon_run`: every run is a `Crash.Run` of `walNext` from boot with the
    same observations. A daemon's life (its run, killed or cut short, then a
    crash, then the next boot) is therefore a `CliTrace`, and T10
    (`cli_t10`, `cli_t10_stable`, `acked_survives`) holds unchanged.
  - `daemon_acked`: a delivery of a plan with batch `b` comes right after
    `begin b; ack`, so `reply_survives` holds for the daemon's replies.
  - `daemon_snaps`: every snapshot the daemon publishes is `SnapOK`; the first
    is the load of what recovery reported; each later one is the previous one
    extended by the batch just acknowledged (`chain`). So the in-memory state
    is always `FState.load` of the boot bytes followed by the acknowledged
    batches' frames: a cache of the durable log.
* `restart_extends`: if a later boot recovers the cache's bytes followed by
  whole frames `xs`/`ys` (by T10, at most a prefix of the one batch in
  flight), the rebuilt state is the cache's state extended by them. When no
  batch was in flight that is the cache's state itself. That nothing else
  comes between is checked by `tools/remote/daemon_crash_test.sh`, not proved
  here.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast
open Crash (Batch Obs Ctl walNext loadedOf Call Ret)

/-! ## Snapshots -/

structure Snap where
  o : Bytes
  l : Bytes
  st : Except String FState

/-- The cache is the load of its bytes. -/
def SnapOK (S : Snap) : Prop := S.st = FState.load S.o S.l

/-- The snapshot of the bytes recovery reported. -/
def Snap.boot (co cl : Bytes) : Snap := ⟨co, cl, FState.load co cl⟩

/-- The snapshot after batch `b` is appended: only the batch is replayed. -/
def Snap.extendBy (S : Snap) (b : Batch) : Snap :=
  ⟨S.o ++ frames b.objs, S.l ++ frames b.recs, S.st.bind (·.extend b.objs b.recs)⟩

/-- The snapshot after plan `p` is acknowledged. -/
def Snap.after (S : Snap) (p : Plan) : Snap :=
  match p.batch with
  | some b => S.extendBy b
  | none => S

theorem boot_ok (co cl : Bytes) : SnapOK (Snap.boot co cl) := rfl

/-! ## Plans from a snapshot -/

/-- The forge's answer from a snapshot: `Forge.LogF.serveR`, which reads the change list and a
path's history without expanding the store and answers files, directories and raw files
without it, and blame and conflicts from the file's writers and the live inodes
(`BlameF.serveB`; C27-R); `planOn_forge` through `serveB_eq`. -/
def forgeOn (q : Forge.Api.Query) (S : Snap) : List Action :=
  match S.st with
  | .error e => [.err (e ++ "\n")]
  | .ok st => Forge.BlameF.serveB q st

/-- `mochi search` from a snapshot. -/
def searchOn (args : List String) (S : Snap) : List Action :=
  match Search.parseQuery args with
  | none => [.err Search.searchUsage]
  | some q => match S.st with
    | .error e => [.err (e ++ "\n")]
    | .ok st => Search.answer (Search.Index.build (Search.fastSource st st.headView)) st q

/-- An agent command from a snapshot. -/
def agentOn (cmd : ACmd) (inp : Input) (S : Snap) : List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnF cmd inp S.o S.l st

/-- The daemon's plan for a request, from the current snapshot. -/
def planOn (now : Nat) : Req → Snap → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOn cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | .pull n h log, S => ⟨none, [], pullReply n h log S.o S.l⟩
  | .forge q, S => ⟨none, [], .acts (forgeOn q S)⟩
  | .search a, S => ⟨none, [], .acts (searchOn a S)⟩

/-! ## Statements: the cache -/

theorem extendBy_ok {S : Snap} (h : SnapOK S) {st : FState} (hs : S.st = .ok st) (b : Batch) :
    SnapOK (S.extendBy b) := by
  unfold SnapOK Snap.extendBy
  simp only
  have hl : FState.load S.o S.l = .ok st := h ▸ hs
  rw [hs, load_append hl]
  rfl

theorem planOn_agent {S : Snap} (h : SnapOK S) (now : Nat) (ck : Bytes) (cmd : ACmd) (inp : Input) :
    planOn now (.agent cmd inp) S = plan now ck (.agent cmd inp) S.o S.l := by
  simp only [planOn, plan, agentPlan, agentOn, runA]
  rw [← h]
  cases hs : S.st with
  | error e => rfl
  | ok st => simp only [runAOnF_eq (h ▸ hs)]

theorem planOn_pull (now : Nat) (ck : Bytes) (n : Nat) (hh log : Bytes) (S : Snap) :
    planOn now (.pull n hh log) S = plan now ck (.pull n hh log) S.o S.l := rfl

theorem planOn_forge {S : Snap} (h : SnapOK S) (now : Nat) (q : Forge.Api.Query) :
    planOn now (.forge q) S = ⟨none, [], .acts (Forge.Api.serve q S.o S.l)⟩ := by
  simp only [planOn, forgeOn, Forge.BlameF.serveB_eq]
  rw [← Forge.Fast.serveF_eq, Forge.Fast.serveF, ← h]
  cases S.st <;> rfl

theorem planOn_search {S : Snap} (h : SnapOK S) (now : Nat) (ck : Bytes) (a : List String) :
    planOn now (.search a) S = plan now ck (.search a) S.o S.l := by
  simp only [planOn, plan, searchOn, Search.run]
  rw [← h]
  cases Search.parseQuery a <;> (try cases S.st) <;> rfl

theorem planOn_error {S : Snap} {e : String} (h : S.st = .error e) (now : Nat) (r : Req) :
    (planOn now r S).batch = none := by
  cases r with
  | agent cmd inp =>
    simp only [planOn, agentOn, h]
    exact batchOf_neutral (failA_all _ _)
  | pull => rfl
  | forge => rfl
  | search => rfl

/-! ## The daemon machine -/

inductive DState where
  /-- Following `walNext` at `c`, with snapshot `S` (none until boot has
  recovered), `pend` the landing whose batch is pending, `begun` whether that
  batch has begun. -/
  | wal (c : Ctl) (S : Option Snap) (pend : Option Plan) (begun : Bool)
  /-- Publish `S` (the boot snapshot), then continue at `k`. -/
  | pub (S : Snap) (k : DState)
  /-- Deliver `p` (its server messages and reply), publish `S`, continue at `k`. -/
  | reply (p : Plan) (S : Snap) (k : DState)
  /-- Answer the pending landing with `r` (it was not made durable), continue. -/
  | refuse (r : Resp) (k : DState)
  /-- The daemon stops (answering the pending landing with `r`, if any). -/
  | stopped (r : Option Resp)

inductive DAct where
  | call (x : Call) (k : Ret → DState)
  | emit (o : Obs) (k : DState)
  /-- Give the protocol the batch `b`. -/
  | recv (b : Batch) (k : DState)
  /-- Wait for the next landing (and the time it arrived). -/
  | wait (k : Nat × Req → DState)
  | publish (S : Snap) (k : DState)
  | deliver (p : Plan) (S : Snap) (k : DState)
  | refuse (r : Resp) (k : DState)
  | done (r : Option Resp)

/-- The daemon's control. `mk now req S` plans a landing on snapshot `S`
(`planOn`). -/
def dNext (mk : Nat → Req → Snap → Plan) : DState → DAct
  | .pub S k => .publish S k
  | .reply p S k => .deliver p S k
  | .refuse r k => .refuse r k
  | .stopped r => .done r
  | .wal c S pend begun =>
    match walNext c with
    | .call x k => .call x fun r => .wal (k r) S pend begun
    | .emit (.recovered o r) k =>
      match loadedOf c with
      | none => .emit (.recovered o r) (.stopped none)
      | some (co, cl) =>
        .emit (.recovered o r) (.pub (Snap.boot co cl) (.wal k (some (Snap.boot co cl)) none false))
    | .emit (.begin b) k => .emit (.begin b) (.wal k S pend true)
    | .emit .ack k =>
      match pend, S with
      | some p, some S0 => .emit .ack (.reply p (S0.after p) (.wal k (some (S0.after p)) none false))
      | _, _ => .emit .ack (.wal k S none false)
    | .recv k =>
      match S, pend, begun with
      | some S0, none, _ => .wait fun x =>
        let p := mk x.1 x.2 S0
        match p.batch with
        | none => .reply p S0 (.wal c (some S0) none false)
        | some _ => .wal c (some S0) (some p) false
      | some S0, some p, false =>
        match p.batch with
        | some b => .recv b (.wal (k b) (some S0) (some p) false)
        | none => .done none
      | some S0, some _, true => .refuse notDurable (.wal c (some S0) none false)
      | none, _, _ => .done none
    | .stop => .done (pend.map fun _ => stopResp)

def dInit : DState := .wal .bootO none none false

inductive DEv where
  | obs (o : Obs)
  | publish (S : Snap)
  | deliver (p : Plan) (S : Snap)
  | refuse (r : Resp)
  | done (r : Option Resp)

def dObs (evs : List DEv) : List Obs := evs.filterMap fun e => match e with | .obs o => some o | _ => none

/-- A run of the daemon from `s`, until it stops or is killed (`cut`). -/
inductive DRun (mk : Nat → Req → Snap → Plan) : DState → Crash.FS → List DEv → Prop
  | call {s fs x k r fs' evs} : dNext mk s = .call x k → Crash.Step fs x r fs' → DRun mk (k r) fs' evs →
      DRun mk s fs evs
  | emit {s fs o k evs} : dNext mk s = .emit o k → DRun mk k fs evs → DRun mk s fs (.obs o :: evs)
  | recv {s fs b k evs} : dNext mk s = .recv b k → DRun mk k fs evs → DRun mk s fs evs
  | wait {s fs k evs} (x : Nat × Req) : dNext mk s = .wait k → DRun mk (k x) fs evs → DRun mk s fs evs
  | publish {s fs S k evs} : dNext mk s = .publish S k → DRun mk k fs evs → DRun mk s fs (.publish S :: evs)
  | deliver {s fs p S k evs} : dNext mk s = .deliver p S k → DRun mk k fs evs →
      DRun mk s fs (.deliver p S :: evs)
  | refuse {s fs r k evs} : dNext mk s = .refuse r k → DRun mk k fs evs → DRun mk s fs (.refuse r :: evs)
  | done {s fs r} : dNext mk s = .done r → DRun mk s fs [.done r]
  | cut {s fs} : DRun mk s fs []

/-- The last snapshot published or delivered in `h`. -/
def lastSnap (h : List DEv) : Option Snap :=
  h.foldl (fun a e => match e with | .publish S | .deliver _ S => some S | _ => a) none

/-- `mk` plans no batch on a snapshot that does not load (`planOn_error`). -/
def MkOK (mk : Nat → Req → Snap → Plan) : Prop :=
  ∀ now req S e, S.st = .error e → (mk now req S).batch = none

/-! ## The machine follows `walNext` -/

def ctlD : DState → Ctl
  | .wal c .. => c
  | .pub _ k | .reply _ _ k | .refuse _ k => ctlD k
  | .stopped _ => .stop

theorem dNext_call {mk s x k} (h : dNext mk s = .call x k) :
    ∃ k0, walNext (ctlD s) = .call x k0 ∧ ∀ r, ctlD (k r) = k0 r := by
  cases s with
  | wal c S pend begun =>
    cases hw : walNext c with
    | call x' k' =>
      simp only [dNext, hw, DAct.call.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k', hw, fun _ => rfl⟩
    | emit o k' => simp only [dNext, hw] at h; (repeat' split at h) <;> simp_all
    | recv k' => simp only [dNext, hw] at h; (repeat' split at h) <;> simp_all
    | stop => simp [dNext, hw] at h
  | _ => simp [dNext] at h

theorem dNext_emit {mk s o k} (h : dNext mk s = .emit o k) :
    ∃ k0, walNext (ctlD s) = .emit o k0 ∧ (ctlD k = k0 ∨ ctlD k = .stop) := by
  cases s with
  | wal c S pend begun =>
    cases hw : walNext c with
    | call x' k' => simp [dNext, hw] at h
    | emit o' k' =>
      refine ⟨k', ?_, ?_⟩
      · simp only [ctlD, hw]
        simp only [dNext, hw] at h
        (repeat' split at h) <;> simp_all
      · simp only [dNext, hw] at h
        (repeat' split at h) <;> simp_all <;> (try (obtain ⟨-, rfl⟩ := h)) <;> simp_all [ctlD]
    | recv k' => simp only [dNext, hw] at h; (repeat' split at h) <;> simp_all
    | stop => simp [dNext, hw] at h
  | _ => simp [dNext] at h

theorem dNext_recv {mk s b k} (h : dNext mk s = .recv b k) :
    ∃ k0, walNext (ctlD s) = .recv k0 ∧ ctlD k = k0 b := by
  cases s with
  | wal c S pend begun =>
    cases hw : walNext c with
    | call x' k' => simp [dNext, hw] at h
    | emit o' k' => simp only [dNext, hw] at h; (repeat' split at h) <;> simp_all
    | recv k' =>
      refine ⟨k', hw, ?_⟩
      simp only [dNext, hw] at h
      (repeat' split at h) <;> simp_all <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;> simp_all [ctlD]
    | stop => simp [dNext, hw] at h
  | _ => simp [dNext] at h

theorem dNext_wait {mk s k} (h : dNext mk s = .wait k) : ∀ x, ctlD (k x) = ctlD s := by
  cases s with
  | wal c S pend begun =>
    cases hw : walNext c with
    | call x' k' => simp [dNext, hw] at h
    | emit o' k' => simp only [dNext, hw] at h; (repeat' split at h) <;> simp_all
    | recv k' =>
      simp only [dNext, hw] at h
      (repeat' split at h) <;> simp_all
      subst h
      intro n r
      show ctlD (match (mk n r _).batch with | none => _ | some _ => _) = _
      split <;> rfl
    | stop => simp [dNext, hw] at h
  | _ => simp [dNext] at h

theorem dNext_same {mk s k} (h : (∃ S, dNext mk s = .publish S k) ∨ (∃ p S, dNext mk s = .deliver p S k) ∨
    (∃ r, dNext mk s = .refuse r k)) : ctlD k = ctlD s := by
  cases s with
  | wal c S pend begun =>
    rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;>
    · cases hw : walNext c <;> simp only [dNext, hw] at h <;> (repeat' split at h) <;> simp_all
      all_goals (obtain ⟨-, rfl⟩ := h; rfl)
  | pub S' k' => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [dNext] at h; obtain ⟨-, rfl⟩ := h; rfl
  | reply p S' k' => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [dNext] at h; obtain ⟨-, -, rfl⟩ := h; rfl
  | refuse r k' => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [dNext] at h; obtain ⟨-, rfl⟩ := h; rfl
  | stopped r => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [dNext] at h

theorem dstop_noobs {mk s fs evs} (h : DRun mk s fs evs) (hs : ctlD s = .stop) : dObs evs = [] := by
  induction h with
  | call hn _ _ _ => obtain ⟨_, hw, _⟩ := dNext_call hn; rw [hs] at hw; simp [walNext] at hw
  | emit hn _ _ => obtain ⟨_, hw, _⟩ := dNext_emit hn; rw [hs] at hw; simp [walNext] at hw
  | recv hn _ _ => obtain ⟨_, hw, _⟩ := dNext_recv hn; rw [hs] at hw; simp [walNext] at hw
  | wait x hn _ ih => exact ih ((dNext_wait hn x).trans hs)
  | publish hn _ ih => simpa [dObs] using ih ((dNext_same (.inl ⟨_, hn⟩)).trans hs)
  | deliver hn _ ih => simpa [dObs] using ih ((dNext_same (.inr (.inl ⟨_, _, hn⟩))).trans hs)
  | refuse hn _ ih => simpa [dObs] using ih ((dNext_same (.inr (.inr ⟨_, hn⟩))).trans hs)
  | done => simp [dObs]
  | cut => simp [dObs]

theorem drun_run {mk s fs evs} (h : DRun mk s fs evs) : ∃ c fs', Crash.Run (ctlD s) fs (dObs evs) c fs' := by
  induction h with
  | call hn hs _ ih =>
    obtain ⟨k0, hw, hk⟩ := dNext_call hn
    obtain ⟨c, fs', hr⟩ := ih
    rw [hk] at hr
    exact ⟨c, fs', .call hw hs hr⟩
  | @emit s fs o k evs hn hk ih =>
    obtain ⟨k0, hw, hk0⟩ := dNext_emit hn
    rcases hk0 with e | e
    · obtain ⟨c, fs', hr⟩ := ih
      rw [e] at hr
      exact ⟨c, fs', by simpa [dObs] using Crash.Run.emit hw hr⟩
    · have := dstop_noobs hk e
      refine ⟨k0, fs, ?_⟩
      show Crash.Run _ _ (o :: dObs evs) _ _
      rw [this]; exact .emit hw .refl
  | recv hn _ ih =>
    obtain ⟨k0, hw, hk⟩ := dNext_recv hn
    obtain ⟨c, fs', hr⟩ := ih
    rw [hk] at hr
    exact ⟨c, fs', .recv hw hr⟩
  | wait x hn _ ih => rw [← dNext_wait hn x]; exact ih
  | publish hn _ ih =>
    obtain ⟨c, fs', hr⟩ := ih
    exact ⟨c, fs', by rw [← dNext_same (.inl ⟨_, hn⟩)]; simpa [dObs] using hr⟩
  | deliver hn _ ih =>
    obtain ⟨c, fs', hr⟩ := ih
    exact ⟨c, fs', by rw [← dNext_same (.inr (.inl ⟨_, _, hn⟩))]; simpa [dObs] using hr⟩
  | refuse hn _ ih =>
    obtain ⟨c, fs', hr⟩ := ih
    exact ⟨c, fs', by rw [← dNext_same (.inr (.inr ⟨_, hn⟩))]; simpa [dObs] using hr⟩
  | done => exact ⟨_, _, by simpa [dObs] using Crash.Run.refl⟩
  | cut => exact ⟨_, _, by simpa [dObs] using Crash.Run.refl⟩

/-! ## Replies come after acknowledgements -/

def DAcked (evs : List DEv) : Prop :=
  ∀ pre p S post b, evs = pre ++ .deliver p S :: post → p.batch = some b →
    ∃ pre', pre = pre' ++ [.obs (.begin b), .obs .ack]

def DJ : DState → List DEv → Prop
  | .wal _ _ none _, _ => True
  | .wal c _ (some p) false, _ =>
    ∃ b, p.batch = some b ∧ ((∃ lo ll, c = .serve lo ll) ∨ ∃ lo ll, c = .begin lo ll b)
  | .wal c _ (some p) true, h => ∃ b, p.batch = some b ∧ Phase b c ∧ ∃ pre, h = pre ++ [.obs (.begin b)]
  | .pub _ k, _ => ∀ h', DJ k h'
  | .reply p _ k, h =>
    (∀ b, p.batch = some b → ∃ pre, h = pre ++ [.obs (.begin b), .obs .ack]) ∧ ∀ h', DJ k h'
  | .refuse _ k, _ => ∀ h', DJ k h'
  | .stopped _, _ => True

theorem dacked_snoc {h : List DEv} {e : DEv} (ha : DAcked h)
    (he : ∀ p S b, e = .deliver p S → p.batch = some b → ∃ pre, h = pre ++ [.obs (.begin b), .obs .ack]) :
    DAcked (h ++ [e]) := by
  intro pre p S post b hs hb
  rcases List.eq_nil_or_concat post with rfl | ⟨post', x, rfl⟩
  · obtain ⟨rfl, hx⟩ := List.append_inj' hs rfl
    exact he p S b (by simpa using hx) hb
  · have hs' : (pre ++ DEv.deliver p S :: post') ++ [x] = h ++ [e] := by simpa using hs.symm
    exact ha pre p S post' b (List.append_inj' hs' rfl).1.symm hb

theorem recv_serve {c k} (h : walNext c = .recv k) : ∃ lo ll, c = .serve lo ll := by
  cases c <;> simp [walNext] at h
  exact ⟨_, _, rfl⟩

theorem DJ_call {mk s x k r h} (hJ : DJ s h) (hn : dNext mk s = .call x k) : DJ (k r) h := by
  cases s with
  | wal c S pend begun =>
    cases pend with
    | none =>
      cases hw : walNext c with
      | call x' k' => simp only [dNext, hw, DAct.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [DJ]
      | emit o k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
      | recv k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
      | stop => simp [dNext, hw] at hn
    | some p =>
      cases begun with
      | false =>
        obtain ⟨b, hb, (⟨lo, ll, rfl⟩ | ⟨lo, ll, rfl⟩)⟩ := hJ <;> simp [dNext, walNext] at hn <;>
          (cases S <;> simp [hb] at hn)
      | true =>
        obtain ⟨b, hb, hph, pre, rfl⟩ := hJ
        cases c <;> simp [Phase] at hph <;> simp [dNext, walNext] at hn
        all_goals (try (cases S <;> simp at hn; done))
        all_goals (try subst hph)
        all_goals (obtain ⟨rfl, rfl⟩ := hn)
        all_goals (cases r <;> simp [DJ, Phase, hb])
  | _ => simp [dNext] at hn

theorem DJ_emit {mk s o k h} (hJ : DJ s h) (hn : dNext mk s = .emit o k) : DJ k (h ++ [.obs o]) := by
  cases s with
  | wal c S pend begun =>
    cases pend with
    | none =>
      cases hw : walNext c with
      | call x' k' => simp [dNext, hw] at hn
      | emit o' k' =>
        cases o' with
        | recovered o₁ r₁ =>
          cases hl : loadedOf c with
          | none => simp [dNext, hw, hl] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [DJ]
          | some x => simp [dNext, hw, hl] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [DJ]
        | begin b => simp [dNext, hw] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [DJ]
        | ack => simp [dNext, hw] at hn; obtain ⟨rfl, rfl⟩ := hn; simp [DJ]
      | recv k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
      | stop => simp [dNext, hw] at hn
    | some p =>
      cases begun with
      | false =>
        obtain ⟨b, hb, (⟨lo, ll, rfl⟩ | ⟨lo, ll, rfl⟩)⟩ := hJ <;> simp [dNext, walNext] at hn
        all_goals (try (cases S <;> simp [hb] at hn; done))
        obtain ⟨rfl, rfl⟩ := hn
        exact ⟨b, hb, by simp [Phase], h, rfl⟩
      | true =>
        obtain ⟨b, hb, hph, pre, rfl⟩ := hJ
        cases c <;> simp [Phase] at hph <;> simp [dNext, walNext] at hn
        all_goals (try (cases S <;> simp at hn; done))
        subst hph
        cases S with
        | none => simp at hn; obtain ⟨rfl, rfl⟩ := hn; simp [DJ]
        | some S0 =>
          simp at hn
          obtain ⟨rfl, rfl⟩ := hn
          refine ⟨fun b' hb' => ⟨pre, ?_⟩, fun _ => by simp [DJ]⟩
          rw [hb] at hb'; cases hb'; simp
  | _ => simp [dNext] at hn

theorem DJ_recv {mk s b k h} (hJ : DJ s h) (hn : dNext mk s = .recv b k) : DJ k h := by
  cases s with
  | wal c S pend begun =>
    cases pend with
    | none =>
      cases hw : walNext c with
      | call x' k' => simp [dNext, hw] at hn
      | emit o' k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
      | recv k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
      | stop => simp [dNext, hw] at hn
    | some p =>
      cases begun with
      | false =>
        obtain ⟨b', hb, (⟨lo, ll, rfl⟩ | ⟨lo, ll, rfl⟩)⟩ := hJ <;> simp [dNext, walNext] at hn
        all_goals (try (cases S <;> simp [hb] at hn; done))
        cases S <;> simp [hb] at hn
        obtain ⟨rfl, rfl⟩ := hn
        exact ⟨b', hb, Or.inr ⟨lo, ll, rfl⟩⟩
      | true =>
        obtain ⟨b', hb, hph, pre, rfl⟩ := hJ
        cases c <;> simp [Phase] at hph <;> simp [dNext, walNext] at hn
        all_goals (cases S <;> simp at hn)
  | _ => simp [dNext] at hn

theorem DJ_wait {mk s k h} (hJ : DJ s h) (hn : dNext mk s = .wait k) (x : Nat × Req) : DJ (k x) h := by
  cases s with
  | wal c S pend begun =>
    cases hw : walNext c with
    | call x' k' => simp [dNext, hw] at hn
    | emit o' k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | recv k' =>
      obtain ⟨lo, ll, rfl⟩ := recv_serve hw
      simp only [dNext, hw] at hn
      (repeat' split at hn) <;> simp_all
      subst hn
      show DJ (match (mk x.1 x.2 _).batch with | none => _ | some _ => _) h
      split
      · rename_i hb; exact ⟨fun b hb' => (by rw [hb] at hb'; cases hb'), fun _ => (by simp [DJ])⟩
      · rename_i b hb; exact ⟨b, hb, Or.inl ⟨lo, ll, rfl⟩⟩
    | stop => simp [dNext, hw] at hn
  | _ => simp [dNext] at hn

theorem dacked_run {mk s fs evs} (hr : DRun mk s fs evs) : ∀ h, DJ s h → DAcked h → DAcked (h ++ evs) := by
  induction hr with
  | call hn _ _ ih => intro h hJ ha; exact ih h (DJ_call hJ hn) ha
  | @emit s fs o k evs hn _ ih =>
    intro h hJ ha
    simpa using ih (h ++ [.obs o]) (DJ_emit hJ hn) (dacked_snoc ha (by intro p S b he; cases he))
  | recv hn _ ih => intro h hJ ha; exact ih h (DJ_recv hJ hn) ha
  | wait x hn _ ih => intro h hJ ha; exact ih h (DJ_wait hJ hn x) ha
  | @publish s fs S k evs hn _ ih =>
    intro h hJ ha
    have hk : DJ k (h ++ [.publish S]) := by
      cases s with
      | pub S' k' => simp only [dNext, DAct.publish.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; exact hJ _
      | wal c S' pend begun =>
        cases hw : walNext c <;> simp only [dNext, hw] at hn <;> (repeat' split at hn) <;> simp_all
      | _ => simp [dNext] at hn
    simpa using ih (h ++ [.publish S]) hk (dacked_snoc ha (by intro p S b he; cases he))
  | @deliver s fs p S k evs hn _ ih =>
    intro h hJ ha
    cases s with
    | reply p' S' k' =>
      simp only [dNext, DAct.deliver.injEq] at hn
      obtain ⟨hp, hS, hk'⟩ := hn
      subst hp hS hk'
      obtain ⟨hb, hk⟩ := hJ
      simpa using ih (h ++ [.deliver p' S']) (hk _)
        (dacked_snoc ha (by intro p₁ S₁ b he hb₁; cases he; exact hb b hb₁))
    | wal c S' pend begun =>
      cases hw : walNext c <;> simp only [dNext, hw] at hn <;> (repeat' split at hn) <;> simp_all
    | _ => simp [dNext] at hn
  | @refuse s fs r k evs hn _ ih =>
    intro h hJ ha
    have hk : DJ k (h ++ [.refuse r]) := by
      cases s with
      | refuse r' k' => simp only [dNext, DAct.refuse.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; exact hJ _
      | wal c S' pend begun =>
        cases hw : walNext c <;> simp only [dNext, hw] at hn <;> (repeat' split at hn) <;> simp_all
        all_goals (obtain ⟨-, rfl⟩ := hn; simp [DJ])
      | _ => simp [dNext] at hn
    simpa using ih (h ++ [.refuse r]) hk (dacked_snoc ha (by intro p S b he; cases he))
  | done => intro h _ ha; exact dacked_snoc ha (by intro p S b he; cases he)
  | cut => intro h _ ha; simpa using ha

/-! ## The snapshots -/

theorem lastSnap_snoc (h : List DEv) (e : DEv) :
    lastSnap (h ++ [e]) = match e with | .publish S | .deliver _ S => some S | _ => lastSnap h := by
  unfold lastSnap; rw [List.foldl_append]; cases e <;> rfl

theorem after_ok {mk : Nat → Req → Snap → Plan} (hm : MkOK mk) {S : Snap} (h : SnapOK S) {p : Plan}
    (hp : ∃ now req, p = mk now req S) : SnapOK (S.after p) := by
  obtain ⟨now, req, rfl⟩ := hp
  cases hs : S.st with
  | ok st =>
    unfold Snap.after
    split
    · exact extendBy_ok h hs _
    · exact h
  | error e =>
    unfold Snap.after
    rw [hm now req S e hs]
    exact h

/-- What the trace says about its snapshots (the conclusion of `daemon_snaps`). -/
def SnapTrace (mk : Nat → Req → Snap → Plan) (h : List DEv) : Prop :=
  (∀ pre S post, h = pre ++ .publish S :: post → ∃ co cl, S = Snap.boot co cl) ∧
  (∀ pre p S post, h = pre ++ .deliver p S :: post →
    ∃ S0, lastSnap pre = some S0 ∧ S = S0.after p ∧ (∃ now req, p = mk now req S0)) ∧
  (∀ pre S post, (h = pre ++ .publish S :: post ∨ ∃ p, h = pre ++ .deliver p S :: post) → SnapOK S)

theorem split_snoc {α} {h pre post : List α} {e x : α} (hs : h ++ [e] = pre ++ x :: post) :
    (post = [] ∧ pre = h ∧ x = e) ∨ ∃ post', post = post' ++ [e] ∧ h = pre ++ x :: post' := by
  rcases List.eq_nil_or_concat post with rfl | ⟨post', y, rfl⟩
  · obtain ⟨rfl, hx⟩ := List.append_inj' hs rfl
    exact .inl ⟨rfl, rfl, by simpa using hx.symm⟩
  · have hs' : h ++ [e] = (pre ++ x :: post') ++ [y] := by simpa using hs
    obtain ⟨h1, h2⟩ := List.append_inj' hs' rfl
    simp at h2; subst h2
    exact .inr ⟨post', by simp, h1⟩

theorem snapTrace_snoc {mk h e} (hq : SnapTrace mk h)
    (h1 : ∀ S, e = .publish S → ∃ co cl, S = Snap.boot co cl)
    (h2 : ∀ p S, e = .deliver p S → ∃ S0, lastSnap h = some S0 ∧ S = S0.after p ∧ (∃ now req, p = mk now req S0))
    (h3 : ∀ S, (e = .publish S ∨ ∃ p, e = .deliver p S) → SnapOK S) : SnapTrace mk (h ++ [e]) := by
  obtain ⟨q1, q2, q3⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · intro pre S post hs
    rcases split_snoc hs with ⟨-, -, hx⟩ | ⟨post', -, hh⟩
    · exact h1 S hx.symm
    · exact q1 pre S post' hh
  · intro pre p S post hs
    rcases split_snoc hs with ⟨-, rfl, hx⟩ | ⟨post', -, hh⟩
    · exact h2 p S hx.symm
    · exact q2 pre p S post' hh
  · intro pre S post hs
    rcases hs with hs | ⟨p, hs⟩
    · rcases split_snoc hs with ⟨-, -, hx⟩ | ⟨post', -, hh⟩
      · exact h3 S (.inl hx.symm)
      · exact q3 pre S post' (.inl hh)
    · rcases split_snoc hs with ⟨-, -, hx⟩ | ⟨post', -, hh⟩
      · exact h3 S (.inr ⟨p, hx.symm⟩)
      · exact q3 pre S post' (.inr ⟨p, hh⟩)

/-- The invariant: the state's snapshot is the trace's last one, it is
`SnapOK`, and the pending plan was made on it. -/
def DM (mk : Nat → Req → Snap → Plan) : DState → List DEv → Prop
  | .wal _ S pend _, h => S = lastSnap h ∧ (∀ S0, S = some S0 → SnapOK S0) ∧
      (∀ p S0, pend = some p → S = some S0 → ∃ now req, p = mk now req S0)
  | .pub S k, _ => (∃ co cl, S = Snap.boot co cl) ∧ ∀ h', lastSnap h' = some S → DM mk k h'
  | .reply p S k, h => (∃ S0, lastSnap h = some S0 ∧ SnapOK S0 ∧ S = S0.after p ∧ ∃ now req, p = mk now req S0) ∧
      ∀ h', lastSnap h' = some S → DM mk k h'
  | .refuse _ k, h => ∀ h', lastSnap h' = lastSnap h → DM mk k h'
  | .stopped _, _ => True

theorem snoc_obs {mk h} (hq : SnapTrace mk h) (o : Obs) : SnapTrace mk (h ++ [.obs o]) :=
  snapTrace_snoc hq (by intro _ he; cases he) (by intro _ _ he; cases he)
    (by intro _ he; rcases he with he | ⟨_, he⟩ <;> cases he)

theorem lastSnap_obs (h : List DEv) (o : Obs) : lastSnap (h ++ [.obs o]) = lastSnap h := lastSnap_snoc h _

theorem DM_call {mk s x k r h} (hM : DM mk s h) (hn : dNext mk s = .call x k) : DM mk (k r) h := by
  cases s with
  | wal c S pend begun =>
    cases hw : walNext c with
    | call x' k' => simp only [dNext, hw, DAct.call.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; exact hM
    | emit o k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | recv k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | stop => simp [dNext, hw] at hn
  | _ => simp [dNext] at hn

theorem DM_emit {mk s o k h} (hm : MkOK mk) (hM : DM mk s h) (hn : dNext mk s = .emit o k) :
    DM mk k (h ++ [.obs o]) := by
  cases s with
  | wal c S pend begun =>
    obtain ⟨hS, hok, hp⟩ := hM
    cases hw : walNext c with
    | call x' k' => simp [dNext, hw] at hn
    | emit o' k' =>
      cases o' with
      | recovered o₁ r₁ =>
        cases hl : loadedOf c with
        | none => simp [dNext, hw, hl] at hn; obtain ⟨rfl, rfl⟩ := hn; trivial
        | some x =>
          obtain ⟨co, cl⟩ := x
          simp [dNext, hw, hl] at hn; obtain ⟨rfl, rfl⟩ := hn
          refine ⟨⟨co, cl, rfl⟩, fun h' hh' => ⟨hh'.symm, ?_, ?_⟩⟩
          · intro S0 e; cases e; exact boot_ok co cl
          · intro p S0 e; cases e
      | begin b =>
        simp [dNext, hw] at hn; obtain ⟨rfl, rfl⟩ := hn
        exact ⟨by rw [lastSnap_obs]; exact hS, hok, hp⟩
      | ack =>
        simp only [dNext, hw] at hn
        split at hn
        · rename_i p S0
          simp only [DAct.emit.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
          have hok0 := hok S0 rfl
          have hp0 := hp p S0 rfl rfl
          refine ⟨⟨S0, by rw [lastSnap_obs, ← hS], hok0, rfl, hp0⟩, fun h' hh' => ⟨hh'.symm, ?_, ?_⟩⟩
          · intro S1 e; cases e; exact after_ok hm hok0 hp0
          · intro p' S1 e; cases e
        · simp only [DAct.emit.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
          exact ⟨by rw [lastSnap_obs]; exact hS, hok, by intro p S0 e; cases e⟩
    | recv k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | stop => simp [dNext, hw] at hn
  | _ => simp [dNext] at hn

theorem DM_recv {mk s b k h} (hM : DM mk s h) (hn : dNext mk s = .recv b k) : DM mk k h := by
  cases s with
  | wal c S pend begun =>
    cases hw : walNext c with
    | call x' k' => simp [dNext, hw] at hn
    | emit o k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | recv k' =>
      cases S with
      | none => simp [dNext, hw] at hn
      | some S0 =>
        cases pend with
        | none => simp [dNext, hw] at hn
        | some p =>
          cases begun
          · simp only [dNext, hw] at hn
            split at hn
            · simp only [DAct.recv.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; exact hM
            · simp at hn
          · simp [dNext, hw] at hn
    | stop => simp [dNext, hw] at hn
  | _ => simp [dNext] at hn

theorem DM_wait {mk s k h} (hM : DM mk s h) (hn : dNext mk s = .wait k) (x : Nat × Req) : DM mk (k x) h := by
  cases s with
  | wal c S pend begun =>
    obtain ⟨hS, hok, hp⟩ := hM
    cases hw : walNext c with
    | call x' k' => simp [dNext, hw] at hn
    | emit o k' => simp only [dNext, hw] at hn; (repeat' split at hn) <;> simp_all
    | recv k' =>
      cases S with
      | none => simp [dNext, hw] at hn
      | some S0 =>
        cases pend with
        | some p => cases begun <;> simp [dNext, hw] at hn <;> (split at hn <;> simp at hn)
        | none =>
          simp only [dNext, hw, DAct.wait.injEq] at hn; subst hn
          have hok0 := hok S0 rfl
          show DM mk (match (mk x.1 x.2 S0).batch with | none => _ | some _ => _) h
          split
          · rename_i hb
            refine ⟨⟨S0, hS.symm, hok0, by simp [Snap.after, hb], x.1, x.2, rfl⟩, fun h' hh' => ⟨hh'.symm, ?_, ?_⟩⟩
            · intro S1 e; cases e; exact hok0
            · intro p S1 e; cases e
          · exact ⟨hS, hok, by intro p S1 e e'; cases e; cases e'; exact ⟨x.1, x.2, rfl⟩⟩
    | stop => simp [dNext, hw] at hn
  | _ => simp [dNext] at hn

theorem dsnaps_run {mk s fs evs} (hm : MkOK mk) (hr : DRun mk s fs evs) :
    ∀ h, DM mk s h → SnapTrace mk h → SnapTrace mk (h ++ evs) := by
  induction hr with
  | call hn _ _ ih => intro h hM hq; exact ih h (DM_call hM hn) hq
  | @emit s fs o k evs hn _ ih =>
    intro h hM hq
    have := ih (h ++ [.obs o]) (DM_emit hm hM hn) (snoc_obs hq o)
    rwa [List.append_assoc, List.singleton_append] at this
  | recv hn _ ih => intro h hM hq; exact ih h (DM_recv hM hn) hq
  | wait x hn _ ih => intro h hM hq; exact ih h (DM_wait hM hn x) hq
  | @publish s fs S k evs hn _ ih =>
    intro h hM hq
    cases s with
    | pub S' k' =>
      simp only [dNext, DAct.publish.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
      obtain ⟨⟨co, cl, rfl⟩, hk⟩ := hM
      have hq' := snapTrace_snoc (e := .publish (Snap.boot co cl)) hq (by intro S he; cases he; exact ⟨co, cl, rfl⟩) (by intro _ _ he; cases he)
        (by intro S he; rcases he with he | ⟨_, he⟩ <;> cases he; exact boot_ok co cl)
      have := ih _ (hk _ (by rw [lastSnap_snoc])) hq'
      rwa [List.append_assoc, List.singleton_append] at this
    | wal c S' pend begun =>
      cases hw : walNext c <;> simp only [dNext, hw] at hn <;> (repeat' split at hn) <;> simp_all
    | _ => simp [dNext] at hn
  | @deliver s fs p S k evs hn _ ih =>
    intro h hM hq
    cases s with
    | reply p' S' k' =>
      simp only [dNext, DAct.deliver.injEq] at hn
      obtain ⟨hp, hS, hk'⟩ := hn
      subst hp hS hk'
      obtain ⟨⟨S0, hl, hok0, he, hp0⟩, hk⟩ := hM
      have hq' := snapTrace_snoc (e := .deliver p' S') hq (by intro S he; cases he)
        (by intro _ _ e; cases e; exact ⟨S0, hl, he, hp0⟩)
        (by intro S e; rcases e with e | ⟨_, e⟩ <;> cases e; rw [he]; exact after_ok hm hok0 hp0)
      have := ih _ (hk _ (by rw [lastSnap_snoc])) hq'
      rwa [List.append_assoc, List.singleton_append] at this
    | wal c S' pend begun =>
      cases hw : walNext c <;> simp only [dNext, hw] at hn <;> (repeat' split at hn) <;> simp_all
    | _ => simp [dNext] at hn
  | @refuse s fs r k evs hn _ ih =>
    intro h hM hq
    have hq' := snapTrace_snoc (e := .refuse r) hq (by intro _ he; cases he) (by intro _ _ he; cases he)
      (by intro _ he; rcases he with he | ⟨_, he⟩ <;> cases he)
    have hl : lastSnap (h ++ [.refuse r]) = lastSnap h := lastSnap_snoc h _
    cases s with
    | refuse r' k' =>
      simp only [dNext, DAct.refuse.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
      have := ih _ (hM _ hl) hq'
      rwa [List.append_assoc, List.singleton_append] at this
    | wal c S' pend begun =>
      obtain ⟨hS, hok, -⟩ := hM
      cases hw : walNext c <;> simp only [dNext, hw] at hn <;> (repeat' split at hn) <;> simp_all
      obtain ⟨-, rfl⟩ := hn
      have := ih _ ⟨by rw [hl], fun S0 e => hok S0 e, by intro p S0 e; cases e⟩ hq'
      rwa [List.append_assoc, List.singleton_append] at this
    | _ => simp [dNext] at hn
  | done =>
    intro h _ hq
    exact snapTrace_snoc hq (by intro _ he; cases he) (by intro _ _ he; cases he)
      (by intro _ he; rcases he with he | ⟨_, he⟩ <;> cases he)
  | cut => intro h _ hq; simpa using hq

/-! ## Statements: the daemon -/

/-- **The daemon runs the store protocol.** -/
theorem daemon_run {mk fs evs} (h : DRun mk dInit fs evs) :
    ∃ c fs', Crash.Run .bootO fs (dObs evs) c fs' :=
  drun_run h

/-- **Replies come after acknowledgements.** -/
theorem daemon_acked {mk fs evs} (h : DRun mk dInit fs evs) :
    ∀ pre p S post b, evs = pre ++ .deliver p S :: post → p.batch = some b →
      ∃ pre', pre = pre' ++ [.obs (.begin b), .obs .ack] := by
  have := dacked_run h [] (by simp [dInit, DJ]) (by intro pre p S post b he; simp at he)
  simpa [DAcked] using this

/-- **The snapshots are a cache of the durable log.** The first snapshot is
the load of what recovery reported; each delivery publishes the previous
snapshot after the delivered plan (extended by its batch, if any), and that
plan was made on the previous snapshot; every snapshot is `SnapOK`. -/
theorem daemon_snaps {mk fs evs} (hm : MkOK mk) (h : DRun mk dInit fs evs) :
    (∀ pre S post, evs = pre ++ .publish S :: post → ∃ co cl, S = Snap.boot co cl) ∧
    (∀ pre p S post, evs = pre ++ .deliver p S :: post →
      ∃ S0, lastSnap pre = some S0 ∧ S = S0.after p ∧ (∃ now req, p = mk now req S0)) ∧
    (∀ pre S post, (evs = pre ++ .publish S :: post ∨ ∃ p, evs = pre ++ .deliver p S :: post) → SnapOK S) := by
  have := dsnaps_run hm h [] (by simp [dInit, DM, lastSnap]) (by
    refine ⟨?_, ?_, ?_⟩ <;> intro pre <;> simp)
  simpa [SnapTrace] using this

/-- A restart that recovers the cache's bytes followed by whole frames
rebuilds the cache's state extended by those frames (the cache's state
itself when there are none). -/
theorem restart_extends {S : Snap} (h : SnapOK S) {st : FState} (hs : S.st = .ok st) (xs ys : List Bytes) :
    FState.load (S.o ++ frames xs) (S.l ++ frames ys) = st.extend xs ys :=
  load_append (h ▸ hs) xs ys

theorem extend_nil (st : FState) : st.extend [] [] = .ok st := by
  simp [FState.extend, List.foldlM, List.mapM]
  rfl

end Mochi.Remote
