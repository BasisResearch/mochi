import Mochi.Remote.Proc

/-!
# Remote commands are local commands (C18)

* `remote_eq_local`: for an agent command (`land`, `resolve`, `conflicts`,
  `workspace new`, ...), what `mochid` does with the client's request is what
  the local `mochi` process does (`Main.agent`: `batchOf` of `Agent.runA`) with
  the same input and clock: the same batch through the store protocol, so
  the same store files and every theorem about them (`land_store`,
  `reportData_spec`, `agent_twin`, ...), the same event lines in the same
  order on the server, and, after the reply's round trip, exactly the rest of
  the local messages in order on the client.
* `client_performs`: a client that receives that reply performs exactly those
  messages, when they stay inside the command's workspace (`clientOk`).
* `remote_effect`: in a model where the server's files, the client's files and
  the client's output are separate (`World`), performing the server's and the
  client's halves has the same effect as performing the local messages.
* `pull_eq`: a pull's reply makes the client's files the server's, given no
  hash collision between the client's objects and the server's prefix;
  `pullApply_batch`: the batch the client appends is exactly the reply's
  bytes, and the result loads.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-! ## Remote = local -/

/-- What the local `mochi` process does for an agent command (`Main.agent`). -/
def localRun (cmd : ACmd) (inp : Input) (o l : Bytes) : Option Crash.Batch × List Action :=
  Crash.batchOf (runA cmd inp o l)

theorem remote_eq_local (now : Nat) (ck : Bytes) (cmd : ACmd) (inp : Input) (o l : Bytes) :
    let loc := localRun cmd { inp with now := now } o l
    let p := planBytes now ck (encodeReq (.agent cmd inp)) o l
    p.batch = loc.1 ∧ p.server = loc.2.filter serverSide ∧
      decodeResp (encodeResp p.reply) = some (.acts (loc.2.filter clientSide)) := by
  simp [planBytes, decodeReq_encodeReq, plan, agentPlan, localRun, decodeResp_encodeResp]

theorem client_performs (now : Nat) (ck : Bytes) (cmd : ACmd) (inp : Input) (o l : Bytes)
    (hok : clientOk cmd ((localRun cmd { inp with now := now } o l).2.filter clientSide) = true) :
    clientActs cmd (decodeResp (encodeResp (planBytes now ck (encodeReq (.agent cmd inp)) o l).reply)) =
      (localRun cmd { inp with now := now } o l).2.filter clientSide := by
  rw [(remote_eq_local now ck cmd inp o l).2.2]
  simp [clientActs, hok]

/-! ## The effect, in a model with two machines -/

abbrev Files := String → Option Bytes

/-- The server's files outside the store: the event log. -/
def srvStep (a : Action) (f : Files) : Files :=
  match a with
  | .appendAfter g b => fun x => if x = g then some ((f g).getD [] ++ b) else f x
  | _ => f

structure Cli where
  files : Files
  out : Bytes
  err : String

/-- The client's files and output. `mkdir`, `exit` and store appends (the
batch's, carried out by the store protocol) do not change them. -/
def cliStep (a : Action) (c : Cli) : Cli :=
  match a with
  | .out b => { c with out := c.out ++ b }
  | .err m => { c with err := c.err ++ m }
  | .write g b => { c with files := fun x => if x = g then some b else c.files x }
  | .rmtree d => { c with files := fun x => if x = d ∨ x.startsWith (d ++ "/") then none else c.files x }
  | _ => c

structure World where
  srv : Files
  cli : Cli

def World.step (w : World) (a : Action) : World := ⟨srvStep a w.srv, cliStep a w.cli⟩

theorem srvStep_client {a : Action} (h : serverSide a = false) (f : Files) : srvStep a f = f := by
  cases a <;> simp_all [serverSide, srvStep]

theorem cliStep_server {a : Action} (h : serverSide a = true) (c : Cli) : cliStep a c = c := by
  cases a <;> simp_all [serverSide, cliStep]

theorem split_effect : ∀ (msgs : List Action) (w : World),
    msgs.foldl World.step w =
      ⟨(msgs.filter serverSide).foldl (fun f a => srvStep a f) w.srv,
       (msgs.filter clientSide).foldl (fun c a => cliStep a c) w.cli⟩
  | [], _ => rfl
  | a :: msgs, w => by
    rw [List.foldl_cons, split_effect msgs]
    cases h : serverSide a
    · simp [h, clientSide, World.step, srvStep_client h]
    · simp [h, clientSide, World.step, cliStep_server h]

/-- **The remote system's effect is the local one.** The server performs the
plan's messages on its files, the client the reply's on its own; together
that is what the local process's messages do. -/
theorem remote_effect (now : Nat) (ck : Bytes) (cmd : ACmd) (inp : Input) (o l : Bytes) (w : World)
    (hok : clientOk cmd ((localRun cmd { inp with now := now } o l).2.filter clientSide) = true) :
    let p := planBytes now ck (encodeReq (.agent cmd inp)) o l
    (⟨p.server.foldl (fun f a => srvStep a f) w.srv,
      (clientActs cmd (decodeResp (encodeResp p.reply))).foldl (fun c a => cliStep a c) w.cli⟩ : World) =
      (localRun cmd { inp with now := now } o l).2.foldl World.step w := by
  intro p
  rw [client_performs now ck cmd inp o l hok, split_effect, (remote_eq_local now ck cmd inp o l).2.1]

/-! ## Pull and clone -/

theorem pullReply_spec {n : Nat} {h log co cl so sl : Bytes} (hr : pullReply n h log co cl = .store so sl) :
    log ++ sl = cl ∧ co.take n ++ so = co ∧ objHash (co.take n) = h := by
  unfold pullReply at hr
  split at hr
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hp, -⟩, hh⟩ := hc
    cases hr
    obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 hp
    exact ⟨by simp, List.take_append_drop _ _, hh⟩
  · cases hr

/-- **Pull makes the client's store the server's**, given that the client's
objects do not collide (under `objHash`) with the server's prefix of the same
length. -/
theorem pull_eq {lo ll co cl so sl : Bytes}
    (hr : pullReply lo.length (objHash lo) ll co cl = .store so sl)
    (hc : objHash (co.take lo.length) = objHash lo → co.take lo.length = lo) :
    lo ++ so = co ∧ ll ++ sl = cl := by
  obtain ⟨h1, h2, h3⟩ := pullReply_spec hr
  exact ⟨by rw [← hc h3]; exact h2, h1⟩

theorem frames_readLog_of_valid {b : Bytes} (h : Crash.valid b = b) : frames (readLog b) = b := h

/-- The batch a client appends after a pull is exactly the reply's bytes,
and the store it produces loads. -/
theorem pullApply_batch {lo ll : Bytes} {r : Resp} {b : Crash.Batch} {msgs : List Action}
    (h : pullApply lo ll r = (some b, msgs)) :
    ∃ so sl, r = .store so sl ∧ frames b.objs = so ∧ frames b.recs = sl ∧
      ∃ st, FState.load (lo ++ so) (ll ++ sl) = .ok st := by
  cases r with
  | store so sl =>
    simp only [pullApply] at h
    split at h
    · simp at h
    split at h
    · rename_i hv
      split at h
      · rename_i st hl
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨so, sl, rfl, hv.1, hv.2, st, hl⟩
      · simp at h
    · simp at h
  | fail m => simp [pullApply] at h
  | acts _ => simp [pullApply] at h

end Mochi.Remote
