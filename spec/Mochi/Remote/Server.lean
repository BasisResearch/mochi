import Mochi.Remote.Wire
import Mochi.Crash.Cli
import Mochi.Forge.Fast
import Mochi.Search.Cli

/-!
# What `mochid` and a remote `mochi` client decide (C18)

Pure functions; the shells (`spec/Mochid.lean`, the remote commands in
`spec/Main.lean`) only move bytes.

**Server.** `plan now ck req o l` is everything `mochid` does with a request,
on the store files `o`/`l` its boot reported (and the checkpoint `ck`, for the
forge's fast path): the batch to append through the store protocol, the
messages it performs itself (`server`: the event log lines), and the reply.
An agent command is the local `mochi` command's core, `Agent.runA`, with the
server's clock: its batch is exactly the batch `mochi` would append, its
event lines are performed on the server, and every other message (stdout,
stderr, workspace writes, the exit code) goes back to the client
(`Remote/Proof.lean`: `remote_eq_local`).

**Pull.** A client's store is a prefix of the server's when it has not landed
locally. The client sends its objects' length and hash and its log
(`pullReq`); the server replies with the rest of both files if the client's
log is a prefix of its own and the hash matches the same-length prefix of its
objects (`pullReply`); the client checks that the result loads before it
appends it as one batch (`pullApply`). A clone is a pull into an empty store.

**Client check.** A client performs a reply's messages only if each is a
message (stdout, stderr, the exit code) or a write, directory or removal under
the command's own workspace directory, with no `..` (`clientOk`).
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-! ## The server -/

structure Plan where
  batch : Option Crash.Batch
  server : List Action
  reply : Resp

/-- **Which branch a refresh took**, for the daemon's journal (C27-R-itemscost).
Read off the plan the daemon already holds, so it costs one walk of the action
list, needs no change to the planner, and changes no statement.

A refresh never appends to the store: it snapshots the workspace only to build
its report (`reportAfterK`), and what it emits is writes under the workspace.
So the branches are told apart by how they end:

* `report` -- its own edits conflict with main, so it printed the sides and
  exited `exitFlagged` (`Hot.refreshOnFIK`'s `r.conflicts` branch);
* `moved` -- it wrote the workspace's base file and exited `exitOk`, i.e. it
  moved the workspace, whether by `syncActs` with no edits or keeping them;
* `refuse` -- it refused before writing anything (a conflicted base with edits,
  reads that main has changed, a snapshot that would not append).

`moved` covers both of the moving branches: they differ only in the text and
JSON keys of their reply, and matching on those from here would couple the
shell to the reply's shape. The three labels are the three cost regimes: a
refusal still pays `undecided` at the base and at the head, a move pays those
and the view renders, and a report pays the snapshot and the per-conflict
work. -/
def refreshBranch (p : Plan) : String :=
  let acts := p.server ++ (match p.reply with | .acts a => a | _ => [])
  let exits := acts.filterMap fun a => match a with | .exit n => some n | _ => none
  let wroteBase := acts.any fun a => match a with
    | .write f _ => (Mochi.Impl.Cli.splitPath f).contains ".mochi"
    | _ => false
  if exits.contains Mochi.Impl.Agent.exitFlagged then "report"
  else if wroteBase && exits.contains Mochi.Impl.Agent.exitOk then "moved"
  else "refuse"

/-- Messages the server performs itself: the event log lines. -/
def serverSide : Action → Bool
  | .appendAfter .. => true
  | _ => false

def clientSide (a : Action) : Bool := !serverSide a

/-- An agent command, as `mochi` runs it locally (`Main.agent`: `batchOf` of
`runA`), split between the server and the client. -/
def agentPlan (now : Nat) (cmd : ACmd) (inp : Input) (o l : Bytes) : Plan :=
  let (b, msgs) := Crash.batchOf (runA cmd { inp with now := now } o l)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

/-- The server's answer to a pull. -/
def pullReply (n : Nat) (h log : Bytes) (co cl : Bytes) : Resp :=
  if log.isPrefixOf cl && decide (n ≤ co.length) && objHash (co.take n) == h then
    .store (co.drop n) (cl.drop log.length)
  else .fail "the local store has changes the remote does not (it is not a prefix of the remote's); clone again\n"

/-- A forge query, as `mochi forge` answers it (`Main.forge`): through the
checkpoint without the objects first, with them if asked. -/
def forgeActs (q : Forge.Api.Query) (ck o l : Bytes) : List Action :=
  let acts := match Forge.Fast.serveC q ck l none with
    | [.needObjects] => Forge.Fast.serveC q ck l (some o)
    | acts => acts
  acts.filterMap fun a => match a with | .act x => some x | _ => none

def plan (now : Nat) (ck : Bytes) : Req → Bytes → Bytes → Plan
  | .agent cmd inp, o, l => agentPlan now cmd inp o l
  | .pull n h log, o, l => ⟨none, [], pullReply n h log o l⟩
  | .forge q, o, l => ⟨none, [], .acts (forgeActs q ck o l)⟩
  | .search a, o, l => ⟨none, [], .acts (Search.run a o l)⟩

/-- What `mochid` does with request bytes: refuse what does not decode. -/
def planBytes (now : Nat) (ck : Bytes) (req : Bytes) (o l : Bytes) : Plan :=
  match decodeReq req with
  | some r => plan now ck r o l
  | none => ⟨none, [], .fail (refuseReq req)⟩

/-- The reply when the batch could not be made durable: nothing changed. -/
def notDurable : Resp := .fail "the change could not be made durable on the server; nothing was changed\n"

/-! ## The client -/

def pullReq (lo ll : Bytes) : Req := .pull lo.length (objHash lo) ll

/-- Count of records in a log suffix, for the message. -/
def pullApply (lo ll : Bytes) : Resp → Option Crash.Batch × List Action
  | .store so sl =>
    if so.isEmpty && sl.isEmpty then (none, [say "already up to date\n"])
    else if Crash.valid so = so ∧ Crash.valid sl = sl then
      match FState.load (lo ++ so) (ll ++ sl) with
      | .ok _ => (some ⟨readLog so, readLog sl⟩, [say s!"pulled {(readLog sl).length} records\n"])
      | .error e => (none, [.err s!"refusing the remote's store: {e}\n", .exit exitFailed])
    else (none, [.err "refusing the remote's store: torn frames\n", .exit exitFailed])
  | .fail m => (none, [.err m, .exit exitFailed])
  | .acts _ => (none, [.err "unexpected reply from the remote\n", .exit exitFailed])

/-- A pull's second process: append the reply if the store is still the one
the request was made from (the shell holds the store lock throughout). -/
def pullMake (co cl : Bytes) (r : Resp) (co' cl' : Bytes) : Option Crash.Batch × List Action :=
  if co' = co ∧ cl' = cl then pullApply co cl r
  else (none, [.err "the local store changed during the pull; nothing was changed\n", .exit exitFailed])

/-- `p` is the directory `dir` or under it, and has no `..` component. -/
def underOk (dir p : String) : Bool :=
  (p == dir || p.startsWith (dir ++ "/")) && !(splitPath p).contains ".."

/-- A reply's messages a client may perform for `cmd`. -/
def clientOk (cmd : ACmd) (msgs : List Action) : Bool :=
  msgs.all fun a => match a, cmd.dir? with
    | .out _, _ | .err _, _ | .exit _, _ => true
    | .mkdir d, some dir | .rmtree d, some dir | .write d _, some dir =>
      !(splitPath dir).contains ".." && underOk dir d
    | _, _ => false

/-- What the client does with a reply to an agent command. -/
def clientActs (cmd : ACmd) : Option Resp → List Action
  | some (.acts msgs) =>
    if clientOk cmd msgs then msgs
    else [.err "refusing the remote's reply: it writes outside the workspace\n", .exit exitFailed]
  | some (.fail m) => [.err m, .exit exitFailed]
  | some (.store ..) => [.err "unexpected reply from the remote\n", .exit exitFailed]
  | none => [.err "malformed reply from the remote (is it the same protocol version?)\n", .exit exitFailed]

/-- What the client does with a reply to a read (`mochi search --remote`):
print it, never write a file. -/
def readActs : Option Resp → List Action
  | some (.acts msgs) =>
    if msgs.all (fun a => match a with | .out _ | .err _ | .exit _ => true | _ => false) then msgs
    else [.err "refusing the remote's reply: a read does not write files\n", .exit exitFailed]
  | some (.fail m) => [.err m, .exit exitFailed]
  | some (.store ..) => [.err "unexpected reply from the remote\n", .exit exitFailed]
  | none => [.err "malformed reply from the remote (is it the same protocol version?)\n", .exit exitFailed]

/-! ## `--remote URL` and the remote's endpoint -/

/-- Take `--remote URL` out of the arguments. -/
def takeRemote : List String → Option String × List String
  | "--remote" :: u :: r => let (_, r') := takeRemote r; (some u, r')
  | x :: r => let (u, r') := takeRemote r; (u, x :: r')
  | [] => (none, [])

/-- The protocol endpoint of a remote given by its base URL. -/
def endpoint (url : String) : String :=
  (if url.endsWith "/" then url.dropEnd 1 |>.toString else url) ++ "/api/v1"

/-- The endpoint for requests that only read (pull, clone). -/
def readEndpoint (url : String) : String := endpoint url ++ "/read"

def remoteFile : String := ".mochi/remote"

#guard takeRemote ["land", "--remote", "https://x", "a"] == (some "https://x", ["land", "a"])
#guard endpoint "https://mochi.kirancodes.me/" == "https://mochi.kirancodes.me/api/v1"
#guard clientOk (.land "alice" none "" [] true) [.out [], .write "ws/alice/.mochi/base" [], .mkdir "ws/alice/", .exit 0]
#guard !clientOk (.land "alice" none "" [] true) [.write "ws/alicex/f" []]
#guard !clientOk (.land "alice" none "" [] true) [.write "ws/alice/../../etc/x" []]
#guard !clientOk (.conflicts true) [.write "x" []]
#guard !clientOk (.land "alice" none "" [] true) [.appendAfter ".mochi/events.jsonl" []]

end Mochi.Remote
