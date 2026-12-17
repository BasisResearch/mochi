import Mochi.Impl.Agent.Cli
import Mochi.Forge.Api

/-!
# The remote protocol on the wire (C18)

What a `mochi` client sends to `mochid` and what it gets back, as typed values
with byte encodings built from the proved codecs of `Impl/Codec.lean` (as
`Forge/Wire.lean` does for forge answers, but binary: workspace files are raw
bytes, and a clone carries the whole store).

* `Req.agent cmd inp`: run the agent command `cmd` (`workspace new`, `land`,
  `conflicts`, `resolve`, ...) with what the client's shell read for it (the
  workspace walk, its `.mochi/base` and `.mochi/reads`, the capture's barrier
  mark, and C17's gate inputs `.mochi/pinned`, `.mochi/facts` and the
  workspace's `.mochi/facts`).
* `Req.pull n h log`: the store after the client's: the client's objects file
  has length `n` and hash `h`, its log is `log` (a clone is a pull from empty).
* `Req.forge q`: a forge query.

* `Resp.acts msgs`: the client's half of the command's messages, in order
  (stdout, stderr, workspace writes, the exit code).
* `Resp.store o l`: the bytes to append to the client's objects and log.
* `Resp.fail m`: refused; nothing changed.

`decodeReq_encodeReq`, `decodeResp_encodeResp`: decoding what was encoded
gives back exactly the value (`Codec.decode_encode`): the encoding loses
nothing and adds nothing. `encodeReq_inj`, `encodeResp_inj`: different values
have different encodings.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Api

deriving instance DecidableEq for Action
deriving instance DecidableEq for ACmd

inductive Req where
  | agent (cmd : ACmd) (inp : Input)
  | pull (objLen : Nat) (objHash : Bytes) (log : Bytes)
  | forge (q : Query)
  /-- `mochi search ARGS` (C18 daemon) -/
  | search (args : List String)

inductive Resp where
  | acts (msgs : List Action)
  | store (objs log : Bytes)
  | fail (msg : String)
  deriving DecidableEq

/-! ## Codecs

Each sum type is a tag (`Codec.nat`) followed by its fields' codecs; the law
follows from the fields' laws. -/

namespace C
open Codec

abbrev path : Codec (List String) := list string
abbrev file : Codec (List String × Bytes) := prod path bytes

def query : Codec Query where
  enc
    | .changes => encNat 0
    | .files => encNat 1
    | .conflicts => encNat 2
    | .blame p => encNat 3 ++ string.enc p
    | .bundle => encNat 4
    | .tree d => encNat 5 ++ string.enc d
    | .history p => encNat 6 ++ string.enc p
    | .change i => encNat 7 ++ nat.enc i
    | .search n => encNat 8 ++ string.enc n
    | .histories => encNat 9
    | .raw p => encNat 10 ++ string.enc p
    | .raws => encNat 11
  dec b := do
    let (t, r) ← decNat b
    match t with
    | 0 => pure (.changes, r)
    | 1 => pure (.files, r)
    | 2 => pure (.conflicts, r)
    | 3 => do let (p, r) ← string.dec r; pure (.blame p, r)
    | 4 => pure (.bundle, r)
    | 5 => do let (d, r) ← string.dec r; pure (.tree d, r)
    | 6 => do let (p, r) ← string.dec r; pure (.history p, r)
    | 7 => do let (i, r) ← nat.dec r; pure (.change i, r)
    | 8 => do let (n, r) ← string.dec r; pure (.search n, r)
    | 9 => pure (.histories, r)
    | 10 => do let (p, r) ← string.dec r; pure (.raw p, r)
    | 11 => pure (.raws, r)
    | _ => none
  dec_enc q rest := by
    cases q <;> simp [List.append_assoc, decNat_encNat, string.dec_enc, nat.dec_enc]

def acmd : Codec ACmd where
  enc
    | .wsNew n b j => encNat 0 ++ string.enc n ++ (option nat).enc b ++ bool.enc j
    | .wsRm n j => encNat 1 ++ string.enc n ++ bool.enc j
    | .land ws ag it rd j => encNat 2 ++ string.enc ws ++ (option string).enc ag ++ string.enc it ++
        (list path).enc rd ++ bool.enc j
    | .resolve ids ws it rd j => encNat 3 ++ (list string).enc ids ++ string.enc ws ++ string.enc it ++
        (list path).enc rd ++ bool.enc j
    | .conflicts j => encNat 4 ++ bool.enc j
    | .obligations j => encNat 5 ++ bool.enc j
    | .claim o ws j => encNat 6 ++ string.enc o ++ string.enc ws ++ bool.enc j
    | .release o ws j => encNat 7 ++ string.enc o ++ string.enc ws ++ bool.enc j
    | .refresh ws j => encNat 8 ++ string.enc ws ++ bool.enc j
    | .status ws j => encNat 9 ++ string.enc ws ++ bool.enc j
    -- C31-G7-head-view. A new tag, so an old client never sends it and an old
    -- server never decodes it: tag 10 was `none` before, which is the refusal an
    -- old server already gives anything it does not know.
    | .wsView n j => encNat 10 ++ string.enc n ++ bool.enc j
  dec b := do
    let (t, r) ← decNat b
    match t with
    | 0 => do
      let (n, r) ← string.dec r; let (x, r) ← (option nat).dec r; let (j, r) ← bool.dec r
      pure (.wsNew n x j, r)
    | 1 => do let (n, r) ← string.dec r; let (j, r) ← bool.dec r; pure (.wsRm n j, r)
    | 2 => do
      let (ws, r) ← string.dec r; let (ag, r) ← (option string).dec r; let (it, r) ← string.dec r
      let (rd, r) ← (list path).dec r; let (j, r) ← bool.dec r
      pure (.land ws ag it rd j, r)
    | 3 => do
      let (ids, r) ← (list string).dec r; let (ws, r) ← string.dec r; let (it, r) ← string.dec r
      let (rd, r) ← (list path).dec r; let (j, r) ← bool.dec r
      pure (.resolve ids ws it rd j, r)
    | 4 => do let (j, r) ← bool.dec r; pure (.conflicts j, r)
    | 5 => do let (j, r) ← bool.dec r; pure (.obligations j, r)
    | 6 => do
      let (o, r) ← string.dec r; let (ws, r) ← string.dec r; let (j, r) ← bool.dec r
      pure (.claim o ws j, r)
    | 7 => do
      let (o, r) ← string.dec r; let (ws, r) ← string.dec r; let (j, r) ← bool.dec r
      pure (.release o ws j, r)
    | 8 => do let (ws, r) ← string.dec r; let (j, r) ← bool.dec r; pure (.refresh ws j, r)
    | 9 => do let (ws, r) ← string.dec r; let (j, r) ← bool.dec r; pure (.status ws j, r)
    | 10 => do let (n, r) ← string.dec r; let (j, r) ← bool.dec r; pure (.wsView n j, r)
    | _ => none
  dec_enc a rest := by
    cases a <;> simp [List.append_assoc, decNat_encNat, Codec.dec_enc]

/-- The modes the walk reported (C27-R-modes-land), version 4's addition. -/
def modeEntry : Codec (List String × Tree.Kind) := prod (list string) Mochi.Impl.tkindC

def input : Codec Input where
  enc i := (list file).enc i.files ++ bytes.enc i.base ++ bytes.enc i.reads ++
    bytes.enc i.pinned ++ (option (list modeEntry)).enc i.modes ++
    bytes.enc i.facts ++ bytes.enc i.wsFacts ++ string.enc i.mark ++
    bytes.enc i.imports ++ nat.enc i.now
  dec b := do
    let (fs, r) ← (list file).dec b; let (ba, r) ← bytes.dec r; let (rd, r) ← bytes.dec r
    let (pn, r) ← bytes.dec r
    let (md, r) ← (option (list modeEntry)).dec r
    let (fa, r) ← bytes.dec r; let (wf, r) ← bytes.dec r
    let (mrk, r) ← string.dec r; let (im, r) ← bytes.dec r; let (n, r) ← nat.dec r
    pure ((⟨fs, ba, rd, pn, md, fa, wf, mrk, im, n⟩ : Input), r)
  dec_enc i rest := by
    obtain ⟨fs, ba, rd, pn, md, fa, wf, mrk, im, n⟩ := i
    simp [List.append_assoc, Codec.dec_enc]

def action : Codec Action where
  enc
    | .out b => encNat 0 ++ bytes.enc b
    | .err m => encNat 1 ++ string.enc m
    | .mkdir d => encNat 2 ++ string.enc d
    | .append f b => encNat 3 ++ string.enc f ++ bytes.enc b
    | .write f b => encNat 4 ++ string.enc f ++ bytes.enc b
    | .appendAfter f b => encNat 5 ++ string.enc f ++ bytes.enc b
    | .rmtree d => encNat 6 ++ string.enc d
    | .exit n => encNat 7 ++ nat.enc n
  dec b := do
    let (t, r) ← decNat b
    match t with
    | 0 => do let (x, r) ← bytes.dec r; pure (.out x, r)
    | 1 => do let (m, r) ← string.dec r; pure (.err m, r)
    | 2 => do let (d, r) ← string.dec r; pure (.mkdir d, r)
    | 3 => do let (f, r) ← string.dec r; let (x, r) ← bytes.dec r; pure (.append f x, r)
    | 4 => do let (f, r) ← string.dec r; let (x, r) ← bytes.dec r; pure (.write f x, r)
    | 5 => do let (f, r) ← string.dec r; let (x, r) ← bytes.dec r; pure (.appendAfter f x, r)
    | 6 => do let (d, r) ← string.dec r; pure (.rmtree d, r)
    | 7 => do let (n, r) ← nat.dec r; pure (.exit n, r)
    | _ => none
  dec_enc a rest := by
    cases a <;> simp [List.append_assoc, decNat_encNat, Codec.dec_enc]

def req : Codec Req where
  enc
    | .agent c i => encNat 0 ++ acmd.enc c ++ input.enc i
    | .pull n h l => encNat 1 ++ nat.enc n ++ bytes.enc h ++ bytes.enc l
    | .forge q => encNat 2 ++ query.enc q
    | .search a => encNat 3 ++ (list string).enc a
  dec b := do
    let (t, r) ← decNat b
    match t with
    | 0 => do let (c, r) ← acmd.dec r; let (i, r) ← input.dec r; pure (.agent c i, r)
    | 1 => do
      let (n, r) ← nat.dec r; let (h, r) ← bytes.dec r; let (l, r) ← bytes.dec r
      pure (.pull n h l, r)
    | 2 => do let (q, r) ← query.dec r; pure (.forge q, r)
    | 3 => do let (a, r) ← (list string).dec r; pure (.search a, r)
    | _ => none
  dec_enc a rest := by
    cases a <;> simp [List.append_assoc, decNat_encNat, Codec.dec_enc]

def resp : Codec Resp where
  enc
    | .acts ms => encNat 0 ++ (list action).enc ms
    | .store o l => encNat 1 ++ bytes.enc o ++ bytes.enc l
    | .fail m => encNat 2 ++ string.enc m
  dec b := do
    let (t, r) ← decNat b
    match t with
    | 0 => do let (ms, r) ← (list action).dec r; pure (.acts ms, r)
    | 1 => do let (o, r) ← bytes.dec r; let (l, r) ← bytes.dec r; pure (.store o l, r)
    | 2 => do let (m, r) ← string.dec r; pure (.fail m, r)
    | _ => none
  dec_enc a rest := by
    cases a <;> simp [List.append_assoc, decNat_encNat, Codec.dec_enc]

end C

/-! ## Encode and decode -/

/-- A version byte, so a client and a server of different protocol versions
refuse each other instead of misreading. Version 2 added C17's gate inputs
to `Input`; version 3 added C15b's import graph; version 4 added the walk's file modes
(C27-R-modes-land), which a landing needs to put an executable bit or a symlink on main. -/
def version : UInt8 := 4

def encodeReq (r : Req) : Bytes := version :: C.req.enc r
def decodeReq : Bytes → Option Req
  | v :: b => if v = version then C.req.decode b else none
  | [] => none

def encodeResp (r : Resp) : Bytes := version :: C.resp.enc r
def decodeResp : Bytes → Option Resp
  | v :: b => if v = version then C.resp.decode b else none
  | [] => none

theorem decodeReq_encodeReq (r : Req) : decodeReq (encodeReq r) = some r := by
  simp [decodeReq, encodeReq, Codec.decode_encode]

theorem decodeResp_encodeResp (r : Resp) : decodeResp (encodeResp r) = some r := by
  simp [decodeResp, encodeResp, Codec.decode_encode]

theorem encodeReq_inj {a b : Req} (h : encodeReq a = encodeReq b) : a = b := by
  have := decodeReq_encodeReq a
  rw [h, decodeReq_encodeReq] at this
  exact (Option.some.inj this).symm

theorem encodeResp_inj {a b : Resp} (h : encodeResp a = encodeResp b) : a = b := by
  have := decodeResp_encodeResp a
  rw [h, decodeResp_encodeResp] at this
  exact (Option.some.inj this).symm

/-! ## Version mismatches

A client and a server of different versions cannot read each other's
requests and replies, but a `.fail` reply is encoded the same way in every
version (tag 2, then the message; `failFor_tail`). So the server answers a
request it cannot decode in the version byte the request carries
(`replyVersion`, `respFor`): a client of any version decodes that refusal
(`decodeRespAt_respFor`) and prints why, "upgrade your mochi client". A reply
to a request of this version is the ordinary encoding (`respFor_encodeReq`).
A client that gets a reply in another version (a server from before this
rule) says which side is older (`versionError`); it never does for a reply of
its own version (`versionError_encodeResp`). -/

/-- A reply in version byte `v`. -/
def respFor (v : UInt8) (r : Resp) : Bytes := v :: C.resp.enc r

/-- Decoding as a client of version `v` (`decodeResp` is version `version`). -/
def decodeRespAt (v : UInt8) : Bytes → Option Resp
  | w :: b => if w = v then C.resp.decode b else none
  | [] => none

theorem decodeRespAt_version : decodeRespAt version = decodeResp := by
  funext b; cases b <;> rfl

theorem decodeRespAt_respFor (v : UInt8) (r : Resp) : decodeRespAt v (respFor v r) = some r := by
  simp [decodeRespAt, respFor, Codec.decode_encode]

theorem failFor_tail (v : UInt8) (m : String) :
    respFor v (.fail m) = v :: (Codec.encNat 2 ++ Codec.string.enc m) := rfl

/-- The version byte the server answers request bytes `b` in: the request's own. -/
def replyVersion : Bytes → UInt8
  | v :: _ => v
  | [] => version

theorem replyVersion_encodeReq (q : Req) : replyVersion (encodeReq q) = version := rfl

theorem respFor_encodeReq (q : Req) (r : Resp) :
    respFor (replyVersion (encodeReq q)) r = encodeResp r := rfl

/-- What to tell a client of version `client` talking to a server of version `server`. -/
def mismatchMsg (client server : Nat) : String :=
  if client < server then
    s!"this mochi client speaks protocol version {client} and the remote {server}: upgrade your mochi client " ++
      "with: mochi upgrade --remote URL (a client too old for that command: download " ++
      s!"URL/dl/v{server}/mochi-PLATFORM, PLATFORM linux-x86_64 or darwin-arm64, over it; or rebuild it " ++
      "from the store's head: mochi workspace new NAME --base head --remote URL, then " ++
      "cd ws/NAME/spec && lake build mochi)\n"
  else
    s!"this mochi client speaks protocol version {client} and the remote only {server}: the remote is " ++
      "older than this client; ask the lead to deploy, or use a client built from the remote's head\n"

def malformed : String :=
  "malformed request (a command newer than the remote? then ask the lead to deploy)\n"

/-- The server's refusal of request bytes it cannot decode. -/
def refuseReq : Bytes → String
  | v :: _ => if v = version then malformed else mismatchMsg v.toNat version.toNat
  | [] => malformed

/-- The client's check of a reply's version byte, before decoding it. -/
def versionError : Bytes → Option String
  | v :: _ => if v = version then none else some (mismatchMsg version.toNat v.toNat)
  | [] => none

theorem versionError_encodeResp (r : Resp) : versionError (encodeResp r) = none := by
  simp [versionError, encodeResp]

theorem versionError_respFor (q : Req) (r : Resp) :
    versionError (respFor (replyVersion (encodeReq q)) r) = none := by
  rw [respFor_encodeReq]; exact versionError_encodeResp r

/-! ## Brute-force evidence -/

def sampleResps : List Resp :=
  [.acts [], .acts [.out [0, 255, 10], .err "bad\n", .mkdir "ws/a", .write "ws/a/x" [1, 2],
    .rmtree "ws/b", .exit 3, .appendAfter ".mochi/events.jsonl" (List.replicate 300 7)],
   .store [] [], .store (List.replicate 1000 200) [9], .fail "é\u0000\""]
#guard sampleResps.all fun r => decodeResp (encodeResp r) == some r
#guard (decodeResp []).isNone && (decodeResp [9, 0, 0]).isNone && (decodeResp [1, 9]).isNone

def sampleReqs : List Req :=
  [.pull 0 [] [], .pull 5000 [1, 2, 3] (List.replicate 129 1), .forge .bundle, .forge (.blame "a/b"),
   .agent (.land "alice" (some "q") "fix \"x\"" [["a", "b"]] true)
     { files := [(["a", "b.txt"], [104, 105]), ([], [])], base := [49, 10],
       pinned := [112, 105, 110, 32, 65, 10], facts := [0], wsFacts := [1, 2],
       mark := ".mochi-barrier-7-9", imports := [97, 9, 98, 10], now := 1765000000000 },
   .agent (.resolve ["F1", "L3"] "ws/r" "" [] false) {},
   .agent (.wsNew "n" none true) {}, .agent (.wsNew "n" (some 300) false) {},
   .agent (.conflicts true) {}, .agent (.claim "D.x@ab" "w" true) {}]
#guard sampleReqs.all fun r => (decodeReq (encodeReq r)).map encodeReq == some (encodeReq r)

-- a client one version older or newer gets a refusal it can decode, saying which side to upgrade
#guard decodeRespAt (version - 1) (respFor (replyVersion ((version - 1) :: [0, 1])) (.fail (refuseReq ((version - 1) :: [0, 1])))) ==
  some (.fail (mismatchMsg (version - 1).toNat version.toNat))
#guard ((mismatchMsg 1 2).splitOn "upgrade your mochi client").length == 2
#guard ((mismatchMsg 3 2).splitOn "older than this client").length == 2
#guard (versionError ((version + 1) :: C.resp.enc (.acts []))).isSome
#guard refuseReq (version :: [99]) == malformed

end Mochi.Remote
