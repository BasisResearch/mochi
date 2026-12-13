import Mochi.Remote.Server

/-!
# HTTP framing for `mochid` (C18)

`mochid` handles one HTTP/1.1 request per process, on its standard input
(systemd socket activation with `Accept=yes`), behind Caddy, which terminates
TLS for mochi.kirancodes.me and forwards `/api/*` to it. Everything here is
pure: finding the end of the head, reading the request line and
`Content-Length`, choosing what to run (`route`), and rendering the response.

Routes:

* `POST /api/v1`: the protocol (`Remote/Wire.lean`); the body is an encoded
  `Req`, the response body an encoded `Resp` (`application/octet-stream`).
  Caddy lets it through only with the bearer token.
* `POST /api/v1/read`: the same, for requests that do not change the store
  (`pull`, `forge`); open to anyone.
* `GET /api/forge/changes|files|conflicts|bundle|histories|raws`, and
  `GET /api/forge/blame/PATH|tree/DIR|history/PATH|change/N|search/NEEDLE|raw/PATH`:
  a forge answer as JSON (`Forge/Wire.lean`), read-only. The queries that take
  a path or a needle keep the rest of the target, percent-decoded, as one
  argument.
* `GET /api/`: a one-line description.

Brute-force evidence: the `#guard`s below.
-/

namespace Mochi.Remote.Http

open Mochi.Impl Mochi.Impl.Cli

def crlf2 : Bytes := [13, 10, 13, 10]

/-- The length of the head (up to and including the blank line), if complete. -/
def headEnd (b : Bytes) : Option Nat :=
  let rec go (i : Nat) : Bytes → Option Nat
    | 13 :: 10 :: 13 :: 10 :: _ => some (i + 4)
    | _ :: r => go (i + 1) r
    | [] => none
  go 0 b

structure Head where
  method : String
  target : String
  contentLength : Nat
  chunked : Bool
  /-- the `Authorization` header (C18 daemon: the landing route's token) -/
  auth : Option String := none
  deriving Repr, DecidableEq

def lower (s : String) : String := s.map Char.toLower

/-- Parse a request head (the bytes before the blank line). -/
def parseHead (b : Bytes) : Option Head := do
  let s ← String.fromUTF8? b.toByteArray
  let lines := (s.splitOn "\r\n").filter (· != "")
  let first :: hdrs := lines | none
  let [m, t, v] := first.splitOn " " | none
  unless v.startsWith "HTTP/1." do none
  let field (name : String) : Option String :=
    hdrs.findSome? fun h => match h.splitOn ":" with
      | k :: rest => if lower k.trimAscii.toString = name then some (":".intercalate rest).trimAscii.toString else none
      | [] => none
  let n ← match field "content-length" with
    | none => some 0
    | some x => x.toNat?
  pure ⟨m, t, n, (field "transfer-encoding").any fun x => lower x != "identity", field "authorization"⟩

/-- Percent-decoding of a URL path segment (for `blame/PATH`). -/
def pctDecode (s : String) : Option String :=
  let rec go : List Char → Option (List UInt8)
    | '%' :: a :: b :: r => do
      let v ← hexByte a b
      let r' ← go r
      pure (UInt8.ofNat v :: r')
    | c :: r => do let r' ← go r; pure ((String.singleton c).toUTF8.toList ++ r')
    | [] => some []
  (go s.toList).bind fun bs => String.fromUTF8? bs.toByteArray
where
  hexVal (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none
  hexByte (a b : Char) : Option Nat := do pure (16 * (← hexVal a) + (← hexVal b))

/-- What a request asks `mochid` to do. -/
inductive Route where
  /-- The protocol: a `Req` to run (or refuse, if it does not decode, or if
  it could change the store and `write` is false). -/
  | proto (req : Bytes) (write : Bool)
  /-- A forge query, answered as JSON. -/
  | forge (q : Forge.Api.Query)
  /-- Answer at once, without the store. -/
  | now (code : Nat) (ctype : String) (body : Bytes)

def text (code : Nat) (s : String) : Route := .now code "text/plain; charset=utf-8" s.toUTF8.toList

def route (h : Head) (body : Bytes) : Route :=
  if h.chunked then text 411 "send Content-Length, not chunked bodies\n" else
  let path := (h.target.splitOn "?").headD ""
  -- the protocol's paths are matched exactly (no normalisation), as Caddy's
  -- token check is on the exact path `/api/v1`
  if h.method = "POST" ∧ path = "/api/v1" then .proto body true else
  if h.method = "POST" ∧ path = "/api/v1/read" then .proto body false else
  match h.method, splitPath path with
  | "GET", ["api"] => text 200 ("mochid: the Mochi store (POST /api/v1: mochi clone/pull/land --remote; " ++
      "GET /api/forge/changes|files|conflicts|bundle|histories|raws|blame/PATH|tree/DIR|" ++
      "history/PATH|change/N|search/NEEDLE|raw/PATH)\n")
  | "GET", "api" :: "forge" :: q =>
    -- the queries that take a path or a needle keep the rest of the target,
    -- percent-decoded, as one argument: /api/forge/tree/spec/Mochi is `tree spec/Mochi`
    let q := match q with
      | c :: p₁ :: p =>
        if c = "blame" ∨ c = "tree" ∨ c = "history" ∨ c = "search" ∨ c = "raw" then
          (pctDecode ("/".intercalate (p₁ :: p))).map fun x => [c, x]
        else some (c :: p₁ :: p)
      | q => some q
    match q.bind Forge.Api.parseQuery with
    | some q => .forge q
    | none => text 404 "unknown forge query\n"
  | _, _ => text 404 "not found\n"

def reason : Nat → String
  | 200 => "OK" | 400 => "Bad Request" | 404 => "Not Found" | 411 => "Length Required"
  | 401 => "Unauthorized" | 413 => "Content Too Large" | 500 => "Internal Server Error" | 503 => "Service Unavailable"
  | 408 => "Request Timeout"
  | _ => "Status"

def response (code : Nat) (ctype : String) (body : Bytes) : Bytes :=
  (s!"HTTP/1.1 {code} {reason code}\r\nContent-Type: {ctype}\r\nContent-Length: {body.length}\r\n" ++
    "Cache-Control: no-store\r\nConnection: close\r\n\r\n").toUTF8.toList ++ body

/-- The body of a forge answer: its stdout bytes; an error is a 500. -/
def forgeResponse : Resp → Bytes
  | .acts msgs =>
    if msgs.any (fun a => match a with | .err _ => true | _ => false) then
      response 500 "text/plain; charset=utf-8"
        (msgs.flatMap fun a => match a with | .err m => m.toUTF8.toList | _ => [])
    else
      response 200 "application/json" (msgs.flatMap fun a => match a with | .out b => b | _ => [])
  | .fail m => response 500 "text/plain; charset=utf-8" m.toUTF8.toList
  | .store .. => response 500 "text/plain; charset=utf-8" []

/-- **An error action is an error status**: a reply of one `.err` renders as a
500 whose body is the reason. What makes a forge query that cannot be answered
an error on the wire and not a 200 with null or `[]` in it
(C27-R-forge-files-null, `Flat.noTreeReply`). -/
theorem forgeResponse_err (m : String) :
    forgeResponse (.acts [.err m]) = response 500 "text/plain; charset=utf-8" m.toUTF8.toList := by
  simp [forgeResponse]

/-- The HTTP response for a route's reply. -/
def render : Route → Resp → Bytes
  -- in the request's version byte: `encodeResp r` for a request of this version
  -- (`respFor_encodeReq`), a refusal an older or newer client can read otherwise
  | .proto b _, r => response 200 "application/octet-stream" (respFor (replyVersion b) r)
  | .forge _, r => forgeResponse r
  | .now c t b, _ => response c t b

/-- Requests that never change the store. -/
def readOnly : Req → Bool
  | .pull .. | .forge _ | .search _ => true
  | .agent .. => false

/-- The request for a route (`.now` routes need none), or why it is refused. -/
def reqOf : Route → Option (Except String Req)
  | .proto b w => some <| match decodeReq b with
    | none => .error (refuseReq b)
    | some r => if w || readOnly r then .ok r else .error "this endpoint only reads; use /api/v1\n"
  | .forge q => some (.ok (.forge q))
  | .now .. => none

#guard headEnd "GET / HTTP/1.1\r\nHost: x\r\n\r\nbody".toUTF8.toList == some 27
#guard headEnd "GET / HTTP/1.1\r\nHost: x\r\n".toUTF8.toList == none
#guard parseHead "POST /api/v1 HTTP/1.1\r\nHost: x\r\ncontent-LENGTH:  12 \r\n".toUTF8.toList ==
  some ⟨"POST", "/api/v1", 12, false, none⟩
#guard parseHead "GET /api/ HTTP/1.1\r\nTransfer-Encoding: chunked\r\n".toUTF8.toList ==
  some ⟨"GET", "/api/", 0, true, none⟩
#guard (parseHead "garbage".toUTF8.toList).isNone
#guard match route ⟨"GET", "/api/forge/blame/spec/Main.lean", 0, false, none⟩ [] with
  | .forge (.blame "spec/Main.lean") => true | _ => false
#guard match route ⟨"GET", "/api/forge/blame/a%20b.txt", 0, false, none⟩ [] with
  | .forge (.blame "a b.txt") => true | _ => false
#guard match route ⟨"GET", "/api/forge/bundle?x=1", 0, false, none⟩ [] with | .forge .bundle => true | _ => false
#guard match route ⟨"GET", "/api/forge/tree/spec/Mochi", 0, false, none⟩ [] with
  | .forge (.tree "spec/Mochi") => true | _ => false
#guard match route ⟨"GET", "/api/forge/tree", 0, false, none⟩ [] with | .forge (.tree "") => true | _ => false
#guard match route ⟨"GET", "/api/forge/history/docs/TCB.md", 0, false, none⟩ [] with
  | .forge (.history "docs/TCB.md") => true | _ => false
#guard match route ⟨"GET", "/api/forge/histories", 0, false, none⟩ [] with | .forge .histories => true | _ => false
#guard match route ⟨"GET", "/api/forge/change/12", 0, false, none⟩ [] with | .forge (.change 12) => true | _ => false
#guard match route ⟨"GET", "/api/forge/search/let%20x", 0, false, none⟩ [] with
  | .forge (.search "let x") => true | _ => false
#guard match route ⟨"GET", "/api/forge/raw/assets/mochi-logo.svg", 0, false, none⟩ [] with
  | .forge (.raw "assets/mochi-logo.svg") => true | _ => false
#guard match route ⟨"GET", "/api/forge/raws", 0, false, none⟩ [] with | .forge .raws => true | _ => false
#guard match route ⟨"POST", "/api/v1", 3, false, none⟩ [1, 2, 3] with | .proto [1, 2, 3] true => true | _ => false
#guard match route ⟨"POST", "/api/v1/read", 0, false, none⟩ [] with | .proto [] false => true | _ => false
#guard match reqOf (.proto (encodeReq (.agent (.conflicts true) {})) false) with | some (.error _) => true | _ => false
#guard match reqOf (.proto (encodeReq (.pull 0 [] [])) false) with | some (.ok _) => true | _ => false
#guard match route ⟨"GET", "/forge.html", 0, false, none⟩ [] with | .now 404 .. => true | _ => false
#guard match route ⟨"POST", "/api//v1", 0, false, none⟩ [] with | .now 404 .. => true | _ => false
#guard match route ⟨"POST", "/api/v1/", 0, false, none⟩ [] with | .now 404 .. => true | _ => false
#guard match route ⟨"POST", "/api/v1?x=1", 0, false, none⟩ [] with | .proto _ true => true | _ => false

end Mochi.Remote.Http
