import Mochi.Remote.CkptCloneW
import Mochi.Remote.HeadCkW
import Mochi.Remote.HeadCkS
import Mochi.Impl.Fast.LoadB

/-!
# Serving the checkpoint: two read-only routes, and what they are proved to carry

C27-R-clone-ckpt, the wiring. `CkptCloneW` says what a checkpoint IS on the wire;
this says what the server sends and proves the two replies carry exactly that.

* `GET /api/ckpt` -- the commitment the server claims, then the checkpoint
  (`ckptBody`). `ckptBody_ok`: it decodes to `ckptBOf st` with
  `contentHash (checkpointOf st)`; `ckptBody_accepted`: whatever a client decodes
  from it passes `acceptCkpt`, and what it accepts is `checkpointOf st`.
* `GET /api/ckpt/obj/N` -- change `N`'s object as the store's `objs` keys it
  (`objBody`). `objBody_bytes`: the bytes are `cobjC.enc o`, so
  `served_fetch_checked`: a fetch served from this route satisfies `CheckedFetch`
  against the checkpoint, and `served_fetch_agrees`: it satisfies `FetchAgrees`
  outright -- which is the hypothesis `ckpt_observes` takes, so an honest server
  and these two routes are the whole of what a checkpoint client needs.

Both are GETs beside the forge's, not new `Remote.Req` constructors: `.pull` is
matched in ten-plus files, several proof-bearing and several actively edited, and
a new constructor touches every exhaustive match on `Req` and its codec. The cost
is that these two reads sit outside the typed protocol's proofs, so they carry
their own statements -- the ones here.
-/

namespace Mochi.Remote.CkptClone

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Forge Mochi.Forge.Repo

/-! ## The wire form as a `ByteArray` codec

The list codec is what the round trip is proved of (`ckptB_roundtrip`); a
checkpoint is tens of megabytes, so the server builds it straight into a
`ByteArray` instead of a `List UInt8`. `BCodec` ties the two in both directions,
so `ckptBody_ok` is the list-level law read through `BCodec.decode_eq`. -/

def docB : BCodec docC := BCodec.prod pathB (BCodec.option (BCodec.list BCodec.nat))

def textB : BCodec textC := BCodec.prod BCodec.nat (BCodec.option BCodec.barr)

def hashB : BCodec hashC := BCodec.prod BCodec.nat (BCodec.option BCodec.bytes)

def ckptBB : BCodec ckptBC :=
  BCodec.iso
    (BCodec.prod (BCodec.list BCodec.nat) (BCodec.prod (BCodec.list BCodec.nat)
      (BCodec.prod (BCodec.list HeadCk.topB) (BCodec.prod (BCodec.list docB)
        (BCodec.prod (BCodec.list textB) (BCodec.list hashB)))))) _ _ _

/-- What `GET /api/ckpt` carries: the commitment the server claims for the
checkpoint, then the checkpoint. The commitment is an argument rather than a
field of `Ckpt` (increment 3): a field would have to hash the record containing
it, and the check would be vacuous. -/
def bodyC : Codec (Hash × CkptB) := Codec.prod Codec.bytes ckptBC

def bodyB : BCodec bodyC := BCodec.prod BCodec.bytes ckptBB

def ckptBody (st : FState) : ByteArray :=
  bodyB.enc (contentHash (checkpointOf st), ckptBOf st) (ByteArray.emptyWithCapacity 1048576)

theorem emptyCap_toList (n : Nat) : (ByteArray.emptyWithCapacity n).toList = [] := by
  rw [BA.toList_eq]; rfl

/-- **The body carries the server's checkpoint and its commitment.** -/
theorem ckptBody_ok (st : FState) :
    bodyB.decode (ckptBody st) = some (contentHash (checkpointOf st), ckptBOf st) := by
  unfold ckptBody
  rw [BCodec.decode_eq, bodyB.enc_ok, emptyCap_toList, List.nil_append, Codec.decode_encode]

/-- **What a client decodes from the body is accepted, and what it accepts is the
server's checkpoint.** So the arrival check refuses forgeries rather than honest
checkpoints -- the direction that makes `ckpt_arrival_checked` worth having. -/
theorem ckptBody_accepted (st : FState) (claimed : Hash) (b : CkptB)
    (h : bodyB.decode (ckptBody st) = some (claimed, b)) :
    acceptCkpt (toCkpt b) claimed = .ok (checkpointOf st) := by
  rw [ckptBody_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h
  rw [toCkpt_ckptBOf]
  exact checkpointOf_commit st

/-! ## Building the reply without re-serialising the history

`ckptBOf`'s `hashes` is `objHash (cobjC.enc o)` per change: the hash the store
already keys its objects by -- the right commitment, computed the wrong way here,
because `cobjC.enc` builds each object as a `List UInt8`, so serving one checkpoint
re-serialises the whole history as cons cells. `cobjB` writes the same bytes into a
`ByteArray` and `objHashB` hashes that, so the list below is the same list
(`cobjB.enc_ok`, `objHashB_eq`) and `ckptBOf` itself is untouched.

`contentHash` pays the term a *second* time, because `contentOf` reads the
checkpoint's `hashes` **function** over `order`. `ckptBodyF` tabulates once and
reads the commitment out of that list.
-/

def hashesF (st : FState) : List (ChangeId × Option Hash) :=
  tab st.changes.keys fun i => (st.changes[i]?).map fun o =>
    objHashB (cobjB.enc o (ByteArray.emptyWithCapacity 4096))

theorem hashB_enc (o : CObj) :
    objHashB (cobjB.enc o (ByteArray.emptyWithCapacity 4096)) = objHash (cobjC.enc o) := by
  rw [objHashB_eq, cobjB.enc_ok, emptyCap_toList, List.nil_append]

/-- The reply's checkpoint, with the hashes taken through the array codec. -/
def ckptBOfF (st : FState) : CkptB :=
  { order := st.storeOrder.toList
    main := st.main.toList
    tree := (st.head.get treePath).treeOps.toList
    docs := tab st.head.keys fun p => FL.flatten st.env (st.head.get p).asLines
    texts := tab st.texts.keys fun x => st.texts[x]?
    hashes := hashesF st }

/-- **It is the same checkpoint.** -/
theorem ckptBOfF_eq (st : FState) : ckptBOfF st = ckptBOf st := by
  simp only [ckptBOfF, ckptBOf, hashesF, hashB_enc]

def commitB : BCodec commitC :=
  BCodec.prod (BCodec.list BCodec.nat) (BCodec.prod (BCodec.list BCodec.bytes)
    (BCodec.list BCodec.nat))

def contentHashB (ck : Ckpt) : Hash :=
  objHashB (commitB.enc (contentOf ck) (ByteArray.emptyWithCapacity 65536))

theorem contentHashB_eq (ck : Ckpt) : contentHashB ck = contentHash ck := by
  unfold contentHashB contentHash
  rw [objHashB_eq, commitB.enc_ok, emptyCap_toList, List.nil_append]

/-- The reply body with every change hashed once. -/
def ckptBodyF (st : FState) : ByteArray :=
  let b := ckptBOfF st
  bodyB.enc (contentHashB (toCkpt b), b) (ByteArray.emptyWithCapacity 1048576)

/-- **and it is the same body**, so `ckptBody_ok` and `ckptBody_accepted` govern it. -/
theorem ckptBodyF_eq (st : FState) : ckptBodyF st = ckptBody st := by
  show bodyB.enc (contentHashB (toCkpt (ckptBOfF st)), ckptBOfF st) _ = _
  rw [ckptBOfF_eq, contentHashB_eq, toCkpt_ckptBOf]
  rfl

/-! ## Keeping the two expensive parts, as the daemon keeps its other tables

Measured per phase on a Cove copy: hashing every change costs 18.7 s (33.0 s before
the array codec) and flattening every head key 3.2 s, against 0.2 s to tabulate the
texts, 0 ms for the tree and about 0.6 s to encode the whole 222 MB body. Both
expensive parts depend only on store state and are the same for every clone, so
they are kept between requests exactly as `flatFor` and `bixFor` keep the lines and
the writers index -- and kept as the two *lists* (608 KB and 2.8 MB on Cove), not as
the body, so the daemon does not grow by the checkpoint's size.

`ckptBodyOn` takes the parts and is proved to build the same body given that they
are the right ones; supplying them is the daemon's business, as `flatFor`'s
fingerprint is. The fingerprint is `Flat.fits`': `storeOrder.size` and `main.size`
both move on every landing, which is the only thing that can change a checkpoint.
-/

def docsF (st : FState) : List (Path × Option Lines.Doc) :=
  tab st.head.keys fun p => FL.flatten st.env (st.head.get p).asLines

/-- The checkpoint built from parts handed in rather than recomputed. -/
def ckptBOn (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) : CkptB :=
  { order := st.storeOrder.toList
    main := st.main.toList
    tree := (st.head.get treePath).treeOps.toList
    docs := ds
    texts := tab st.texts.keys fun x => st.texts[x]?
    hashes := hs }

theorem ckptBOn_eq (st : FState) {hs : List (ChangeId × Option Hash)}
    {ds : List (Path × Option Lines.Doc)} (hh : hs = hashesF st) (hd : ds = docsF st) :
    ckptBOn st hs ds = ckptBOf st := by
  subst hh; subst hd
  exact ckptBOfF_eq st

/-- The reply body from the kept parts. -/
def ckptBodyOn (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) : ByteArray :=
  let b := ckptBOn st hs ds
  bodyB.enc (contentHashB (toCkpt b), b) (ByteArray.emptyWithCapacity 1048576)

/-- **The kept parts build the body the proofs are about**, so `ckptBody_ok` and
`ckptBody_accepted` govern what this serves. -/
theorem ckptBodyOn_eq (st : FState) {hs : List (ChangeId × Option Hash)}
    {ds : List (Path × Option Lines.Doc)} (hh : hs = hashesF st) (hd : ds = docsF st) :
    ckptBodyOn st hs ds = ckptBody st := by
  show bodyB.enc (contentHashB (toCkpt (ckptBOn st hs ds)), ckptBOn st hs ds) _ = _
  rw [ckptBOn_eq st hh hd, contentHashB_eq, toCkpt_ckptBOf]
  rfl

/-- The parts, with the store state they were taken from. -/
structure Parts where
  n : Nat
  m : Nat
  hashes : List (ChangeId × Option Hash)
  docs : List (Path × Option Lines.Doc)

def Parts.fits (p : Parts) (st : FState) : Bool :=
  p.n == st.storeOrder.size && p.m == st.main.size

def Parts.of (st : FState) : Parts :=
  ⟨st.storeOrder.size, st.main.size, hashesF st, docsF st⟩

/-! ## The checkpoint route -/

def ckptEndpoint (url : String) : String := url ++ "/api/ckpt"

def isCkptGet (h : Http.Head) : Bool :=
  h.method == "GET" && (h.target.splitOn "?").headD "" == "/api/ckpt"

def ckptReplyB (st : Except String FState) (p : Parts) : ByteArray :=
  match st with
  | .ok st => responseB 200 "application/octet-stream" (ckptBodyOn st p.hashes p.docs)
  | .error e => responseB 503 "text/plain; charset=utf-8" (e ++ "\n").toUTF8

/-! ## The object route: the fetch oracle -/

def objEndpoint (url : String) (i : ChangeId) : String :=
  url ++ "/api/ckpt/obj/" ++ toString i

/-- The change id `GET /api/ckpt/obj/N` asks for. -/
def parseObj (h : Http.Head) : Option ChangeId :=
  if h.method ≠ "GET" then none else
  match splitPath ((h.target.splitOn "?").headD "") with
  | ["api", "ckpt", "obj", i] => i.toNat?
  | _ => none

/-- Change `i`'s object, as the bytes the store's content-addressed `objs` keys
it by; `none` where the store has no such change. -/
def objBody (st : FState) (i : ChangeId) : Option ByteArray :=
  (st.changes[i]?).map fun o => cobjB.enc o (ByteArray.emptyWithCapacity 4096)

/-- **The route serves exactly the bytes the checkpoint commits to.** -/
theorem objBody_bytes (st : FState) (i : ChangeId) :
    (objBody st i).map ByteArray.toList = (st.changes[i]?).map (fun o => cobjC.enc o) := by
  unfold objBody
  cases st.changes[i]? with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Option.some.injEq]
    rw [cobjB.enc_ok, emptyCap_toList, List.nil_append]

/-- The fetch a client gets by asking this route for every id. -/
def servedFetch (st : FState) (i : ChangeId) : Option Bytes :=
  (objBody st i).map ByteArray.toList

/-- **A fetch served by the route passes the client's own check** against the
checkpoint it holds: every answer hashes to the committed hash, and every
committed id is answered. -/
theorem served_fetch_checked (st : FState) :
    CheckedFetch (checkpointOf st) (servedFetch st) := by
  have hb : ∀ i, servedFetch st i = (st.changes[i]?).map (fun o => cobjC.enc o) :=
    objBody_bytes st
  constructor
  · intro i b hi
    rw [hb i] at hi
    cases ho : st.changes[i]? with
    | none => rw [ho] at hi; cases hi
    | some o =>
      rw [ho] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      simp [checkpointOf, ho, ← hi]
  · intro i h hi
    simp only [checkpointOf, Option.map_eq_some_iff] at hi
    obtain ⟨o, ho, -⟩ := hi
    rw [hb i, ho]
    rfl

/-- **And it agrees with the server outright**, with no collision hypothesis:
the bytes are not merely checked, they are the server's, so decoding them gives
the server's change. This is exactly `ckpt_observes`' hypothesis, so an honest
server plus these two routes is the whole of what a checkpoint client needs. -/
theorem served_fetch_agrees (st : FState) :
    FetchAgrees st (fetchedChange (servedFetch st)) := by
  intro i
  have hb := objBody_bytes st i
  cases ho : st.changes[i]? with
  | none => simp only [fetchedChange, servedFetch] at *; rw [ho] at hb; simp [hb]
  | some o =>
    simp only [fetchedChange, servedFetch] at *
    rw [ho] at hb
    simp [hb, Codec.decode_encode]

def objReplyB (st : Except String FState) (i : ChangeId) : ByteArray :=
  match st with
  | .ok st => match objBody st i with
    | some b => responseB 200 "application/octet-stream" b
    | none => responseB 404 "text/plain; charset=utf-8" "no such change\n".toUTF8
  | .error e => responseB 503 "text/plain; charset=utf-8" (e ++ "\n").toUTF8

/-! ## The log route

`backfill` reconstructs the objects; a store is its objects *and* its log, and the
checkpoint carries neither. The log is small next to the objects (Cove: 929 KB
against 290 MB), so it is one reply rather than a stream. -/

def logEndpoint (url : String) : String := url ++ "/api/ckpt/log"

def isCkptLog (h : Http.Head) : Bool :=
  h.method == "GET" && (h.target.splitOn "?").headD "" == "/api/ckpt/log"

/-- The store's log, verbatim. -/
def logReplyB (l : ByteArray) : ByteArray :=
  responseB 200 "application/octet-stream" l

/-- **The reply is the log**, so a client that received it and the objects holds
the two files a store is. -/
theorem logReplyB_body (l : ByteArray) :
    logReplyB l = responseB 200 "application/octet-stream" l := rfl

/-! ## What a backfilled store is checked against

`backfill` refuses unless the replay reproduces the checkpoint's commitment, and
`fetchHistory_full` then says the bytes are the server's object for every change
the checkpoint covers. A client still has to turn that list into the objects file;
`objectsFile` is the framing the store itself uses, so what the client writes is
`frames` of exactly those bytes. -/

/-- The objects file for a list of objects, framed the way the store frames it --
a length, the bytes, and a checksum (`Impl.frame`), which is what `bootScan` and
`FState.loadB` read back. Not `Codec.barr`'s framing: that one has no checksum, and
a file written with it is a torn tail to the store. -/
def objectsFile (objs : List ByteArray) : ByteArray := framesB objs

theorem objectsFile_toList (objs : List ByteArray) :
    (objectsFile objs).toList = frames (objs.map ByteArray.toList) := by
  unfold objectsFile
  rw [framesB_toList]

end Mochi.Remote.CkptClone
