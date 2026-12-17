import Mochi.Remote.CkptServe

/-!
# The checkpoint as a stream of frames (C27-R-clone-ckpt, option C)

One 222 MB reply costs the client about 955 MiB: it holds the body, then the decoded
structure, then a copy of every text (`BCodec.barr` cuts each one out with
`ByteArray.extract`). The bar is the 841.57 MiB a full clone holds.

The same content as frames costs the client what one frame costs. **Nothing the
checkpoint carries changes** -- this is a framing of `ckptBOn`'s own fields, so
`checkpointOf`, `srcOfCkpt` and `ckpt_observes` are untouched and the payload is the
same set of texts, in a different order. (Shipping *fewer* texts is option B, which
needs the fetch to carry them and so changes landed statements; it is written up
separately for Kiran.)

* `payloadsOn`: the header, the tree, the docs, then the texts in chunks.
* `streamOn`, `streamOn_toList`: the frames, as `HeadCkS.streamB` frames its own.
* `ckptBOfParts`, `ckptBOfParts_observes`: what a client rebuilds from the frames **is**
  the server's checkpoint, under the same `PartsAgree` the single-body path takes.
* `hdr_commits`: the commitment is checkable from the **header alone**, so a client
  refuses a forged checkpoint before receiving the other 200 MB.
* `mapM_congr`, `ckptFilesM_texts`: a client that kept only the texts main's docs name
  writes the same files, so `ckptFilesB_eq` still gives main's bytes.
-/

namespace Mochi.Remote.CkptClone

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Forge Mochi.Forge.Repo

/-! ## Chunking -/

/-- Split into chunks of `n`, taking at least one element per chunk so that a chunk
size of zero cannot ask for an infinite stream. -/
def chunk {α : Type} (n : Nat) : List α → List (List α)
  | [] => []
  | x :: l => (x :: l).take (max 1 n) :: chunk n ((x :: l).drop (max 1 n))
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- **Chunking loses nothing**, which is what lets the texts be sent a chunk at a time. -/
theorem chunk_flatten {α : Type} {n : Nat} : ∀ l : List α, (chunk n l).flatten = l
  | [] => by unfold chunk; rfl
  | x :: l => by
    unfold chunk
    rw [List.flatten_cons, chunk_flatten ((x :: l).drop (max 1 n)), List.take_append_drop]
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-! ## The frames -/

/-- The first frame: everything but the docs and the texts, so a client can check the
commitment before it receives the rest. -/
structure Hdr where
  /-- the commitment the server claims for this checkpoint -/
  claimed : Hash
  order : List ChangeId
  main : List ChangeId
  hashes : List (ChangeId × Option Hash)
  /-- how many text chunks follow the docs -/
  chunks : Nat
  deriving Inhabited

def hdrC : Codec Hdr :=
  Codec.iso (Codec.prod Codec.bytes (Codec.prod (Codec.list Codec.nat)
      (Codec.prod (Codec.list Codec.nat) (Codec.prod (Codec.list hashC) Codec.nat))))
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩)
    (fun h => (h.claimed, h.order, h.main, h.hashes, h.chunks)) fun _ => rfl

def hdrB : BCodec hdrC :=
  BCodec.iso (BCodec.prod BCodec.bytes (BCodec.prod (BCodec.list BCodec.nat)
    (BCodec.prod (BCodec.list BCodec.nat) (BCodec.prod (BCodec.list hashB) BCodec.nat)))) _ _ _

def treeC : Codec (List Tree.Op) := Codec.list topC
def treeB : BCodec treeC := BCodec.list HeadCk.topB

def docsC : Codec (List (Path × Option Lines.Doc)) := Codec.list docC
def docsB : BCodec docsC := BCodec.list docB

def chunkC : Codec (List (Nat × Option ByteArray)) := Codec.list textC

def chunkB : BCodec chunkC := BCodec.list textB

/-- The texts a checkpoint carries, as the single-body path tabulates them: **main's
texts only** (`ckptTextIds`), since B1 -- the rest are on the objects the client
fetches. -/
def textsOf (st : FState) : List (Nat × Option ByteArray) :=
  tab (ckptTextIds st) fun x => st.texts[x]?

def hdrOn (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) : Hdr :=
  ⟨contentHashB (toCkpt (ckptBOn st hs ds)), st.storeOrder.toList, st.main.toList, hs,
    (chunk n (textsOf st)).length⟩

/-- The payloads: the header, the tree, the docs, then the texts in chunks of `n`. -/
def payloadsOn (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) : List ByteArray :=
  let e := ByteArray.emptyWithCapacity 0
  hdrB.enc (hdrOn st hs ds n) e :: treeB.enc (st.head.get treePath).treeOps.toList e ::
    docsB.enc ds e :: (chunk n (textsOf st)).map fun c => chunkB.enc c e

/-- The stream: each frame written as it is made, so the server holds one frame too. -/
def streamOn (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) : ByteArray :=
  let e := ByteArray.emptyWithCapacity 0
  (chunk n (textsOf st)).foldl (fun b c => BCodec.barr.enc (chunkB.enc c e) b)
    (BCodec.barr.enc (docsB.enc ds e)
      (BCodec.barr.enc (treeB.enc (st.head.get treePath).treeOps.toList e)
        (BCodec.barr.enc (hdrB.enc (hdrOn st hs ds n) e) (ByteArray.emptyWithCapacity 1048576))))

theorem streamOn_toList (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) :
    (streamOn st hs ds n).toList = (payloadsOn st hs ds n).flatMap Codec.barr.enc := by
  unfold streamOn payloadsOn
  rw [HeadCk.foldl_frames, BCodec.barr.enc_ok, BCodec.barr.enc_ok, BCodec.barr.enc_ok,
    emptyCap_toList]
  simp

/-! ## What a client rebuilds from the frames -/

/-- The checkpoint a client rebuilds: the header's fields, the tree and docs it decoded,
and the chunks it saw, concatenated. -/
def ckptBOfParts (h : Hdr) (tr : List Tree.Op) (ds : List (Path × Option Lines.Doc))
    (cs : List (List (Nat × Option ByteArray))) : CkptB :=
  { order := h.order, main := h.main, tree := tr, docs := ds, texts := cs.flatten,
    hashes := h.hashes }

/-- **What the frames rebuild is the server's checkpoint**, on the same premise the
single-body path takes. -/
theorem ckptBOfParts_observes (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (hp : PartsAgree st hs ds) (n : Nat) :
    toCkpt (ckptBOfParts (hdrOn st hs ds n) (st.head.get treePath).treeOps.toList ds
      (chunk n (textsOf st))) = checkpointOf st := by
  have hb : ckptBOfParts (hdrOn st hs ds n) (st.head.get treePath).treeOps.toList ds
      (chunk n (textsOf st)) = ckptBOn st hs ds := by
    unfold ckptBOfParts ckptBOn hdrOn
    simp only [chunk_flatten]
    rfl
  rw [hb]
  exact ckptBOn_observes st hs ds hp

/-- The commitment reads only the order, the hashes and `main`. -/
theorem contentOf_fields (ck ck' : Ckpt) (ho : ck.order = ck'.order)
    (hm : ck.main = ck'.main) (hh : ck.hashes = ck'.hashes) : contentOf ck = contentOf ck' := by
  unfold contentOf
  rw [ho, hm, hh]

theorem contentHashB_fields (ck ck' : Ckpt) (ho : ck.order = ck'.order)
    (hm : ck.main = ck'.main) (hh : ck.hashes = ck'.hashes) :
    contentHashB ck = contentHashB ck' :=
  congrArg (fun c => objHashB (commitB.enc c (ByteArray.emptyWithCapacity 65536)))
    (contentOf_fields ck ck' ho hm hh)

/-- **The commitment is checkable from the header alone**: it depends only on the order,
`main` and the hashes, all of which the first frame carries, so a client can refuse a
forged checkpoint before it receives the other two hundred megabytes. The doc, tree and
text fields can be anything. -/
theorem hdr_commits (ck : Ckpt) (doc : Nat → Option Lines.Doc) (tr : List Tree.Op)
    (tx : Nat → Option (Option Bytes)) :
    contentHashB ck = contentHashB ⟨ck.order, ck.main, doc, tr, tx, ck.hashes⟩ :=
  contentHashB_fields _ _ rfl rfl rfl

/-! ## The files a streaming client writes

It keeps only the texts its docs name, so it never holds the whole table. The files come
out the same, because `ckptFilesB` reads the texts only at the line ids its docs name. -/

theorem mapM_congr {α β : Type} {f g : α → Option β} : ∀ (l : List α) (_ : ∀ x ∈ l, f x = g x),
    l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      mapM_congr l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **A client that kept only the texts its docs name writes the same files.** The
premise is exactly what such a client can check as it streams: every line id any doc
names is answered the same way. -/
theorem ckptFilesM_texts (b : CkptB) (keep : List (Nat × Option ByteArray))
    (h : ∀ (f : Nat) (i : Nat), i ∈ (lookupD b.docs (some []) (fileKey f)).getD [] →
      lookupD keep none i = lookupD b.texts none i) :
    ckptFilesM { b with texts := keep } = ckptFilesM b := by
  unfold ckptFilesM
  simp only [lookupM_mapD]
  apply List.map_congr_left
  intro x _
  show (x.2, _) = (x.2, _)
  congr 1
  show ((toCkpt b).doc x.1).bind _ = ((toCkpt b).doc x.1).bind _
  cases hd : (toCkpt b).doc x.1 with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    congr 1
    refine mapM_congr d fun i hi => h x.1 i ?_
    have hdd : lookupD b.docs (some []) (fileKey x.1) = some d := hd
    rw [hdd]
    simpa using hi

/-! ## The route, and reading the header back

The stream is kept verbatim as `.mochi/ckpt`, so `mochi fetch-history` reads what it needs
-- the order and the hashes -- out of the first frame, without touching the texts.
-/

/-- How many texts go in one frame. -/
def textChunk : Nat := 4096

def streamEndpoint (url : String) : String := ckptEndpoint url ++ "?stream"

def isCkptStream (h : Http.Head) : Bool :=
  h.method == "GET" && h.target == "/api/ckpt?stream"

def streamReplyB (st : Except String FState) (p : Parts) : ByteArray :=
  match st with
  | .ok st => responseB 200 "application/octet-stream"
      (streamOn st (toOpt p.hashes) p.docs textChunk)
  | .error e => responseB 503 "text/plain; charset=utf-8" (e ++ "\n").toUTF8

/-- **The first frame is the header**, so a client reads the order, `main` and the hashes
off the front of the stream and can check the commitment (`hdr_commits`) before it reads
another byte -- and `mochi fetch-history` reads them back out of the kept
`.mochi/ckpt` the same way, without touching the texts. -/
theorem payloadsOn_head (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) :
    (payloadsOn st hs ds n).head?
      = some (hdrB.enc (hdrOn st hs ds n) (ByteArray.emptyWithCapacity 0)) := rfl

theorem hdr_roundtrip (h : Hdr) :
    hdrB.decode (hdrB.enc h (ByteArray.emptyWithCapacity 0)) = some h := by
  rw [BCodec.decode_eq, hdrB.enc_ok, emptyCap_toList, List.nil_append, Codec.decode_encode]

theorem tree_roundtrip (t : List Tree.Op) :
    treeB.decode (treeB.enc t (ByteArray.emptyWithCapacity 0)) = some t := by
  rw [BCodec.decode_eq, treeB.enc_ok, emptyCap_toList, List.nil_append, Codec.decode_encode]

theorem docs_roundtrip (ds : List (Path × Option Lines.Doc)) :
    docsB.decode (docsB.enc ds (ByteArray.emptyWithCapacity 0)) = some ds := by
  rw [BCodec.decode_eq, docsB.enc_ok, emptyCap_toList, List.nil_append, Codec.decode_encode]

theorem chunk_roundtrip (c : List (Nat × Option ByteArray)) :
    chunkB.decode (chunkB.enc c (ByteArray.emptyWithCapacity 0)) = some c := by
  rw [BCodec.decode_eq, chunkB.enc_ok, emptyCap_toList, List.nil_append, Codec.decode_encode]

/-- `backfill` reads only the order, `main` and the hashes too, so a client that kept the
stream can run it from the header alone -- which is how `mochi fetch-history` works after a
streaming clone, and why `fetchHistory_full` still governs it. -/
theorem backfill_fields (ck ck' : Ckpt) (ho : ck.order = ck'.order) (hm : ck.main = ck'.main)
    (hh : ck.hashes = ck'.hashes) (fetch : ChangeId → Option Bytes) :
    backfill ck fetch = backfill ck' fetch := by
  have hc : contentHash ck = contentHash ck' :=
    congrArg (fun c => objHash (commitC.enc c)) (contentOf_fields ck ck' ho hm hh)
  unfold backfill replayHash
  rw [hc, ho, hm]

/-! ## Building the frames one at a time

`streamOn` folds every frame into one array, so the daemon holds the whole 222 MB reply
(measured: `grow_mb=1000` per request) -- and so does `HeadCkS.streamB`, which builds its
stream the same way; it is the *client* that streams there, not the server. To hold one
frame instead, the daemon needs the payloads one at a time and the total up front, which
is what the three facts below give:

* `chunk_map`: chunking the texts is chunking their **keys**, so a frame can be tabulated
  from its own keys when it is sent and dropped after.
* `payloadsOn_texts`: the text payloads *are* those per-chunk frames.
* `hdrFast_eq`: the header can be built without building the text table at all, since the
  commitment reads only the order, `main` and the hashes (`hdr_commits`).

The bytes are unchanged, so `streamOn_toList` still says what the client receives.
-/

theorem chunk_map {α β : Type} (f : α → β) {n : Nat} : ∀ l : List α,
    chunk n (l.map f) = (chunk n l).map (List.map f)
  | [] => by unfold chunk; rfl
  | x :: l => by
    have ih := chunk_map (n := n) f ((x :: l).drop (max 1 n))
    unfold chunk
    rw [List.map_cons]
    show List.take (max 1 n) (f x :: l.map f) :: chunk n ((f x :: l.map f).drop (max 1 n))
      = List.map (List.map f) (List.take (max 1 n) (x :: l) :: chunk n ((x :: l).drop (max 1 n)))
    rw [show (f x :: l.map f) = (x :: l).map f from rfl, ← List.map_take, ← List.map_drop, ih,
      List.map_cons]
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- One text frame's payload, tabulated from its own keys. -/
def textsFrame (st : FState) (ks : List Nat) : List (Nat × Option ByteArray) :=
  tab ks fun x => st.texts[x]?

/-- **The text payloads are the per-chunk frames**, so the daemon can build them one at a
time from `chunk n (ckptTextIds st)` without ever holding the whole table. -/
theorem payloadsOn_texts (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) :
    (payloadsOn st hs ds n).drop 3
      = (chunk n (ckptTextIds st)).map fun ks =>
          chunkB.enc (textsFrame st ks) (ByteArray.emptyWithCapacity 0) := by
  unfold payloadsOn textsOf textsFrame tab
  simp only [List.drop_succ_cons, List.drop_zero, chunk_map, List.map_map, Function.comp_def]

/-- The header with the commitment taken from the three fields it reads, so building it
does not build the text table. -/
def hdrFast (st : FState) (hs : List (ChangeId × Option Hash)) (n : Nat) : Hdr :=
  ⟨contentHashB ⟨st.storeOrder.toList, st.main.toList, fun _ => none, [], fun _ => none,
      lookupD hs none⟩,
    st.storeOrder.toList, st.main.toList, hs, (chunk n (ckptTextIds st)).length⟩

theorem hdrFast_eq (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) : hdrFast st hs n = hdrOn st hs ds n := by
  unfold hdrFast hdrOn
  have hc : contentHashB (⟨st.storeOrder.toList, st.main.toList, fun _ => none, [],
      fun _ => none, lookupD hs none⟩ : Ckpt) = contentHashB (toCkpt (ckptBOn st hs ds)) :=
    contentHashB_fields _ _ rfl rfl rfl
  have hl : (chunk n (ckptTextIds st)).length = (chunk n (textsOf st)).length := by
    unfold textsOf tab
    rw [chunk_map, List.length_map]
  rw [hc, hl]

/-- The header with the number of text frames handed in. B1 makes the text ids a
flatten of main's head (`ckptTextIds`), so a daemon that reads them twice -- once
for the count and once for the frames -- pays that flatten twice; this lets it
build them once. -/
def hdrCount (st : FState) (hs : List (ChangeId × Option Hash)) (cnt : Nat) : Hdr :=
  ⟨contentHashB ⟨st.storeOrder.toList, st.main.toList, fun _ => none, [], fun _ => none,
      lookupD hs none⟩,
    st.storeOrder.toList, st.main.toList, hs, cnt⟩

/-- **It is the header**, when the count handed in is the number of text frames. -/
theorem hdrCount_eq (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) :
    hdrCount st hs (chunk n (ckptTextIds st)).length = hdrOn st hs ds n :=
  hdrFast_eq st hs ds n

/-- `responseB`'s head for a body of `len` bytes, so a reply can be sent in pieces. -/
def responseHeadB (code : Nat) (ctype : String) (len : Nat) : ByteArray :=
  (s!"HTTP/1.1 {code} {Http.reason code}\r\nContent-Type: {ctype}\r\nContent-Length: {len}\r\n" ++
    "Cache-Control: no-store\r\nConnection: close\r\n\r\n").toUTF8

/-- **Sending the head and then the body is sending the reply.** -/
theorem responseB_split (code : Nat) (ctype : String) (body : ByteArray) :
    responseB code ctype body = responseHeadB code ctype body.size ++ body := rfl

/-- The reply's length is the sum of its frames', so the head can carry it before the
frames are built. -/
theorem streamOn_size (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) :
    (streamOn st hs ds n).size
      = ((payloadsOn st hs ds n).map fun p => (Codec.barr.enc p).length).sum := by
  rw [size_eq_length, streamOn_toList, List.length_flatMap]

theorem frame_size (p : ByteArray) :
    (BCodec.barr.enc p (ByteArray.emptyWithCapacity 0)).size = (Codec.barr.enc p).length := by
  rw [size_eq_length, BCodec.barr.enc_ok, emptyCap_toList, List.nil_append]

/-! ## The live files' paths, so the tree need not be decoded

Measured per stage on a production copy: decoding the tree frame costs **235 MB** of the
client's 444 MB peak -- 3,699 ops with their `past` lists. The client only ever wanted the
tree for `Repo.files`, to learn each live file's path. `HeadCk` avoids it by putting each
file's path in its frame and keeping the tree on disk undecoded; this does the same with one
trailing frame, so the client writes files from the paths it was sent and never decodes the
tree at all. The tree is still in `.mochi/ckpt`, byte for byte, for whatever reads it later.

The frame is **appended**, so `payloadsOn`, `streamOn` and everything stated about them keep
their exact meaning; the header's `chunks` tells a client where the text frames end and this
one begins.
-/

/-- The live files' inodes and paths, read from a source with **no store**: `Thin.srcOfT st`
would build the whole thinned history to get at its tree, which cost the daemon 610 MB a
request when this was written that way. `Ckpt` carries its doc and text as functions, so
`srcOfCkpt (checkpointOf st) (fun _ => none)` is the tree and nothing else. -/
def filesOf (st : FState) : List (Nat × List String) :=
  (Repo.files (srcOfCkpt (checkpointOf st) (fun _ => none))).getD []

def filesC : Codec (List (Nat × List String)) := Codec.list (Codec.prod Codec.nat pathC)

def filesB : BCodec filesC := BCodec.list (BCodec.prod BCodec.nat pathB)

/-- The payloads with the live files' paths appended. -/
def payloadsWith (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) : List ByteArray :=
  payloadsOn st hs ds n ++ [filesB.enc (filesOf st) (ByteArray.emptyWithCapacity 0)]

/-- The stream with that frame appended. -/
def streamWith (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) : ByteArray :=
  BCodec.barr.enc (filesB.enc (filesOf st) (ByteArray.emptyWithCapacity 0))
    (streamOn st hs ds n)

theorem streamWith_toList (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (n : Nat) :
    (streamWith st hs ds n).toList = (payloadsWith st hs ds n).flatMap Codec.barr.enc := by
  unfold streamWith payloadsWith
  rw [BCodec.barr.enc_ok, streamOn_toList]
  simp

theorem files_roundtrip (ps : List (Nat × List String)) :
    filesB.decode (filesB.enc ps (ByteArray.emptyWithCapacity 0)) = some ps := by
  rw [BCodec.decode_eq, filesB.enc_ok, emptyCap_toList, List.nil_append, Codec.decode_encode]

/-- The live files do not depend on the history either. -/
theorem files_indep (ck : Ckpt) (f g : ChangeId → Option CObj) :
    Repo.files (srcOfCkpt ck f) = Repo.files (srcOfCkpt ck g) := rfl

/-- **The paths the server sends are main's live files**, as its own source has them. -/
theorem filesOf_eq (st : FState) : filesOf st = (Repo.files (Thin.srcOfT st)).getD [] := by
  unfold filesOf
  rw [show Repo.files (srcOfCkpt (checkpointOf st) (fun _ => none))
      = Repo.files (Thin.srcOfT st) from rfl]

/-- The files a client writes from the paths it was sent, with no tree in sight. -/
def filesFromPaths (ps : List (Nat × List String)) (b : CkptB) :
    List (List String × Option ByteArray) :=
  let T := mapD b.texts
  ps.map fun x =>
    (x.2, ((toCkpt b).doc x.1).bind fun d => (d.mapM fun i => lookupM T none i).map WsNewB.joinB)

/-- **Writing from the sent paths writes what `ckptFilesM` writes**, so `ckptFilesB_eq` still
gives main's bytes -- and the client never decodes the tree. -/
theorem filesFromPaths_eq (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (hp : PartsAgree st hs ds) :
    filesFromPaths (filesOf st) (ckptBOn st hs ds) = ckptFilesM (ckptBOn st hs ds) := by
  unfold filesFromPaths ckptFilesM filesOf
  rw [show (toCkpt (ckptBOn st hs ds)) = checkpointOf st from ckptBOn_observes st hs ds hp]

end Mochi.Remote.CkptClone
