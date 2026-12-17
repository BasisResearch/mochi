import Mochi.Forge.Thin
import Mochi.Forge.Api
import Mochi.Remote.CkptTexts

/-!
# The checkpoint clone: what the client holds, and that it answers as the server

C27-R-clone-ckpt, the slice Kiran approved on C27-D-clone-checkpoint. Today a
clone receives the whole objects file and validates every change in it: on a
production copy the client holds the payload about five times over (receive
68 MB, decode 130 MB, apply 286 MB on a 65 MB store) and on Cove that is
841.57 MiB and 14.6 s. The contained fixes are all taken -- `appendShared`
already shares empty sides, `upgradeDecoded` already avoids a second decode, and
`checkLoad` already validates through `bootScan` without building an `FState` --
so what is left is structural: the client receives and validates the whole
history.

A checkpoint clone receives main's content at a checkpoint change plus the log
from it, and fetches older changes on demand. The client store is then partial,
so `pull_eq`'s byte-equality cannot hold of it. **It is not weakened**:
`pullReply_spec`, `pull_eq` and `pullApply_batch` are untouched and keep
governing `pull` and `clone --full`. This path gets its own guarantee, which is
observational: for *every* query, the client's answer is the server's.

## Layering

`Ckpt` here is the **semantic** checkpoint -- it carries `doc` and `text` as the
functions a `Repo.Src` wants. Its wire form and the round trip belong in a
separate layer, exactly as `RespB` sits under `Resp`, so that this file proves
what the client *answers* and the encoding proves what it *receives*.

## Option B1: a checkpoint ships only main's texts

Kiran approved B1 (2026-12-16). A checkpoint used to carry `st.texts` **whole**
-- on Cove 207.8 MB of a 222.4 MB payload, and on a production copy the
checkpoint came out 10 percent *bigger* than the whole objects file -- because
`Api.answer` reads `src.text` at the lines of changes that are no longer live.
Main's own line ids are 756,747 of Cove's 2,293,393 texts, so shipping only
those is 2.7x on the wire.

The texts the checkpoint does not carry come from the objects the client
**fetches**, which is what forces the one statement change Kiran approved: the
fetch is `ChangeId → Option CObj` rather than `ChangeId → Option (Change R)`,
because `Change R` has no texts (they live on `CObj.texts` and `Thin.expandT`
drops them on the way). `srcOfCkpt` then reads `text` from the checkpoint **and
the fetched objects**, and `srcOfCkpt_eq` stops being `rfl`: it rests on
`TextsOK` (`Mochi/Remote/CkptTexts.lean`), the store-level fact that every text
the store holds is one a change it holds carries, which `textsOK_load` proves of
every state `mochi` loads.

`Ckpt.text` is accordingly `Nat → Option (Option Bytes)`: the outer `none` means
**this checkpoint does not carry that id** (ask the fetch), and `some none`
means it carries that the store has no text there. That is the same distinction
`CkptB.docs` already draws between a conflicted key and a key the head never
heard of, and for the same reason -- conflating them would let a client answer
from a text it never received.
-/

namespace Mochi.Remote.CkptClone

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo

/-! ## Which texts a checkpoint carries -/

/-- A list with its duplicates removed, through a hash set: the line ids main's
documents name run to 756,747 on Cove, and `List.eraseDups` on that is
quadratic. -/
def dedupH (l : List Nat) : List Nat := (Std.HashSet.ofList l).toList

theorem mem_dedupH {l : List Nat} {x : Nat} : x ∈ dedupH l ↔ x ∈ l := by
  rw [dedupH, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]

/-- **The line ids a checkpoint carries texts for**: the ids main's documents
name, which is what `Views.raws`, `Views.rawOf` and a checkout read. Everything
else is on the fetched objects (`TextsOK`). -/
def ckptTextIds (st : FState) : List Nat :=
  dedupH (st.head.keys.flatMap fun p => (FL.flatten st.env (st.head.get p).asLines).getD [])

/-- A key the head has no entry for reads as the empty document, so it names no
line id. The `fileKey`-shaped case is `head_doc_off`; this is the same fact at
an arbitrary path, which is what `ckptTextIds`' coverage needs. -/
theorem head_doc_off_path (st : FState) (p : Path) (h : p ∉ st.head.keys) :
    FL.flatten st.env (st.head.get p).asLines = some [] := by
  have hm : st.head.get p = FRC.empty p := by
    unfold PMapF.get
    rw [Std.HashMap.getD_eq_getD_getElem?,
      Std.HashMap.getElem?_eq_none (by simpa [Std.HashMap.mem_keys] using h)]
    rfl
  have hl : (FRC.empty p).asLines = FL.empty := by cases p <;> rfl
  rw [hm, hl]
  simp [FL.flatten, FL.empty, FL.zombie, FL.order, FL.ops, FL.liveOf, FL.rankedOK, FL.chainF,
    FL.walk, aKey, FL.rankList, FL.withRank]

/-- **Every line id one of main's documents names is carried.** -/
theorem mem_ckptTextIds (st : FState) (p : Path) (d : Lines.Doc)
    (hd : FL.flatten st.env (st.head.get p).asLines = some d) (x : Nat) (hx : x ∈ d) :
    x ∈ ckptTextIds st := by
  by_cases hp : p ∈ st.head.keys
  · exact mem_dedupH.mpr (List.mem_flatMap.mpr ⟨p, hp, by rw [hd]; exact hx⟩)
  · rw [head_doc_off_path st p hp] at hd
    cases Option.some.inj hd
    exact absurd hx (by simp)

/-! ## What the client holds -/

/-- What a checkpoint clone holds: main's content at the checkpoint, the order
of the changes it commits to, and main's id list. The history itself is not
here; it is fetched. -/
structure Ckpt where
  /-- The store order up to and including the checkpoint, then the suffix's. -/
  order : List ChangeId
  /-- `main`, as the server has it. -/
  main : List ChangeId
  /-- Each live key's lines on main. -/
  doc : Nat → Option Lines.Doc
  /-- Main's tree ops. -/
  tree : List Tree.Op
  /-- The texts main uses. **`none` means the checkpoint does not carry that id
  at all** -- the fetched objects supply it (B1) -- and `some none` means it
  carries that the store has no text there. A checkpoint ships only main's
  texts, so the two have to stay distinguishable, exactly as `CkptB.docs` keeps
  "conflicted" apart from "never heard of". -/
  text : Nat → Option (Option Bytes)
  /-- Per committed change, the hash of its object as the store's own
  content-addressed `objs` keys it: `objHash (cobjC.enc o)`. This is what lets
  a client CHECK a fetched object instead of trusting it. -/
  hashes : ChangeId → Option Cli.Hash

/-- The checkpoint the server builds from its own state. Its content is taken
from the same fields `Thin.srcOfT` reads, so a client holding it can answer from
exactly the same data -- except the texts, of which it carries main's
(`ckptTextIds`) and leaves the rest to the fetch. -/
def checkpointOf (st : FState) : Ckpt :=
  { order := st.storeOrder.toList
    main := st.main.toList
    doc := fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines
    tree := (st.head.get treePath).treeOps.toList
    text := fun x => if x ∈ ckptTextIds st then some (st.texts[x]?.map (·.toList)) else none
    hashes := fun i => (st.changes[i]?).map fun o => objHash (cobjC.enc o) }

/-- A fetch oracle agrees with the server when it returns, for every change id,
the object the server's store holds there.

**B1 (approved by Kiran, 2026-12-16): the fetch is `ChangeId → Option CObj`**,
not `ChangeId → Option (Change R)`. A checkpoint carrying only main's texts has
to get the rest from the fetch, and `Change R` has none: they live on
`CObj.texts` and `Thin.expandT` drops them. The fetch is also what the code
already has -- `/api/ckpt/obj/N` serves `cobjB.enc o` and the client decodes it
to a `CObj` before thinning -- so the thinning simply moves inside `srcOfCkpt`,
and this predicate gets *simpler* than the `expandT`-mapped form it replaces.

This is *derived*, not assumed: `checked_fetch_agrees` below gets it from
checking each fetched object's hash against the checkpoint's commitment, under
the same pointwise `objHash` non-collision hypothesis `pull_eq` takes. -/
def FetchAgrees (st : FState) (fetch : ChangeId → Option CObj) : Prop :=
  ∀ i, fetch i = st.changes[i]?

/-- A text the checkpoint does not carry, read off the fetched objects: the last
change in the committed order that carries the id wins, and within one change
the first entry wins -- which is exactly how `submit` resolves them, and what
`CkptTexts.textAt` says the store itself does. -/
def fetchText (ck : Ckpt) (fetch : ChangeId → Option CObj) (x : Nat) : Option Bytes :=
  ck.order.reverse.findSome? fun i => (fetch i).bind fun o => (o.texts.lookup x).map (·.toList)

/-- The source a checkpoint client answers from: the checkpoint's content, with
the store rebuilt by fetching each change in the committed order, and each text
taken from the checkpoint where it carries one and from the fetched objects
where it does not. -/
def srcOfCkpt (ck : Ckpt) (fetch : ChangeId → Option CObj) : Src :=
  ⟨ck.order.filterMap fun i => (fetch i).map Thin.expandT, ck.main, ck.doc, ck.tree,
    fun x => (ck.text x).getD (fetchText ck fetch x)⟩

/-- The same step at the shape `fetchText` has it: a text read off an object,
mapped to bytes, is the object's text mapped to bytes. -/
theorem findSome?_bind_texts {α : Type} (g : α → Option CObj) (x : Nat) :
    ∀ l : List α,
      (l.findSome? fun i => (g i).bind fun o => (o.texts.lookup x).map (·.toList))
        = (l.findSome? fun i => (g i).bind fun o => o.texts.lookup x).map (·.toList)
  | [] => rfl
  | a :: l => by
    rw [List.findSome?_cons, List.findSome?_cons, findSome?_bind_texts g x l]
    cases g a with
    | none => rfl
    | some o =>
      simp only [Option.bind_some]
      cases o.texts.lookup x <;> simp

/-- A text the fetch supplies, when the fetch is the server's own store, is the
text the store resolves (`CkptTexts.textAt`). -/
theorem fetchText_textAt (st : FState) (fetch : ChangeId → Option CObj)
    (hf : FetchAgrees st fetch) (x : Nat) :
    fetchText (checkpointOf st) fetch x = (textAt st x).map (·.toList) := by
  have h : fetch = fun i => st.changes[i]? := funext hf
  subst h
  exact findSome?_bind_texts _ x st.storeOrder.toList.reverse

/-- **The reconstructed source is the server's.** Everything else here follows
from this one equality, which is the point of stating the guarantee
observationally: a `Src` is determined by what it answers, so two sources that
are equal answer every query alike.

B1: this is no longer `rfl`. The texts the checkpoint does not carry are read
off the fetched objects, so the equality rests on `TextsOK` -- every text the
store holds is one that a change it holds carries, resolved in submission order
-- which `textsOK_load` proves of every state `mochi` loads. No assumption is
added: `TextsOK` is a theorem about the store, not a hypothesis about the
server. -/
theorem srcOfCkpt_eq (st : FState) (fetch : ChangeId → Option CObj)
    (hf : FetchAgrees st fetch) (hok : TextsOK st) :
    srcOfCkpt (checkpointOf st) fetch = Thin.srcOfT st := by
  have hstore : fetch = fun i => st.changes[i]? := funext hf
  show Src.mk _ _ _ _ _ = Src.mk _ _ _ _ _
  congr 1
  · rw [hstore]; rfl
  · funext x
    show ((checkpointOf st).text x).getD _ = _
    show (if x ∈ ckptTextIds st then some (st.texts[x]?.map (·.toList)) else none).getD _ = _
    by_cases hx : x ∈ ckptTextIds st
    · rw [if_pos hx]; rfl
    · rw [if_neg hx, Option.getD_none, fetchText_textAt st fetch hf, ← hok x]

/-- **Observational equivalence over every query.** For every `Api.Query` --
changes, files, conflicts, blame, bundle, tree, history, change, search,
histories, raw and raws, the whole read surface, not a chosen subset -- a
checkpoint client's answer is the server's. -/
theorem ckpt_observes (st : FState) (fetch : ChangeId → Option CObj)
    (hf : FetchAgrees st fetch) (hok : TextsOK st) (q : Api.Query) :
    Api.answer (srcOfCkpt (checkpointOf st) fetch) q = Api.answer (Thin.srcOfT st) q :=
  congrArg (fun s => Api.answer s q) (srcOfCkpt_eq st fetch hf hok)

/-! ## The fetch is checked, not trusted

`FetchAgrees` is an equality at *every* id, so a hash check alone is not enough:
it gives soundness (what came back is the server's) but says nothing about an id
the fetch simply declines to answer. `CheckedFetch` therefore has both halves,
and both are things the client can verify locally against the checkpoint it
already holds -- the first by hashing the bytes it received, the second by
seeing that it got an answer for every id the checkpoint commits to.
-/

/-- A fetch the client has checked against the checkpoint's commitments: every
answer hashes to the committed hash, and every committed id was answered. -/
def CheckedFetch (ck : Ckpt) (fetch : ChangeId → Option Bytes) : Prop :=
  (∀ i b, fetch i = some b → ck.hashes i = some (objHash b)) ∧
  (∀ i h, ck.hashes i = some h → (fetch i).isSome)

/-- What the client reconstructs from checked bytes, with the store's own codec.
B1: it stops at the `CObj`, because the texts are on it and `srcOfCkpt` is what
thins now. -/
def fetchedChange (fetch : ChangeId → Option Bytes) (i : ChangeId) : Option CObj :=
  (fetch i).bind cobjC.decode

/-- Where the server has nothing, a checked fetch has nothing: an answer there
would contradict the checkpoint's own commitment. Soundness alone gives this. -/
theorem checked_fetch_none (st : FState) (fetch : ChangeId → Option Bytes)
    (hchk : CheckedFetch (checkpointOf st) fetch) (i : ChangeId)
    (ho : st.changes[i]? = none) : fetch i = none := by
  cases hb : fetch i with
  | none => rfl
  | some b =>
    have := hchk.1 i b hb
    simp [checkpointOf, ho] at this

/-- Where the server has a change, a checked fetch returns exactly its bytes.
This is the step both `checked_fetch_agrees` and `fetchHistory_full` rest on, so
it is stated once rather than reproved inside each. -/
theorem checked_fetch_bytes (st : FState) (fetch : ChangeId → Option Bytes)
    (hchk : CheckedFetch (checkpointOf st) fetch)
    (hcol : ∀ i b o, fetch i = some b → st.changes[i]? = some o →
      objHash b = objHash (cobjC.enc o) → b = cobjC.enc o)
    (i : ChangeId) (o : CObj) (ho : st.changes[i]? = some o) :
    fetch i = some (cobjC.enc o) := by
  have hh : (checkpointOf st).hashes i = some (objHash (cobjC.enc o)) := by
    simp [checkpointOf, ho]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hchk.2 i _ hh)
  have : b = cobjC.enc o := hcol i b o hb ho (by
    have := hchk.1 i b hb
    rw [hh] at this
    exact (Option.some_inj.mp this).symm)
  rw [hb, this]

/-- **A checked fetch agrees with the server, on no new assumption.** The only
hypothesis beyond the check is that `objHash` does not collide at the pairs
actually compared -- the same shape `pull_eq` already takes
(`objHash (co.take lo.length) = objHash lo → co.take lo.length = lo`), not
global injectivity. So this path adds nothing to `docs/TCB.md`. -/
theorem checked_fetch_agrees (st : FState) (fetch : ChangeId → Option Bytes)
    (hchk : CheckedFetch (checkpointOf st) fetch)
    (hcol : ∀ i b o, fetch i = some b → st.changes[i]? = some o →
      objHash b = objHash (cobjC.enc o) → b = cobjC.enc o) :
    FetchAgrees st (fetchedChange fetch) := by
  intro i
  cases ho : st.changes[i]? with
  | none => simp [fetchedChange, checked_fetch_none st fetch hchk i ho]
  | some o => simp [fetchedChange, checked_fetch_bytes st fetch hchk hcol i o ho,
      Codec.decode_encode]


/-! ## The checkpoint commits to itself, and backfill verifies

The checkpoint arrives from the server, and today's `pull` checks what it
receives by `objHash`; a checkpoint needs the same. What it commits to has to be
*finite*, so that a client can recompute it: the order it covers, the object
hash of each change in that order, and `main`. That determines the history, and
the history determines the state, so committing to it is committing to the
state -- transitively, which is the only form a semantic `Ckpt` can carry.
-/

/-- The commitment's content, as bytes a client can recompute. -/
def commitC : Codec (List ChangeId × List Hash × List ChangeId) :=
  Codec.prod (Codec.list Codec.nat) (Codec.prod (Codec.list Codec.bytes) (Codec.list Codec.nat))

def contentOf (ck : Ckpt) : List ChangeId × List Hash × List ChangeId :=
  (ck.order, ck.order.filterMap ck.hashes, ck.main)

/-- The hash a checkpoint's own content gives. -/
def contentHash (ck : Ckpt) : Hash := objHash (commitC.enc (contentOf ck))

def ckptMismatchMsg : String :=
  "refusing the remote's checkpoint: it does not match the commitment it carries\n"

def backfillMismatchMsg : String :=
  "refusing the backfilled history: replaying it does not reproduce the checkpoint\n"

/-- A received checkpoint is accepted only if its content hashes to the
commitment the server claimed for it. -/
def acceptCkpt (ck : Ckpt) (claimed : Hash) : Except String Ckpt :=
  if contentHash ck = claimed then .ok ck else .error ckptMismatchMsg

/-- **A checkpoint that does not match its commitment is refused.** -/
theorem ckpt_arrival_checked (ck : Ckpt) (claimed : Hash) (h : contentHash ck ≠ claimed) :
    acceptCkpt ck claimed = .error ckptMismatchMsg := by
  simp [acceptCkpt, h]

/-- **The server's own checkpoint is accepted**, so the check refuses forgeries
rather than honest checkpoints. -/
theorem checkpointOf_commit (st : FState) :
    acceptCkpt (checkpointOf st) (contentHash (checkpointOf st)) = .ok (checkpointOf st) := by
  simp [acceptCkpt]

/-- Replaying the fetched history, hashed the same way the checkpoint commits. -/
def replayHash (ck : Ckpt) (fetch : ChangeId → Option Bytes) : Hash :=
  objHash (commitC.enc (ck.order, ck.order.filterMap (fun i => (fetch i).map objHash), ck.main))

/-- Backfill to a full history: refuse unless replaying what was fetched
reproduces the checkpoint's own commitment. -/
def backfill (ck : Ckpt) (fetch : ChangeId → Option Bytes) : Except String (List Bytes) :=
  if replayHash ck fetch = contentHash ck then .ok (ck.order.filterMap fetch)
  else .error backfillMismatchMsg

/-- **It refuses loudly** when the replay does not reproduce the checkpoint. -/
theorem backfill_refuses_mismatch (ck : Ckpt) (fetch : ChangeId → Option Bytes)
    (h : replayHash ck fetch ≠ contentHash ck) :
    backfill ck fetch = .error backfillMismatchMsg := by
  simp [backfill, h]

/-- **`fetch-history` restores the server's objects.** On success the bytes are
exactly the server's object for every change it covers, in the server's order --
so a checkpoint clone is never a dead end, and `pull_eq`'s byte-equality is one
command away.

This is byte-equality of the objects themselves, not of a packed objects *file*:
the file's framing is the wire layer's business, which is where the round trip
for it belongs. -/
theorem fetchHistory_full (st : FState) (fetch : ChangeId → Option Bytes)
    (hchk : CheckedFetch (checkpointOf st) fetch)
    (hcol : ∀ i b o, fetch i = some b → st.changes[i]? = some o →
      objHash b = objHash (cobjC.enc o) → b = cobjC.enc o)
    (objs : List Bytes) (h : backfill (checkpointOf st) fetch = .ok objs) :
    objs = (checkpointOf st).order.filterMap
      (fun i => (st.changes[i]?).map (fun o => cobjC.enc o)) := by
  have hfetch : fetch = fun i => (st.changes[i]?).map (fun o => cobjC.enc o) := by
    funext i
    cases ho : st.changes[i]? with
    | none => simp [checked_fetch_none st fetch hchk i ho]
    | some o => simp [checked_fetch_bytes st fetch hchk hcol i o ho]
  subst hfetch
  simp only [backfill] at h
  split at h
  · exact (Except.ok.inj h).symm ▸ rfl
  · exact absurd h (by simp)

/-! ## Offline: refuse rather than answer from a partial history

With no server reachable, a checkpoint client still holds main's content, so
some queries are answerable and some are not. The dangerous move is to answer
the unanswerable ones from an empty history: that is how `droppedH` over
`LogF.srcH` returns `[]` whatever the store really holds (recorded on
C27-R-items-shared), and it is wrong rather than slow. So the classification
below is conservative -- only the queries that provably do not read the store at
all are answered, and everything else refuses with a message naming both ways
to get the history.
-/

/-- The route names, so the message cannot drift from the commands. -/
def fullRoute : String := "mochi clone --full"
def backfillRoute : String := "mochi fetch-history"

def offlineMsg : String :=
  "this is a checkpoint clone and the older history is on the server: run " ++
  backfillRoute ++ " to backfill to a full store, or clone with " ++ fullRoute ++ "\n"

/-- **The checkpoint carries a text for every line id its documents name**, so a
read of main's content never falls through to the fetch.

This is what B1 costs in hypotheses and it is the honest price: a checkpoint
that ships only main's texts is fetch-independent exactly where it owns the
texts, and `textsOwned_checkpointOf` is why the server's own checkpoint does.
Stated as `isSome` of `Ckpt.text`, which is the field's outer `Option` -- "this
checkpoint carries that id" -- and not of the text itself, so a line main holds
with no text in the store is still owned and still answers `none`. -/
def TextsOwned (ck : Ckpt) : Prop :=
  ∀ f d, ck.doc f = some d → ∀ x ∈ d, (ck.text x).isSome

/-- **The server's own checkpoint owns main's texts**, by `ckptTextIds`'
coverage: an inode's document is `FL.flatten` of the head's entry, and every id
it names is in the list the checkpoint tabulates its texts over. -/
theorem textsOwned_checkpointOf (st : FState) : TextsOwned (checkpointOf st) := by
  intro f d hd x hx
  have hmem : x ∈ ckptTextIds st := mem_ckptTextIds st (fileKey f) d hd x hx
  show Option.isSome
      (if x ∈ ckptTextIds st then some (st.texts[x]?.map (·.toList)) else none) = true
  rw [if_pos hmem]
  rfl

theorem mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      mapM_congr_mem l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A file's bytes do not depend on the history, given that the checkpoint owns
the texts its documents name: `Views.rawOf` reads the doc and those texts and
never `src.store`. -/
theorem rawOf_indep (ck : Ckpt) (hown : TextsOwned ck) (f g : ChangeId → Option CObj) (n : Nat) :
    Views.rawOf (srcOfCkpt ck f) n = Views.rawOf (srcOfCkpt ck g) n := by
  show (ck.doc n).bind
      (fun d => (d.mapM (srcOfCkpt ck f).text).bind fun ls => some (joinLines ls))
    = (ck.doc n).bind
      (fun d => (d.mapM (srcOfCkpt ck g).text).bind fun ls => some (joinLines ls))
  cases hc : ck.doc n with
  | none => rfl
  | some d =>
    have hm : d.mapM (srcOfCkpt ck f).text = d.mapM (srcOfCkpt ck g).text :=
      mapM_congr_mem d fun x hx => by
        show (ck.text x).getD _ = (ck.text x).getD _
        cases ht : ck.text x with
        | none => exact absurd (hown n d hc x hx) (by rw [ht]; simp)
        | some t => rfl
    show ((d.mapM (srcOfCkpt ck f).text).bind fun ls => some (joinLines ls))
      = ((d.mapM (srcOfCkpt ck g).text).bind fun ls => some (joinLines ls))
    rw [hm]

/-- Queries whose answer reads only main's content -- the tree, each live key's
doc, and the texts -- and never `src.store`.

`conflicts` is deliberately NOT here, and the proof of `headOnly_indep` is what
caught that: `Repo.conflictedInodes` ranges over `nidOf src.store`
(Forge/Repo.lean:120), so an offline client answering it from an empty history
would range over nothing and report NO CONFLICTS -- wrong, not slow, and the
same shape as `droppedH` over `LogF.srcH` returning `[]` whatever the store
holds (C27-R-items-shared). It refuses instead. -/
def headOnly : Api.Query → Bool
  | .files | .raws => true
  | .tree _ | .raw _ => true
  | _ => false

/-- **A head-only query does not depend on the history at all**: its answer is
the same whatever the fetch returns, which is why it is safe to answer with no
server.

B1 adds `TextsOwned`, and it is not a formality: `raw` and `raws` read
`src.text`, which a checkpoint shipping only main's texts answers from the fetch
off the ids it owns. `textsOwned_checkpointOf` discharges it for the server's own
checkpoint, which is what the client rebuilds (`ckptBOn_observes`). -/
theorem headOnly_indep (ck : Ckpt) (hown : TextsOwned ck) (f g : ChangeId → Option CObj) :
    ∀ q : Api.Query, headOnly q = true →
      Api.answer (srcOfCkpt ck f) q = Api.answer (srcOfCkpt ck g) q := by
  have hraws : Views.raws (srcOfCkpt ck f) = Views.raws (srcOfCkpt ck g) := by
    show ((Repo.files (srcOfCkpt ck f)).getD []).map
        (fun x => (x.2, Views.rawOf (srcOfCkpt ck f) x.1))
      = ((Repo.files (srcOfCkpt ck g)).getD []).map
        (fun x => (x.2, Views.rawOf (srcOfCkpt ck g) x.1))
    rw [show Repo.files (srcOfCkpt ck f) = Repo.files (srcOfCkpt ck g) from rfl]
    refine List.map_congr_left fun x _ => ?_
    rw [rawOf_indep ck hown f g x.1]
  intro q h
  cases q with
  | files => rfl
  | tree _ => rfl
  | raw p =>
    show (match Api.resolve (srcOfCkpt ck f) p with
      | none => Wire.Answer.noFile p
      | some n => .raw p ((Views.rawOf (srcOfCkpt ck f) n).map Api.bytesOut))
      = (match Api.resolve (srcOfCkpt ck g) p with
      | none => Wire.Answer.noFile p
      | some n => .raw p ((Views.rawOf (srcOfCkpt ck g) n).map Api.bytesOut))
    rw [show Api.resolve (srcOfCkpt ck f) p = Api.resolve (srcOfCkpt ck g) p from rfl]
    cases Api.resolve (srcOfCkpt ck g) p with
    | none => rfl
    | some n =>
      show Wire.Answer.raw p ((Views.rawOf (srcOfCkpt ck f) n).map Api.bytesOut)
        = Wire.Answer.raw p ((Views.rawOf (srcOfCkpt ck g) n).map Api.bytesOut)
      rw [rawOf_indep ck hown f g n]
  | raws =>
    show Wire.Answer.raws ((Views.raws (srcOfCkpt ck f)).map
        (fun x => (x.1, x.2.map Api.bytesOut)))
      = Wire.Answer.raws ((Views.raws (srcOfCkpt ck g)).map
        (fun x => (x.1, x.2.map Api.bytesOut)))
    rw [hraws]
  | _ => simp [headOnly] at h

/-- What an offline checkpoint client answers: head-only queries from the
checkpoint, everything else refused. -/
def answerOffline (ck : Ckpt) (q : Api.Query) : Except String Wire.Answer :=
  if headOnly q then .ok (Api.answer (srcOfCkpt ck (fun _ => none)) q)
  else .error offlineMsg

/-- **A query needing older history refuses**, and never answers from a partial
history. -/
theorem ckpt_offline_refuses (ck : Ckpt) (q : Api.Query) (h : headOnly q = false) :
    answerOffline ck q = .error offlineMsg := by
  simp [answerOffline, h]

/-- **The refusal names both routes out**, literally: the message is built from
the two route constants, so it cannot drift from the commands it points at. -/
theorem offlineMsg_names :
    offlineMsg =
      "this is a checkpoint clone and the older history is on the server: run " ++
      backfillRoute ++ " to backfill to a full store, or clone with " ++ fullRoute ++ "\n" := rfl

/-- **And what it does answer offline is what it would answer with the server.**
This is the half that matters for safety: an offline answer is never wrong. -/
theorem answerOffline_sound (ck : Ckpt) (hown : TextsOwned ck)
    (fetch : ChangeId → Option CObj) (q : Api.Query) (h : headOnly q = true) :
    answerOffline ck q = .ok (Api.answer (srcOfCkpt ck fetch) q) := by
  simp [answerOffline, h, headOnly_indep ck hown (fun _ => none) fetch q h]

end Mochi.Remote.CkptClone
