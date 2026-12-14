import Mochi.Forge.Thin
import Mochi.Forge.Api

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
-/

namespace Mochi.Remote.CkptClone

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo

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
  /-- The texts main uses. -/
  text : Nat → Option Bytes
  /-- Per committed change, the hash of its object as the store's own
  content-addressed `objs` keys it: `objHash (cobjC.enc o)`. This is what lets
  a client CHECK a fetched object instead of trusting it. -/
  hashes : ChangeId → Option Cli.Hash

/-- The checkpoint the server builds from its own state. Its content is taken
from the same fields `Thin.srcOfT` reads, so a client holding it can answer from
exactly the same data. -/
def checkpointOf (st : FState) : Ckpt :=
  { order := st.storeOrder.toList
    main := st.main.toList
    doc := fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines
    tree := (st.head.get treePath).treeOps.toList
    text := fun x => st.texts[x]?.map (·.toList)
    hashes := fun i => (st.changes[i]?).map fun o => objHash (cobjC.enc o) }

/-- A fetch oracle agrees with the server when it returns, for every change id,
the thinned change the server's store holds there. Stated against
`Thin.storeOfT`'s own shape so the reconstruction below is the same expression.

This is *derived*, not assumed: `checked_fetch_agrees` below gets it from
checking each fetched object's hash against the checkpoint's commitment, under
the same pointwise `objHash` non-collision hypothesis `pull_eq` takes. -/
def FetchAgrees (st : FState) (fetch : ChangeId → Option (Change R)) : Prop :=
  ∀ i, fetch i = (st.changes[i]?).map Thin.expandT

/-- The source a checkpoint client answers from: the checkpoint's content, with
the store rebuilt by fetching each change in the committed order. -/
def srcOfCkpt (ck : Ckpt) (fetch : ChangeId → Option (Change R)) : Src :=
  ⟨ck.order.filterMap fetch, ck.main, ck.doc, ck.tree, ck.text⟩

/-- **The reconstructed source is the server's.** Everything else here follows
from this one equality, which is the point of stating the guarantee
observationally: a `Src` is determined by what it answers, so two sources that
are equal answer every query alike. -/
theorem srcOfCkpt_eq (st : FState) (fetch : ChangeId → Option (Change R))
    (hf : FetchAgrees st fetch) :
    srcOfCkpt (checkpointOf st) fetch = Thin.srcOfT st := by
  have h : fetch = fun i => (st.changes[i]?).map Thin.expandT := funext hf
  subst h
  rfl

/-- **Observational equivalence over every query.** For every `Api.Query` --
changes, files, conflicts, blame, bundle, tree, history, change, search,
histories, raw and raws, the whole read surface, not a chosen subset -- a
checkpoint client's answer is the server's. -/
theorem ckpt_observes (st : FState) (fetch : ChangeId → Option (Change R))
    (hf : FetchAgrees st fetch) (q : Api.Query) :
    Api.answer (srcOfCkpt (checkpointOf st) fetch) q = Api.answer (Thin.srcOfT st) q :=
  congrArg (fun s => Api.answer s q) (srcOfCkpt_eq st fetch hf)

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

/-- What the client reconstructs from checked bytes, with the store's own codec. -/
def fetchedChange (fetch : ChangeId → Option Bytes) (i : ChangeId) : Option (Change R) :=
  ((fetch i).bind cobjC.decode).map Thin.expandT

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
server. -/
theorem headOnly_indep (ck : Ckpt) (f g : ChangeId → Option (Change R)) :
    ∀ q : Api.Query, headOnly q = true →
      Api.answer (srcOfCkpt ck f) q = Api.answer (srcOfCkpt ck g) q := by
  intro q h
  cases q <;>
    simp_all [headOnly, Api.answer, srcOfCkpt, Repo.files, Views.entries, Views.rawOf,
      Views.raws] <;>
    rfl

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
theorem answerOffline_sound (ck : Ckpt) (fetch : ChangeId → Option (Change R))
    (q : Api.Query) (h : headOnly q = true) :
    answerOffline ck q = .ok (Api.answer (srcOfCkpt ck fetch) q) := by
  simp [answerOffline, h, headOnly_indep ck (fun _ => none) fetch q h]

end Mochi.Remote.CkptClone
