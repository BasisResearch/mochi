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
    texts := tab (ckptTextIds st) fun x => st.texts[x]?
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
    texts := tab (ckptTextIds st) fun x => st.texts[x]?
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

/-! ### Extending the kept hashes a landing at a time

Rebuilding the kept parts after a landing re-hashes every change: 13.8 s of a 17.5 s
rebuild on Cove, for one new object. A kept list can be carried across a landing
instead, because a change's object never changes once it is submitted, and the only
thing the checkpoint needs of the list is that its **lookups** answer what the state
answers (`HashesAgree`) -- not that it is the list `hashesF` would have built.

ONE CORRECTION to the shape posted on the board, found while proving it. The kept list
is `List (ChangeId × Hash)`, not `List (ChangeId × Option Hash)`, and soundness is over
**membership** rather than over `lookup`:

* with `Option` values, `hashesExt` had to drop `none` entries, and dropping the first
  entry for a key exposes a *later* entry for the same key -- which a `lookup`-shaped
  soundness premise says nothing about, so the extended list could answer with a hash
  nothing had constrained;
* and a `none` entry for a change the store gained since would break
  `hashesSound_mono`, which is the whole point of the premise.

A list that cannot carry a `none` has neither hazard, and `CkptB.hashes` keeps its
`Option` type (`toOpt` puts it back), so nothing on the wire or in any landed statement
moves.
-/

/-- A kept list as `CkptB.hashes` wants it. -/
def toOpt (hs : List (ChangeId × Hash)) : List (ChangeId × Option Hash) :=
  hs.map fun p => (p.1, some p.2)

theorem lookup_toOpt : ∀ (hs : List (ChangeId × Hash)) (i : ChangeId),
    (toOpt hs).lookup i = (hs.lookup i).map some
  | [], _ => rfl
  | p :: hs, i => by
    show (List.lookup i ((p.1, some p.2) :: toOpt hs)) = _
    by_cases h : i = p.1
    · subst h; simp [List.lookup]
    · have hb : (i == p.1) = false := beq_eq_false_iff_ne.mpr h
      simp only [List.lookup, hb, lookup_toOpt hs i]

theorem lookup_mem {β : Type} (l : List (ChangeId × β)) {i : ChangeId} {v : β}
    (h : l.lookup i = some v) : (i, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem lookup_isSome_of_mem {β : Type} : ∀ (l : List (ChangeId × β)) {i : ChangeId} {v : β},
    (i, v) ∈ l → (l.lookup i).isSome = true
  | p :: l, i, v, h => by
    by_cases hx : i = p.1
    · subst hx; simp [List.lookup]
    · have hb : (i == p.1) = false := beq_eq_false_iff_ne.mpr hx
      rcases List.mem_cons.mp h with he | h
      · exact absurd (congrArg Prod.fst he) hx
      · simp only [List.lookup, hb]; exact lookup_isSome_of_mem l h

theorem mem_keys_of_get {β : Type} (m : Std.HashMap ChangeId β) {i : ChangeId} {v : β}
    (h : m[i]? = some v) : i ∈ m.keys := by
  rw [Std.HashMap.mem_keys]
  exact Std.HashMap.mem_iff_contains.mpr (by rw [Std.HashMap.contains_eq_isSome_getElem?, h]; rfl)

/-- **Sound**: every hash the list names is this state's hash for that change. It need
not be complete; `hashesExt` fills in the rest. Stated over membership, so that nothing
the list holds anywhere can be unsound. -/
def HashesSound (st : FState) (hs : List (ChangeId × Hash)) : Prop :=
  ∀ p ∈ hs, (checkpointOf st).hashes p.1 = some p.2

/-- **Agreeing**: what the checkpoint actually needs -- the list answers what the state
answers, at every change id. -/
def HashesAgree (st : FState) (hs : List (ChangeId × Option Hash)) : Prop :=
  ∀ i, lookupD hs none i = (checkpointOf st).hashes i

/-- Extend a kept list with the ids it does not answer for, hashing only those. -/
def hashesExt (st : FState) (hs : List (ChangeId × Hash)) : List (ChangeId × Hash) :=
  hs ++ st.changes.keys.filterMap fun i =>
    if (hs.lookup i).isNone then
      (st.changes[i]?).map fun o => (i, objHashB (cobjB.enc o (ByteArray.emptyWithCapacity 4096)))
    else none

theorem hashesExt_sound (st : FState) (hs : List (ChangeId × Hash)) (h : HashesSound st hs) :
    HashesSound st (hashesExt st hs) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h p hp
  · obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hp
    by_cases hc : (hs.lookup i).isNone
    · simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at hi
      obtain ⟨o, ho, rfl⟩ := hi
      simp [checkpointOf, ho, hashB_enc]
    · simp [hc] at hi

/-- Every change the state has is answered. -/
theorem hashesExt_covers (st : FState) (hs : List (ChangeId × Hash)) {i : ChangeId} {o : CObj}
    (ho : st.changes[i]? = some o) : ((hashesExt st hs).lookup i).isSome := by
  unfold hashesExt
  rw [List.lookup_append]
  cases hk : hs.lookup i with
  | some v => simp [hk]
  | none =>
    have hmem : i ∈ st.changes.keys := mem_keys_of_get st.changes ho
    have hin : (i, objHashB (cobjB.enc o (ByteArray.emptyWithCapacity 4096)))
        ∈ st.changes.keys.filterMap (fun i => if (hs.lookup i).isNone then
            (st.changes[i]?).map fun o =>
              (i, objHashB (cobjB.enc o (ByteArray.emptyWithCapacity 4096))) else none) :=
      List.mem_filterMap.mpr ⟨i, hmem, by simp [hk, ho]⟩
    simp [hk, lookup_isSome_of_mem _ hin]

/-- **Extending a sound list makes it agree.** Only the ids it does not already answer
for are hashed, so a landing costs one hash and not sixteen thousand. -/
theorem hashesExt_agree (st : FState) (hs : List (ChangeId × Hash)) (h : HashesSound st hs) :
    HashesAgree st (toOpt (hashesExt st hs)) := by
  intro i
  unfold lookupD
  rw [lookup_toOpt]
  cases hk : (hashesExt st hs).lookup i with
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    exact (hashesExt_sound st hs h (i, v) (lookup_mem _ hk)).symm
  | none =>
    simp only [Option.map_none, Option.getD_none]
    cases ho : st.changes[i]? with
    | none => simp [checkpointOf, ho]
    | some o =>
      exact absurd (hashesExt_covers st hs ho) (by simp [hk])

/-- **A sound list stays sound as the store grows**, which is all a daemon needs to
carry one across a landing: a change's object never changes once submitted. -/
theorem hashesSound_mono (st st' : FState)
    (hmono : ∀ (i : ChangeId) (o : CObj), st.changes[i]? = some o → st'.changes[i]? = some o)
    (hs : List (ChangeId × Hash)) (h : HashesSound st hs) : HashesSound st' hs := by
  intro p hp
  have hh := h p hp
  simp only [checkpointOf] at hh ⊢
  cases ho : st.changes[p.1]? with
  | none => rw [ho] at hh; cases hh
  | some o => rw [hmono p.1 o ho]; rw [ho] at hh; exact hh

/-! ### Extending the kept docs by the keys a landing wrote

The hashes are extended a landing at a time (`hashesExt_agree`), but the docs were rebuilt
whole: a clone straight after a landing cost 1,614 ms of server on a production copy and
7,183 ms on Cove, against 280 ms and 914 ms warm, and the docs rebuild is all of it (396 ms
and 3,007 ms, with the hash extension at 0-1 ms and 191 ms).

A landing can only change the doc of a key **it wrote**, and the batch knows those keys. So
the kept docs are carried across a landing with the written keys dropped, and only those are
flattened again. The shape is `hashesExt_agree`'s: sound entries plus whatever is missing.
-/

/-- **Sound**: every doc the list names is this state's doc for that key. It need not be
complete; `docsExt` fills in the rest. Over membership, as `HashesSound` is. -/
def DocsSound (st : FState) (ds : List (Path × Option Lines.Doc)) : Prop :=
  ∀ q ∈ ds, FL.flatten st.env (st.head.get q.1).asLines = q.2

/-- **Agreeing**: the list answers what the state answers, at every inode. -/
def DocsAgree (st : FState) (ds : List (Path × Option Lines.Doc)) : Prop :=
  ∀ f, lookupD ds (some []) (fileKey f) = (checkpointOf st).doc f

/-- Drop the keys this landing wrote, then flatten every head key the rest does not answer
for. -/
def docsExt (st : FState) (ds : List (Path × Option Lines.Doc)) (wrote : List Path) :
    List (Path × Option Lines.Doc) :=
  let kept := ds.filter fun q => !wrote.contains q.1
  kept ++ tab (st.head.keys.filter fun p => (kept.lookup p).isNone)
    fun p => FL.flatten st.env (st.head.get p).asLines

theorem lookup_mem_path {β : Type} (l : List (Path × β)) {k : Path} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem lookup_isSome_path {β : Type} : ∀ (l : List (Path × β)) {k : Path} {v : β},
    (k, v) ∈ l → (l.lookup k).isSome = true
  | q :: l, k, v, h => by
    by_cases hx : k = q.1
    · subst hx; simp [List.lookup]
    · have hb : (k == q.1) = false := beq_eq_false_iff_ne.mpr hx
      rcases List.mem_cons.mp h with he | h
      · exact absurd (congrArg Prod.fst he) hx
      · simp only [List.lookup, hb]; exact lookup_isSome_path l h

/-- **Extending sound docs makes them agree.** Only the keys the kept list does not answer
for are flattened, so a landing costs the keys it wrote and not every key the head holds. -/
theorem docsExt_agree (st : FState) (ds : List (Path × Option Lines.Doc)) (wrote : List Path)
    (h : DocsSound st (ds.filter fun q => !wrote.contains q.1)) :
    DocsAgree st (docsExt st ds wrote) := by
  intro f
  unfold docsExt lookupD
  rw [List.lookup_append]
  cases hk : (ds.filter fun q => !wrote.contains q.1).lookup (fileKey f) with
  | some v =>
    simp only [Option.getD_some, checkpointOf]
    exact (h _ (lookup_mem_path _ hk)).symm
  | none =>
    simp only [Option.none_or]
    rw [lookup_tab _ _ _]
    by_cases hm : fileKey f ∈ st.head.keys.filter fun p =>
        ((ds.filter fun q => !wrote.contains q.1).lookup p).isNone
    · rw [if_pos hm]
      simp [checkpointOf]
    · rw [if_neg hm]
      have hnot : fileKey f ∉ st.head.keys := by
        intro hin
        exact hm (List.mem_filter.mpr ⟨hin, by rw [hk]; rfl⟩)
      simp [checkpointOf, head_doc_off st f hnot]

/-- **Kept docs stay sound where the landing did not write.** The premise is exactly the
thing a daemon can supply from the batch -- at a key no landing wrote, the head's doc is what
it was -- and naming it here is better than burying it: a landing that wrote a key it did not
report would be the way this goes wrong. -/
theorem docsSound_kept (st st' : FState) (ds : List (Path × Option Lines.Doc))
    (wrote : List Path) (h : DocsSound st ds)
    (hun : ∀ q ∈ ds, q.1 ∉ wrote →
      FL.flatten st'.env (st'.head.get q.1).asLines = FL.flatten st.env (st.head.get q.1).asLines) :
    DocsSound st' (ds.filter fun q => !wrote.contains q.1) := by
  intro q hq
  obtain ⟨hmem, hw⟩ := List.mem_filter.mp hq
  rw [hun q hmem (by simpa using hw)]
  exact h q hmem

/-- The keys a batch's changes wrote, read off the batch's own objects. A landing can only
change the doc of a key it wrote, so these are what `docsExt` drops. -/
def wroteOf (objs : List Bytes) : List Path :=
  objs.flatMap fun b => match cobjC.decode b with
    | some o => o.edits.map CEdit.key
    | none => []

/-! ### The parts, and the conclusion from agreeing lookups -/

/-- The parts, with the store state they were taken from. The hashes are kept as
`ChangeId × Hash`, not `× Option Hash`: see the correction above. -/
structure Parts where
  n : Nat
  m : Nat
  hashes : List (ChangeId × Hash)
  docs : List (Path × Option Lines.Doc)

def Parts.fits (p : Parts) (st : FState) : Bool :=
  p.n == st.storeOrder.size && p.m == st.main.size

/-- Carry the parts onto a new state: hash only the changes the kept list does not
answer for, and rebuild the docs, which a landing can change at any key it wrote. -/
def Parts.extend (p : Parts) (st : FState) : Parts :=
  ⟨st.storeOrder.size, st.main.size, hashesExt st p.hashes, docsF st⟩

/-- The parts from nothing: `extend` of the empty list, which hashes every change. -/
def Parts.of (st : FState) : Parts := Parts.extend ⟨0, 0, [], []⟩ st

/-- The parts agree with a state when both lookups do. -/
def PartsAgree (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) : Prop :=
  HashesAgree st hs ∧ ∀ f, lookupD ds (some []) (fileKey f) = (checkpointOf st).doc f

/-- The rebuilt docs agree: off the head's keys the default is right (`head_doc_off`). -/
theorem docsF_agree (st : FState) (f : Nat) :
    lookupD (docsF st) (some []) (fileKey f) = (checkpointOf st).doc f :=
  lookupD_tab _ _ _ _ (head_doc_off st f)

/-- **Extending parts that were sound for this state gives parts that agree with it.**
An empty kept list is sound for every state, so `Parts.of` is the special case. -/
theorem extend_agree (st : FState) (p : Parts) (h : HashesSound st p.hashes) :
    PartsAgree st (toOpt (p.extend st).hashes) (p.extend st).docs :=
  ⟨hashesExt_agree st p.hashes h, docsF_agree st⟩

/-- Carry the parts onto a new state knowing **which keys the landings wrote**: the hashes
are extended as before, and the docs keep every key no landing wrote. A new definition beside
`Parts.extend` rather than a changed one, so `extend_agree` and `of_agree` keep their exact
statements. -/
def Parts.extendOn (p : Parts) (st : FState) (wrote : List Path) : Parts :=
  ⟨st.storeOrder.size, st.main.size, hashesExt st p.hashes, docsExt st p.docs wrote⟩

/-- **Parts carried across the landings that wrote `wrote` agree with the new state**, given
that the kept list is sound for the hashes and for the docs away from those keys. This is the
whole of the after-landing path: the keys a landing wrote are flattened again and nothing
else is. -/
theorem extendOn_agree (st : FState) (p : Parts) (wrote : List Path)
    (hh : HashesSound st p.hashes)
    (hd : DocsSound st (p.docs.filter fun q => !wrote.contains q.1)) :
    PartsAgree st (toOpt (p.extendOn st wrote).hashes) (p.extendOn st wrote).docs :=
  ⟨hashesExt_agree st p.hashes hh, docsExt_agree st p.docs wrote hd⟩

/-- With nothing written, `extendOn` is `extend` on the docs too: `docsF st` is what
`docsExt` builds when the kept list answers for nothing. -/
theorem extendOn_nil (st : FState) : Parts.extendOn ⟨0, 0, [], []⟩ st [] = Parts.of st := by
  unfold Parts.extendOn Parts.of Parts.extend docsExt docsF
  simp [List.filter_eq_self.mpr]

theorem of_agree (st : FState) : PartsAgree st (toOpt (Parts.of st).hashes) (Parts.of st).docs :=
  extend_agree st ⟨0, 0, [], []⟩ (by intro p hp; cases hp)

/-- **The rebuilt checkpoint is the server's checkpoint**, from agreeing lookups alone --
the premise the kept parts can meet after a landing, with the same conclusion
`ckptBOn_eq` gives from list equality. -/
theorem ckptBOn_observes (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (h : PartsAgree st hs ds) :
    toCkpt (ckptBOn st hs ds) = checkpointOf st := by
  show Ckpt.mk _ _ _ _ _ _ = Ckpt.mk _ _ _ _ _ _
  congr 1
  · funext f; exact h.2 f
  · funext x
    show ((tab (ckptTextIds st) (fun x => st.texts[x]?)).lookup x).map (Option.map (·.toList))
      = (if x ∈ ckptTextIds st then some (st.texts[x]?.map ByteArray.toList) else none)
    rw [lookup_tab]
    by_cases hx : x ∈ ckptTextIds st
    · rw [if_pos hx, if_pos hx]; rfl
    · rw [if_neg hx, if_neg hx]; rfl
  · funext i; exact h.1 i

/-- The served body round-trips, whatever the parts are. **Byte-equality with
`ckptBody st` is what the weaker premise gives up**: two hash lists with agreeing
lookups encode to different bytes, so `ckptBody_ok` and `ckptBody_accepted` keep
governing `ckptBody st` and the served path carries the two below instead -- with the
same conclusion. -/
theorem ckptBodyOn_decodes (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) :
    bodyB.decode (ckptBodyOn st hs ds)
      = some (contentHashB (toCkpt (ckptBOn st hs ds)), ckptBOn st hs ds) := by
  show bodyB.decode (bodyB.enc (contentHashB (toCkpt (ckptBOn st hs ds)), ckptBOn st hs ds) _) = _
  rw [BCodec.decode_eq, bodyB.enc_ok, emptyCap_toList, List.nil_append, Codec.decode_encode]

/-- **What a client accepts from the served body is the server's checkpoint.** -/
theorem ckptBodyOn_accepted (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (h : PartsAgree st hs ds) (claimed : Hash) (b : CkptB)
    (hb : bodyB.decode (ckptBodyOn st hs ds) = some (claimed, b)) :
    acceptCkpt (toCkpt b) claimed = .ok (checkpointOf st) := by
  rw [ckptBodyOn_decodes] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj hb
  rw [ckptBOn_observes st hs ds h, contentHashB_eq]
  exact checkpointOf_commit st

/-- **and every query it answers is the server's answer.** -/
theorem ckptBodyOn_observes (st : FState) (hs : List (ChangeId × Option Hash))
    (ds : List (Path × Option Lines.Doc)) (h : PartsAgree st hs ds) (claimed : Hash) (b : CkptB)
    (hb : bodyB.decode (ckptBodyOn st hs ds) = some (claimed, b))
    (fetch : ChangeId → Option CObj) (hf : FetchAgrees st fetch) (hok : TextsOK st)
    (q : Api.Query) :
    Api.answer (srcOfCkpt (toCkpt b) fetch) q = Api.answer (Thin.srcOfT st) q := by
  rw [ckptBodyOn_decodes] at hb
  obtain ⟨-, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj hb
  rw [ckptBOn_observes st hs ds h]
  exact ckpt_observes st fetch hf hok q

/-! ## The checkpoint route -/

def ckptEndpoint (url : String) : String := url ++ "/api/ckpt"

def isCkptGet (h : Http.Head) : Bool :=
  h.method == "GET" && (h.target.splitOn "?").headD "" == "/api/ckpt"

def ckptReplyB (st : Except String FState) (p : Parts) : ByteArray :=
  match st with
  | .ok st => responseB 200 "application/octet-stream" (ckptBodyOn st (toOpt p.hashes) p.docs)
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
