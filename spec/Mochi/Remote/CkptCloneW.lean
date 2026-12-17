import Mochi.Remote.CkptClone
import Mochi.Remote.WsNewB
import Mochi.Impl.Encode

/-!
# The checkpoint on the wire: finite data, and that it is the same checkpoint

C27-R-clone-ckpt. `Ckpt` (`Mochi.Remote.CkptClone`) carries `doc`, `text` and
`hashes` as **functions**, so it cannot go on a wire as it stands. This is the
layer that file deferred -- as `HeadCkW` sits under `HeadCk` -- so that
`CkptClone` proves what a client *answers* and this proves what it *receives*.

* `CkptB`: the same checkpoint with finite data.
* `ckptBC`: its codec, built from the existing combinators, so the round trip
  is `Codec.decode_encode` (`ckptB_roundtrip`) and not a new argument.
* `toCkpt`: the client rebuilding the functions by lookup.
* `toCkpt_ckptBOf`: **the rebuilt checkpoint is the server's**, at every
  argument -- the one real obligation here -- and `ckptB_observes`, which
  composes it with `ckpt_observes`.

## Why the equality is stated at every argument

Not merely at the live keys, because `Api.answer` reads `src.doc` at inodes
from `Repo.conflictedInodes`, which ranges beyond the live set. Restricting the
statement to the keys the head holds is the shortcut that would let a
checkpoint client answer wrongly off it -- the same silent-wrong-answer shape
as `conflicts` answered from an empty store (`headOnly`'s docstring).

So each function field is tabulated over the key list of the map it reads
(`tab`), and read back with the value the function takes *off* that list
(`lookupD`). For `text` and `hashes` that value is `none`, since
`st.texts[x]?` and `st.changes[i]?` are already `none` off their domains. For
`doc` it is **`some []`, not `none`**: the head gives `FRC.empty` where it has
no entry and flattening that is the empty document (`flatten_empty`). That is
what forces `docs` to carry an `Option Lines.Doc`: a conflicted key is `none`
and has to stay distinguishable from a key the head never heard of, which a
`List (Path × Lines.Doc)` cannot express. Getting it backwards would report a
conflicted file as empty.
-/

namespace Mochi.Remote.CkptClone

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo

/-! ## Tabulating a function over a key list -/

/-- A function tabulated over a list of keys: its finite form. -/
def tab {κ β : Type} (ks : List κ) (g : κ → β) : List (κ × β) := ks.map fun k => (k, g k)

/-- A tabulated function read back, with the value it takes off its key list. -/
def lookupD {κ β : Type} [BEq κ] (l : List (κ × β)) (d : β) (k : κ) : β := (l.lookup k).getD d

theorem lookup_tab {κ β : Type} [BEq κ] [LawfulBEq κ] (g : κ → β) (k : κ) :
    ∀ ks : List κ, (tab ks g).lookup k = if k ∈ ks then some (g k) else none
  | [] => rfl
  | x :: ks => by
    have ih : (tab ks g).lookup k = if k ∈ ks then some (g k) else none := lookup_tab g k ks
    show (List.lookup k ((x, g x) :: tab ks g)) = _
    by_cases h : k = x
    · subst h; simp [List.lookup]
    · have hb : (k == x) = false := beq_eq_false_iff_ne.mpr h
      simp only [List.lookup, hb, ih]
      simp [h]

/-- **A tabulation reads back as the function it tabulates**, at every argument,
given only that the function is the default off the key list. This is the whole
of the finite-to-functional step; each field below supplies that one fact. -/
theorem lookupD_tab {κ β : Type} [BEq κ] [LawfulBEq κ] (ks : List κ) (g : κ → β) (d : β)
    (k : κ) (h : k ∉ ks → g k = d) : lookupD (tab ks g) d k = g k := by
  unfold lookupD
  rw [lookup_tab g k ks]
  by_cases hk : k ∈ ks
  · simp [hk]
  · simp [hk, h hk]

/-! ## The empty document

The fact the wire shape turns on, and the reason `docs` is an `Option`. -/

/-- **Flattening the empty lines snapshot is the empty document**, for any
environment -- `some []`, not `none`. Checked by evaluation before the wire
shape was fixed, and it is what fixes it: an inode the head has no entry for
reads as an empty file, so `none` in `CkptB.docs` can mean "conflicted" and
nothing else. Not `rfl`-provable; hence a lemma of its own. -/
theorem flatten_empty (E : Env) : FL.flatten E FL.empty = some [] := by
  simp [FL.flatten, FL.empty, FL.zombie, FL.order, FL.ops, FL.liveOf, FL.rankedOK, FL.chainF,
    FL.walk, aKey, FL.rankList, FL.withRank]

/-! ## The wire form and its codec -/

/-- The checkpoint on the wire: `Ckpt`'s content, with the three functions
tabulated. -/
structure CkptB where
  order : List ChangeId
  main : List ChangeId
  tree : List Tree.Op
  /-- Each key the head holds, with its lines (`none`: conflicted). A key not
  listed reads as the empty document, which is what the head gives there. -/
  docs : List (Path × Option Lines.Doc)
  /-- The texts, as the arrays the store holds. **Not `Bytes`**: a `List UInt8`
  per text is what makes a client hold the whole payload as cons cells -- on a
  production copy 69 MB of checkpoint decoded to 1.79 GB resident, measured --
  and a byte list is built per text whether or not any query asks for it. The
  array is cut out of the received buffer (`BCodec.barr`, `ByteArray.extract`)
  and `toCkpt` converts one text when a query reads it. -/
  texts : List (Nat × Option ByteArray)
  /-- Per committed change, its object's hash as the store's `objs` keys it. -/
  hashes : List (ChangeId × Option Hash)
  deriving Inhabited

def docC : Codec (Path × Option Lines.Doc) :=
  Codec.prod pathC (Codec.option (Codec.list Codec.nat))

def textC : Codec (Nat × Option ByteArray) := Codec.prod Codec.nat (Codec.option Codec.barr)

def hashC : Codec (ChangeId × Option Hash) := Codec.prod Codec.nat (Codec.option Codec.bytes)

/-- Built from the existing combinators (`nat`, `list`, `prod`, `option`,
`bytes`, `iso`, and `topC`/`pathC` for the tree and the keys), so its round
trip is the law every codec in the tree already carries. -/
def ckptBC : Codec CkptB :=
  Codec.iso
    (Codec.prod (Codec.list Codec.nat) (Codec.prod (Codec.list Codec.nat)
      (Codec.prod (Codec.list topC) (Codec.prod (Codec.list docC)
        (Codec.prod (Codec.list textC) (Codec.list hashC))))))
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩)
    (fun k => (k.order, k.main, k.tree, k.docs, k.texts, k.hashes)) fun _ => rfl

/-- **The wire form round-trips.** -/
theorem ckptB_roundtrip (b : CkptB) : ckptBC.decode (ckptBC.enc b) = some b :=
  ckptBC.decode_encode b

/-! ## Server and client -/

/-- The wire form the server builds: `checkpointOf`'s content, with each
function tabulated over the key list of the map it reads. -/
def ckptBOf (st : FState) : CkptB :=
  { order := st.storeOrder.toList
    main := st.main.toList
    tree := (st.head.get treePath).treeOps.toList
    docs := tab st.head.keys fun p => FL.flatten st.env (st.head.get p).asLines
    texts := tab (ckptTextIds st) fun x => st.texts[x]?
    hashes := tab st.changes.keys fun i => (st.changes[i]?).map fun o => objHash (cobjC.enc o) }

/-- The checkpoint a client rebuilds from what it received. -/
def toCkpt (b : CkptB) : Ckpt :=
  { order := b.order
    main := b.main
    doc := fun f => lookupD b.docs (some []) (fileKey f)
    tree := b.tree
    text := fun x => (b.texts.lookup x).map (Option.map (·.toList))
    hashes := lookupD b.hashes none }

/-! ## That it is the same checkpoint

Each function field needs one fact: that the function is the default off the
key list it was tabulated over. -/

/-- Off its key list, a hash map answers nothing -- which is `text`'s and
`hashes`' coverage fact. -/
theorem getElem?_off {β : Type} (m : Std.HashMap Nat β) {k : Nat} (h : k ∉ m.keys) :
    m[k]? = none :=
  Std.HashMap.getElem?_eq_none (by simpa [Std.HashMap.mem_keys] using h)

/-- **An inode the head has no entry for reads as the empty document** -- `doc`'s
coverage fact, and the one that needed looking at: the head answers `FRC.empty`
there, whose lines flatten to `some []`. -/
theorem head_doc_off (st : FState) (f : Nat) (h : fileKey f ∉ st.head.keys) :
    FL.flatten st.env (st.head.get (fileKey f)).asLines = some [] := by
  have hm : st.head.get (fileKey f) = FRC.empty (fileKey f) := by
    unfold PMapF.get
    rw [Std.HashMap.getD_eq_getD_getElem?,
      Std.HashMap.getElem?_eq_none (by simpa [Std.HashMap.mem_keys] using h)]
    rfl
  rw [hm, show (FRC.empty (fileKey f)).asLines = FL.empty from rfl, flatten_empty]

/-- **The rebuilt checkpoint is the server's checkpoint**: at every inode, every
line id and every change id, not only where the head has an entry. -/
theorem toCkpt_ckptBOf (st : FState) : toCkpt (ckptBOf st) = checkpointOf st := by
  show Ckpt.mk _ _ _ _ _ _ = Ckpt.mk _ _ _ _ _ _
  congr 1
  · funext f
    exact lookupD_tab _ _ _ _ (head_doc_off st f)
  · funext x
    show ((tab (ckptTextIds st) (fun x => st.texts[x]?)).lookup x).map (Option.map (·.toList))
      = (if x ∈ ckptTextIds st then some (st.texts[x]?.map (·.toList)) else none)
    rw [lookup_tab]
    by_cases hx : x ∈ ckptTextIds st
    · rw [if_pos hx, if_pos hx]; rfl
    · rw [if_neg hx, if_neg hx]; rfl
  · funext i
    exact lookupD_tab _ _ _ _ fun h => by rw [getElem?_off st.changes h]; rfl

/-- **So a client that decoded a checkpoint answers every query as the server
does.** This composes the round trip with `ckpt_observes` rather than restating
it: decode the bytes, rebuild the checkpoint, and every answer is the
server's. -/
theorem ckptB_observes (st : FState) (b : CkptB)
    (hb : ckptBC.decode (ckptBC.enc (ckptBOf st)) = some b)
    (fetch : ChangeId → Option CObj) (hf : FetchAgrees st fetch) (hok : TextsOK st)
    (q : Api.Query) :
    Api.answer (srcOfCkpt (toCkpt b) fetch) q = Api.answer (Thin.srcOfT st) q := by
  rw [ckptB_roundtrip] at hb
  cases Option.some.inj hb
  rw [toCkpt_ckptBOf]
  exact ckpt_observes st fetch hf hok q

/-! ## The files a checkpoint clone writes

A clone has to put main on disk. The bytes are taken from the wire form
directly, so a text stays the array it arrived as: `(toCkpt b).text` converts one
text to a list when a query reads it, and the file writer never asks it to.
-/

theorem mapM_map_opt {α β γ : Type} (g : α → Option β) (h : β → γ) : ∀ l : List α,
    (l.mapM fun x => (g x).map h) = (l.mapM g).map (List.map h)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons, mapM_map_opt g h l]
    cases g x <;> cases l.mapM g <;> rfl

/-- Each live file's path and bytes (`none`: conflicted, or a line with no
text), joined as one array per file. -/
def ckptFilesB (b : CkptB) : List (List String × Option ByteArray) :=
  ((Repo.files (srcOfCkpt (toCkpt b) (fun _ => none))).getD []).map fun x =>
    (x.2, ((toCkpt b).doc x.1).bind fun d =>
      (d.mapM fun i => lookupD b.texts none i).map WsNewB.joinB)

/-- A file's bytes do not depend on the history: `Views.raws` reads the tree,
each live key's doc and the texts, and never `src.store`.

B1 adds `TextsOwned`, because a checkpoint ships only main's texts and reads the
rest off the fetch; where it owns the texts its documents name, the fetch cannot
reach the answer. `textsOwned_checkpointOf` discharges it for the server's own
checkpoint, which is what a client rebuilds. -/
theorem raws_indep (ck : Ckpt) (hown : TextsOwned ck) (f g : ChangeId → Option CObj) :
    Views.raws (srcOfCkpt ck f) = Views.raws (srcOfCkpt ck g) := by
  show ((Repo.files (srcOfCkpt ck f)).getD []).map (fun x => (x.2, Views.rawOf (srcOfCkpt ck f) x.1))
    = ((Repo.files (srcOfCkpt ck g)).getD []).map (fun x => (x.2, Views.rawOf (srcOfCkpt ck g) x.1))
  rw [show Repo.files (srcOfCkpt ck f) = Repo.files (srcOfCkpt ck g) from rfl]
  refine List.map_congr_left fun x _ => ?_
  rw [rawOf_indep ck hown f g x.1]

/-- **A checkpoint answers a file's bytes with no fetch at all, and answers the
store's.** This is what makes B1 safe for the head-only reads: the ids main's
documents name are exactly the ids the checkpoint carries (`mem_ckptTextIds`),
so dropping the rest of `st.texts` changes no file's bytes. -/
theorem rawOf_ckpt (st : FState) (f : Nat) :
    Views.rawOf (srcOfCkpt (checkpointOf st) (fun _ => none)) f
      = Views.rawOf (Thin.srcOfT st) f := by
  show ((checkpointOf st).doc f).bind
      (fun d => (d.mapM (srcOfCkpt (checkpointOf st) (fun _ => none)).text).bind
        fun ls => some (joinLines ls))
    = ((checkpointOf st).doc f).bind
      (fun d => (d.mapM (Thin.srcOfT st).text).bind fun ls => some (joinLines ls))
  cases hd : (checkpointOf st).doc f with
  | none => rfl
  | some d =>
    have hm : d.mapM (srcOfCkpt (checkpointOf st) (fun _ => none)).text
        = d.mapM (Thin.srcOfT st).text :=
      mapM_congr_mem d fun x hx => by
        have hmem : x ∈ ckptTextIds st := mem_ckptTextIds st (fileKey f) d hd x hx
        show (if x ∈ ckptTextIds st then some (st.texts[x]?.map (·.toList)) else none).getD _ = _
        rw [if_pos hmem]
        rfl
    show ((d.mapM (srcOfCkpt (checkpointOf st) (fun _ => none)).text).bind
        fun ls => some (joinLines ls))
      = ((d.mapM (Thin.srcOfT st).text).bind fun ls => some (joinLines ls))
    rw [hm]

/-- **and every live file's bytes, with no fetch, are the server's.** -/
theorem raws_ckpt (st : FState) :
    Views.raws (srcOfCkpt (checkpointOf st) (fun _ => none)) = Views.raws (Thin.srcOfT st) := by
  show ((Repo.files (srcOfCkpt (checkpointOf st) (fun _ => none))).getD []).map
      (fun x => (x.2, Views.rawOf (srcOfCkpt (checkpointOf st) (fun _ => none)) x.1))
    = ((Repo.files (Thin.srcOfT st)).getD []).map (fun x => (x.2, Views.rawOf (Thin.srcOfT st) x.1))
  rw [show Repo.files (srcOfCkpt (checkpointOf st) (fun _ => none))
      = Repo.files (Thin.srcOfT st) from rfl]
  refine List.map_congr_left fun x _ => ?_
  rw [rawOf_ckpt st x.1]

/-- One file's bytes from the wire form are the bytes the rebuilt checkpoint
gives: the array join, read as a list, is `joinLines` of the texts as lists. -/
theorem ckptFileBytes (st : FState) (f : Nat) :
    (((checkpointOf st).doc f).bind (fun d =>
        (d.mapM fun i => lookupD (ckptBOf st).texts none i).map WsNewB.joinB)).map
        ByteArray.toList
      = Views.rawOf (srcOfCkpt (checkpointOf st) (fun _ => none)) f := by
  have hz : ∀ i, fetchText (checkpointOf st) (fun _ => none) i = none := by
    intro i; unfold fetchText; simp
  have ht : (fun x => ((checkpointOf st).text x).getD
        (fetchText (checkpointOf st) (fun _ => none) x))
      = fun i => (lookupD (ckptBOf st).texts none i).map ByteArray.toList := by
    funext i
    rw [hz i]
    show (if i ∈ ckptTextIds st then some (st.texts[i]?.map ByteArray.toList) else none).getD none
      = Option.map ByteArray.toList
          (((tab (ckptTextIds st) (fun x => st.texts[x]?)).lookup i).getD none)
    rw [lookup_tab]
    by_cases hx : i ∈ ckptTextIds st
    · rw [if_pos hx, if_pos hx]; rfl
    · rw [if_neg hx, if_neg hx]; rfl
  simp only [Views.rawOf, srcOfCkpt, ht]
  cases hd : (checkpointOf st).doc f with
  | none => rfl
  | some d =>
    simp only [Option.bind_some, mapM_map_opt]
    cases hm : List.mapM (lookupD (ckptBOf st).texts none) d with
    | none => simp [hm]
    | some ls => simp [hm, WsNewB.joinB_toList]

/-! ### The same lookup as a map

`lookupD` is `List.lookup`, which is what the proofs above are stated about and
what makes them short. It is also the clone's inner loop: a production copy
carries 708,180 texts, and looking each of main's 308,441 line ids up in that list
took **343 s** of a 343 s clone. `mapD` is the same lookup as a hash map -- first
entry winning, which is `List.lookup`'s own rule, so the two agree on every key
whatever the list holds and no distinctness assumption is needed. -/

/-- Insert unless the key is already there, so the first entry wins. -/
def insFirst {β : Type} (m : Std.HashMap Nat β) (p : Nat × β) : Std.HashMap Nat β :=
  if m.contains p.1 then m else m.insert p.1 p.2

def mapD {β : Type} (l : List (Nat × β)) : Std.HashMap Nat β := l.foldl insFirst {}

theorem foldl_insFirst {β : Type} : ∀ (l : List (Nat × β)) (m : Std.HashMap Nat β) (k : Nat),
    (l.foldl insFirst m)[k]? = (m[k]?).or (l.lookup k)
  | [], m, k => by simp [List.lookup]
  | p :: l, m, k => by
    rw [List.foldl_cons, foldl_insFirst l (insFirst m p) k]
    by_cases h : k = p.1
    · by_cases hc : m.contains p.1
      · have hs : (m[p.1]?).isSome = true := by
          rw [← Std.HashMap.contains_eq_isSome_getElem?]; exact hc
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        simp [insFirst, hc, List.lookup, h, hv]
      · have hn : m[p.1]? = none := by
          have : (m[p.1]?).isSome = false := by
            rw [← Std.HashMap.contains_eq_isSome_getElem?]; simpa using hc
          exact Option.not_isSome_iff_eq_none.mp (by simp [this])
        simp [insFirst, hc, List.lookup, h, hn, Std.HashMap.getElem?_insert]
    · have hb : (k == p.1) = false := beq_eq_false_iff_ne.mpr h
      have : (insFirst m p)[k]? = m[k]? := by
        unfold insFirst
        split
        · rfl
        · rw [Std.HashMap.getElem?_insert]; simp [Ne.symm h]
      rw [this]
      simp only [List.lookup, hb]

/-- **The map answers what the list answers**, at every key. -/
theorem mapD_get {β : Type} (l : List (Nat × β)) (k : Nat) : (mapD l)[k]? = l.lookup k := by
  unfold mapD
  rw [foldl_insFirst l {} k]
  simp

/-- `lookupD` read through the map. -/
def lookupM {β : Type} (m : Std.HashMap Nat β) (d : β) (k : Nat) : β := (m[k]?).getD d

theorem lookupM_mapD {β : Type} (l : List (Nat × β)) (d : β) (k : Nat) :
    lookupM (mapD l) d k = lookupD l d k := by
  unfold lookupM lookupD; rw [mapD_get]

/-- `ckptFilesB` with the texts looked up in a map: what the clone runs. -/
def ckptFilesM (b : CkptB) : List (List String × Option ByteArray) :=
  let T := mapD b.texts
  ((Repo.files (srcOfCkpt (toCkpt b) (fun _ => none))).getD []).map fun x =>
    (x.2, ((toCkpt b).doc x.1).bind fun d =>
      (d.mapM fun i => lookupM T none i).map WsNewB.joinB)

/-- **and it writes the same files.** -/
theorem ckptFilesM_eq (b : CkptB) : ckptFilesM b = ckptFilesB b := by
  unfold ckptFilesM ckptFilesB
  simp only [lookupM_mapD]

/-- **The files a checkpoint clone writes are main's bytes** -- the bytes
`mochi forge raws` gives for the server's own state, file for file. -/
theorem ckptFilesB_eq (st : FState) :
    (ckptFilesB (ckptBOf st)).map (fun x => (x.1, x.2.map ByteArray.toList))
      = Views.raws (Thin.srcOfT st) := by
  rw [← raws_ckpt st]
  unfold ckptFilesB Views.raws
  rw [toCkpt_ckptBOf]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x _
  show (x.2, _) = (x.2, _)
  rw [ckptFileBytes st x.1]

end Mochi.Remote.CkptClone
