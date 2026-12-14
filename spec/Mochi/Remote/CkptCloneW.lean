import Mochi.Remote.CkptClone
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
  /-- The texts main uses. -/
  texts : List (Nat × Option Bytes)
  /-- Per committed change, its object's hash as the store's `objs` keys it. -/
  hashes : List (ChangeId × Option Hash)
  deriving Inhabited

def docC : Codec (Path × Option Lines.Doc) :=
  Codec.prod pathC (Codec.option (Codec.list Codec.nat))

def textC : Codec (Nat × Option Bytes) := Codec.prod Codec.nat (Codec.option Codec.bytes)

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
    texts := tab st.texts.keys fun x => st.texts[x]?.map (·.toList)
    hashes := tab st.changes.keys fun i => (st.changes[i]?).map fun o => objHash (cobjC.enc o) }

/-- The checkpoint a client rebuilds from what it received. -/
def toCkpt (b : CkptB) : Ckpt :=
  { order := b.order
    main := b.main
    doc := fun f => lookupD b.docs (some []) (fileKey f)
    tree := b.tree
    text := lookupD b.texts none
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
    exact lookupD_tab _ _ _ _ fun h => by rw [getElem?_off st.texts h]; rfl
  · funext i
    exact lookupD_tab _ _ _ _ fun h => by rw [getElem?_off st.changes h]; rfl

/-- **So a client that decoded a checkpoint answers every query as the server
does.** This composes the round trip with `ckpt_observes` rather than restating
it: decode the bytes, rebuild the checkpoint, and every answer is the
server's. -/
theorem ckptB_observes (st : FState) (b : CkptB)
    (hb : ckptBC.decode (ckptBC.enc (ckptBOf st)) = some b)
    (fetch : ChangeId → Option (Change R)) (hf : FetchAgrees st fetch) (q : Api.Query) :
    Api.answer (srcOfCkpt (toCkpt b) fetch) q = Api.answer (Thin.srcOfT st) q := by
  rw [ckptB_roundtrip] at hb
  cases Option.some.inj hb
  rw [toCkpt_ckptBOf]
  exact ckpt_observes st fetch hf q

end Mochi.Remote.CkptClone
