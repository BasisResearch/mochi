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
  obtain ⟨hsound, hcomplete⟩ := hchk
  intro i
  cases ho : st.changes[i]? with
  | none =>
    -- nothing committed at `i`, so soundness forces the fetch to decline too
    have hn : fetch i = none := by
      cases hb : fetch i with
      | none => rfl
      | some b =>
        have := hsound i b hb
        simp [checkpointOf, ho] at this
    simp [fetchedChange, hn]
  | some o =>
    -- committed: completeness gives an answer, the hash check pins its bytes
    have hh : (checkpointOf st).hashes i = some (objHash (cobjC.enc o)) := by
      simp [checkpointOf, ho]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hcomplete i _ hh)
    have hbytes : b = cobjC.enc o := hcol i b o hb ho (by
      have := hsound i b hb
      rw [hh] at this
      exact (Option.some_inj.mp this).symm)
    subst hbytes
    simp [fetchedChange, hb, Codec.decode_encode]

end Mochi.Remote.CkptClone
