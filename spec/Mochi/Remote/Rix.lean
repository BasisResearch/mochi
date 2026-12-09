import Mochi.Remote.Daemon
import Mochi.Remote.WireB

/-!
# The read index (C27-R, `.mochi/rix`)

The change list and a path's history were computed from the whole store on every read
(`Forge.LogF.changesF`): every object's merge-folded deps and written paths, then the answer
encoded as a list of bytes, about 24 bytes a byte (the Cove change list is 3.5 MB).

`Rix.of st` is the index of a loaded state: the change rows (`changesF st`), the live files,
and the change list's answer already encoded as UTF-8. It is built once per snapshot; then

* the change list is its bytes (`readIx`, sent as they are: `sayB_eq`);
* a path's history filters the rows by the path's file keys, held in a hash set
  (`historyIx_eq`: it is `historyF`, so `Views.history`).

`readIx_eq`: for any request, `readIx now rt req S ix` is the reply `serveRead` sent,
`renderB rt (planOn now req S).reply`, whenever `ix` is `Rix.of` of the snapshot's state.

The daemon keeps the index of its current snapshot (`Mochid.lean`, `rixFor`) and builds it again
when the snapshot's store order or landing log has grown. Kept in memory for now; written to
`.mochi/rix` (header with the store's fingerprint, extended from the log) once the hot state
no longer keeps the loaded store (board C27-R).
-/

namespace Mochi.Remote.Rix

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF

/-- The read index of a loaded state. -/
structure Rix where
  /-- The sizes of the store order and the landing log it was built for (the daemon's key). -/
  n : Nat
  m : Nat
  rows : List Repo.ChangeInfo
  live : List (Tree.Inode × List String)
  /-- The change list's answer, as `mochi forge` prints it, in UTF-8. -/
  log : ByteArray

def Rix.of (st : FState) : Rix :=
  let rows := changesF st
  ⟨st.storeOrder.size, st.main.size, rows, (Repo.files (srcH st)).getD [],
    (encode (.changes rows) ++ "\n").toUTF8⟩

/-- An index read by no request (for requests that do not use one). -/
def Rix.none : Rix := ⟨0, 0, [], [], .empty⟩

/-- The requests `readIx` answers from the index. -/
def usesIx : Req → Bool
  | .forge .changes | .forge (.history _) => true
  | _ => false

/-- Whether `ix` was built for a state of these sizes (the daemon's snapshots only grow). -/
def Rix.fits (ix : Rix) (st : FState) : Bool := ix.n == st.storeOrder.size && ix.m == st.main.size

/-- A path's history from the index. -/
def historyIx (ix : Rix) (p : List String) : List Repo.ChangeInfo :=
  let ks := Std.HashSet.ofList ((Views.filesUnder ix.live p).map fun x => fileKey x.1)
  ix.rows.filter fun c => c.landed && c.writes.any fun w => ks.contains w

theorem historyIx_eq (st : FState) (p : List String) : historyIx (Rix.of st) p = historyF st p := by
  unfold historyIx historyF Rix.of
  dsimp only
  congr 1
  funext c
  congr 1
  congr 1
  funext w
  rw [Std.HashSet.contains_ofList]

/-- A forge read's output `b` (one `say`), sent on route `rt`, without a list of bytes. -/
def sayB (rt : Http.Route) (b : ByteArray) : ByteArray :=
  match rt with
  | .proto v _ => responseB 200 "application/octet-stream"
      (BCodec.encNatB b.size (BCodec.encNatB 0 (BCodec.encNatB 1 (BCodec.encNatB 0
        ((ByteArray.emptyWithCapacity 65536).push (replyVersion v))))) ++ b)
  | .forge _ => responseB 200 "application/json" b
  | rt => renderB rt (.acts [.out b.toList])

theorem sayB_eq (rt : Http.Route) (b : ByteArray) : sayB rt b = renderB rt (.acts [.out b.toList]) := by
  cases rt with
  | proto v w =>
    apply BA.toList_inj
    simp only [sayB, renderB, responseB_ok, respForB_ok, respFor, toList_append, BCodec.encNatB_ok,
      C.resp, C.action, Codec.list, Codec.bytes, size_eq_length, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_cons, List.length_nil, List.append_assoc]
    simp [BA.toList_eq, ByteArray.push, ByteArray.emptyWithCapacity]
    rfl
  | forge q =>
    apply BA.toList_inj
    simp [sayB, renderB, responseB_ok, Http.render, Http.forgeResponse]
  | now c t b => rfl

/-- The reply's bytes for a request, from the index for the change list and a path's history. -/
def readIx (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (ix : Rix) : ByteArray :=
  match req, S.st with
  | .forge .changes, .ok _ => sayB rt ix.log
  | .forge (.history p), .ok _ =>
    sayB rt (encode (.history p (historyIx ix (Views.pathParts p))) ++ "\n").toUTF8
  | _, _ => renderB rt (planOn now req S).reply

/-- **`readIx` is the reply `planOn` gives, rendered by `renderB`**, for the index of the
snapshot's state. -/
theorem readIx_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (ix : Rix)
    (h : ∀ st, S.st = .ok st → ix = Rix.of st) :
    readIx now rt req S ix = renderB rt (planOn now req S).reply := by
  unfold readIx
  split
  · rename_i st hst
    rw [h st hst, sayB_eq]
    simp only [planOn, forgeOn, hst, Forge.BlameF.serveB, serveR, say, Rix.of]
  · rename_i p st hst
    rw [h st hst, sayB_eq, historyIx_eq]
    simp only [planOn, forgeOn, hst, Forge.BlameF.serveB, serveR, say]
  · rfl

/-- A request that does not use the index gets `planOn`'s reply whatever index is passed. -/
theorem readIx_other (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (ix : Rix)
    (h : usesIx req = false) : readIx now rt req S ix = renderB rt (planOn now req S).reply := by
  unfold readIx
  split
  · simp [usesIx] at h
  · simp [usesIx] at h
  · rfl

end Mochi.Remote.Rix
