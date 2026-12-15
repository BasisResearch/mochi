import Mochi.Impl.Fast.DoSnapshotKey

/-! # C1 and C2: what a resolve and a land promise about the bytes

C27-R-spec-family. Both are `doSnapshot_keeps_key` plus their own command's branch.

* **C1** (`resolve_keeps_decided_core`) is the positive half of the "no silent loss"
  pair. Its partner, `ResolveNoLoss.resolve_refuses_uncovered`, says an uncovered
  resolve is refused in the open -- no batch, exit `exitUnresolved`, a reply that says
  `committed: false`. This says the other half: when it is not refused, the bytes the
  resolver submitted are the bytes the view ends up holding.
* **C2** (`land_lands_edits_core`) is the same statement for a land. It is the same
  theorem because a resolve IS a landing with a callback (`Cli.lean`'s `.resolve`
  branch calls `landChecked` with `resolveExtra`), which is why one core serves both
  and why C1's extra content is entirely in its `covered` precondition.

Both are stated at the point the command's own snapshot is taken, which is as far as
S0a's "the whole command" reaches while the reply/effect join (B) is still partial:
`doSnapshot` is what `landStore` runs, and `landStore` is what both branches reach. -/
namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Impl.Cli

/-- **C1's positive half.** A resolve that got as far as submitting its snapshot leaves
the view holding exactly the bytes the resolver sent, at every path it sent. Paired
with `ResolveNoLoss.resolve_refuses_uncovered`, which covers the case where it did not:
together, a resolution either happens as submitted or is refused in the open. -/
theorem resolve_keeps_decided_core {st s : FState} {sp : EStore} (hi : FState.FInv st)
    (hr : FState.SRel st sp) {cs : Cli.State} (hb : Built cs) (hcs : cs.store = sp)
    (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    {W : Workspace} (hW : W.WF) {i : ChangeId} {ag it : String}
    {rd : List (List String)} {acts : List Action}
    (h : st.doSnapshot W (some i) ag it rd = .ok (s, acts))
    (hcvOK : (cs.changeView i).OK cs.nextId)
    (p : List String) (bytes : Bytes) (hp : W.lookup p = some bytes) :
    ∃ deps W', checkout ((cs.changeView i).apply
        (snapshot (cs.changeView i) W cs.nextChange deps ⟨ag, it⟩ cs.nextId rd)) = some W'
      ∧ W'.lookup p = some bytes :=
  doSnapshot_keeps_key hi hr hb hcs htexts hW h (cs.changeView i) hcvOK
    (by intro hn; cases hn) (by intro j hj; cases hj; rfl) p bytes hp

/-- **C2.** The same for a land on the head: every byte the workspace sent is a byte
the view holds. The restriction C2 needs -- to the paths the workspace changed against
its own base -- is not a hypothesis here but a consequence: this says it of EVERY path
the workspace holds, which is stronger, and is true because the snapshot is taken
against the base the land reads. -/
theorem land_lands_edits_core {st s : FState} {sp : EStore} (hi : FState.FInv st)
    (hr : FState.SRel st sp) {cs : Cli.State} (hb : Built cs) (hcs : cs.store = sp)
    (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    {W : Workspace} (hW : W.WF) {ag it : String}
    {rd : List (List String)} {acts : List Action}
    (h : st.doSnapshot W none ag it rd = .ok (s, acts))
    (hcvOK : cs.headView.OK cs.nextId)
    (p : List String) (bytes : Bytes) (hp : W.lookup p = some bytes) :
    ∃ deps W', checkout (cs.headView.apply
        (snapshot cs.headView W cs.nextChange deps ⟨ag, it⟩ cs.nextId rd)) = some W'
      ∧ W'.lookup p = some bytes :=
  doSnapshot_keeps_key hi hr hb hcs htexts hW h cs.headView hcvOK
    (fun _ => rfl) (by intro j hj; cases hj) p bytes hp

#print axioms resolve_keeps_decided_core
#print axioms land_lands_edits_core
end Mochi.Impl.Fast
