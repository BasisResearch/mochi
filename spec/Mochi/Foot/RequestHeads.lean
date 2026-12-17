import Mochi.Foot.NativeKeysPlan
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

@[noinline] def memoHeadLookup (R : Rd) (cache : Std.HashMap Nat (Thunk FRC)) (p : Path) : FRC :=
  match keyInode p with
  | none => R.head p
  | some f => if fileKey f == p then
      match cache[f]? with | none => R.head p | some t => t.get
    else R.head p

/-- These thunks live only in one bounded planning attempt. Computing one
file does not reconstruct its graph for the later checks of that request. -/
@[noinline] def memoHeads (R : Rd) : Rd :=
  let tops := (R.head treePath).treeOps.toList
  let files := (liveFiles tops (lenientTree tops)).map (·.1)
  let cache := KeyEnv.buildMap (fun f => some (Thunk.mk fun _ => R.head (fileKey f))) files
  {R with head := memoHeadLookup R cache}

theorem memoHeads_eq (R : Rd) : memoHeads R = R := by
  let tops := (R.head treePath).treeOps.toList
  let files := (liveFiles tops (lenientTree tops)).map (·.1)
  let get := fun f => some (Thunk.mk fun _ => R.head (fileKey f))
  let cache := KeyEnv.buildMap get files
  have he : memoHeadLookup R cache = R.head := by
    funext p
    unfold memoHeadLookup
    cases hf : keyInode p with
    | none => rfl
    | some f =>
      dsimp only
      split
      · next hp =>
        have hp' : fileKey f = p := eq_of_beq hp
        have h := KeyEnv.buildMap_inv get files {} (fun _ => .inl (by simp)) f
        change cache[f]? = none ∨ cache[f]? = get f at h
        rcases h with h | h
        · rw [h]
        · rw [h]
          exact congrArg R.head hp'
      · rfl
  change {R with head := memoHeadLookup R cache} = R
  rw [he]

/-! ## The tree key too (C31-G7-mapped-child-peak)

`memoHeads` caches a file key's record and nothing else: `keyInode p` is `none`
for the tree key, because `treePath` is `[]`, so every reader of the tree
reconstructs it. On a production clone that record is **12,545 tree ops whose
`past` lists hold 78,623,872 op ids between them** -- the tree's ancestry is
quadratic in the number of tree ops -- and reconstructing it costs 4.5 s and
**1.9 GB**, measured twice in a row on the planner's own reader to show the
second read costs the same as the first.

A refresh reads it at every call site: both undecided scans, the workspace
snapshot, `viewFilesAnyB`, the conflict files, `recreated`, `refreshMark`. Six
to eight reconstructions of 1.9 GB each is how the planning child reaches the
8 GB cap and is refused, and it is a large part of the time as well.

So the memo covers the tree key too. One `Thunk`, and the same unconditional
identity `memoHeads` already has -- it answers `R.head` either way -- which is
what lets the `csimp` below hand it to every caller without threading anything.
-/

@[noinline] def memoHeadsTree (R : Rd) : Rd :=
  let base := memoHeads R
  let root : Thunk FRC := Thunk.mk fun _ => base.head treePath
  {base with head := fun p => if p == treePath then root.get else base.head p}

/-- **The same reads, for every reader.** -/
theorem memoHeadsTree_eq (R : Rd) : memoHeadsTree R = R := by
  unfold memoHeadsTree
  have hb : memoHeads R = R := memoHeads_eq R
  have he : (fun p => if p == treePath then (memoHeads R).head treePath else (memoHeads R).head p)
      = R.head := by
    funext p
    rw [hb]
    split
    · next hp => exact congrArg R.head (eq_of_beq hp).symm
    · rfl
  change {memoHeads R with head := fun p => if p == treePath then (memoHeads R).head treePath
    else (memoHeads R).head p} = R
  rw [he, hb]

@[csimp] theorem memoHeads_eq_tree : @memoHeads = @memoHeadsTree := by
  funext R
  exact (memoHeads_eq R).trans (memoHeadsTree_eq R).symm

#print axioms memoHeadsTree_eq
#print axioms memoHeads_eq_tree

@[noinline] def requestStore (D : StoreRd) : StoreRd :=
  {D with reads := tipRead (memoHeads D.reads)}

theorem requestStore_eq {D : StoreRd} {st : FState} (I : st.Inv) (hD : D.Agrees st) :
    requestStore D = D := by
  unfold requestStore
  rw [memoHeads_eq,tipRead_eq I hD.reads]

#print axioms memoHeads_eq
#print axioms requestStore_eq
end Mochi.Foot

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planMemoKeys (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  if isLand req then planNativeKeys cache prov rows now req {S with rd := S.rd.map requestStore}
  else planNativeKeys cache prov rows now req S

theorem planMemoKeys_sound (cache prov rows now req S T) (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planMemoKeys cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  have he : ({S with rd := S.rd.map requestStore} : SnapF) = S := by
    have hD := h.2.2.2.1
    cases hr : S.rd with
    | error e =>
      simp only [hr,Except.map]
      cases S; cases hr; rfl
    | ok D =>
      cases hs : T.st with
      | error e => rw [hr,hs] at hD; exact hD.elim
      | ok st =>
        rw [hr,hs] at hD
        simp only [hr,Except.map,requestStore_eq (I st hs) hD]
        cases S; cases hr; rfl
  unfold planMemoKeys
  rw [he]
  simp only [ite_self]
  exact planNativeKeys_sound cache prov rows now req S T h I hc
#print axioms planMemoKeys_sound
end Mochi.Remote.RdMachine
