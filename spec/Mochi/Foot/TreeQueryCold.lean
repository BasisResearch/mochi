import Mochi.Foot.TreeQueryReader
import Mochi.Foot.ConflictsCold
import Mochi.Foot.ColdRowsAnc

namespace Mochi.Foot.TreeQueryCold
set_option maxHeartbeats 2000000
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def tops (cache : KeyCache) (R : Rd) : Nat → Array Tree.Op :=
  let Q := snapshotTreeReader cache R
  let index := TreePastIndex.index Q
  let ids := treeIdsCache Q
  TreeQueryReader.tops Q index ids

theorem tops_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (i : Nat) :
    tops cache R i = (topsOf R i).map (TreePastSafe.retain (TreePastIndex.index R)) := by
  simp only [tops,TreeQueryReader.tops_eq,cachedTops_eq,
    snapshotTreeReader_eq cache R hc,topsOf_treeObjects,TreePastIndex.index_treeObjects]

def trace (get : Nat → Array Tree.Op) (ws : Std.HashSet ChangeId) :
    List ChangeId → FRC → Bool → Array Bool → TreeK.PlaceCache → Option (Array Bool)
  | [],_,_,out,_ => some out
  | i::is,X,old,out,memo =>
    if ws.contains i then
      let Y := FRC.applyTree (get i) X
      let checked := TreeK.flattenCached ⟨Y.treeOps.toList⟩ memo
      let b := checked.1.isSome
      trace get ws is Y b (out.push b) checked.2
    else trace get ws is X old (out.push old) memo

theorem own_safe {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    {i : Nat} (hi : i ∈ R.main.toList) :
    ∀ x ∈ (topsOf R i).toList, TreePastSafe.SafeOp (TreePastIndex.index R) st.nextId x := by
  have hm : i ∈ st.main.toList := by simpa only [hR.main] using hi
  have hr := I.mainReg i hm
  rw [topsOf_eq I hR hr]
  obtain ⟨o,ho⟩ := FState.get_of_contains hr
  exact fun x hx => TreePastIndex.safe_op I hR ho hx

theorem trace_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (ws : Std.HashSet ChangeId) :
    ∀ (xs : List ChangeId), (∀ i ∈ xs, i ∈ R.main.toList) →
    ∀ (X : FRC) (hX : TreePastSafe.SafeFRC (TreePastIndex.index R) st.nextId X)
      (old : Bool) (out : Array Bool) (memo : TreeK.PlaceCache),
    trace (tops cache R) ws xs (TreePastCut.frc (TreePastSafe.retain (TreePastIndex.index R)) X) old out memo =
      PrefixClean.traceGo cache R [] ws xs X old out := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons i xs ih =>
    intro hs X hX old out memo
    let g := TreePastSafe.retain (TreePastIndex.index R)
    have hs' : ∀ j ∈ xs, j ∈ R.main.toList := fun j hj => hs j (List.mem_cons_of_mem i hj)
    unfold trace PrefixClean.traceGo PrefixClean.next
    split
    · have htop := own_safe I hR (hs i (by simp))
      have hY := TreePastSafe.apply_safe hX htop
      have hy : FRC.applyTree (tops cache R i) (TreePastCut.frc g X) =
          TreePastCut.frc g (snapshotOwnKeys cache R i [] X) := by
        rw [tops_eq cache R hc,← TreePastCut.frc_applyTree g (TreePastSafe.retain_id _)]
        rw [snapshotOwnKeys,snapshotTreeReader_eq cache R hc,topsOf_treeObjects]
      have hySafe : TreePastSafe.SafeFRC (TreePastIndex.index R) st.nextId (snapshotOwnKeys cache R i [] X) := by
        simpa only [snapshotOwnKeys,snapshotTreeReader_eq cache R hc,topsOf_treeObjects] using hY
      have K := TreePastSafe.keeps (TreePastIndex.index R) st.nextId _ hySafe
      dsimp only [g] at hy
      simp only [hy,TreeK.flattenCached_eq,TreePastCut.frc_treeOps,Array.toList_map,
        Mochi.Forge.HeadTree.flatten_map K,PrefixClean.check,Option.map_some,bind,Option.bind_some]
      exact ih hs' _ hySafe _ _ _
    · exact ih hs' X hX old _ memo

def keyTrace (cache : KeyCache) (R : Rd) (p : Path) : Option (Array Bool) :=
  match p with
  | [] =>
    -- Saturate the preparation here: a partial application of `tops cache R`
    -- otherwise rebuilds both indexes for every prefix in native code.
    let Q := snapshotTreeReader cache R
    let index := TreePastIndex.index Q
    let ids := treeIdsCache Q
    trace (TreeQueryReader.tops Q index ids) (Std.HashSet.ofList (R.writers [])) R.main.toList
      (FRC.empty []) true #[] {}
  | _::_ => ConflictsCold.keyTrace cache R p

theorem keyTrace_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (p : Path) :
    keyTrace cache R p = ConflictsCold.keyTrace cache R p := by
  cases p with
  | nil =>
    rw [ConflictsCold.keyTrace_eq]
    simpa only [keyTrace,tops,TreePastCut.frc_empty,PrefixClean.keyTrace] using
      trace_eq I hR cache hc _ _ (fun _ hi => hi) (FRC.empty []) (by intro x hx; cases hx) true #[] {}
  | cons k ks => rfl

def collect (cache : KeyCache) (R : Rd) : List Path → Array Bool → Option (Array Bool)
  | [],out => some out
  | p::ps,out => do
    let bits ← keyTrace cache R p
    collect cache R ps (ColdBad.join R.main.size out (ColdBad.marked R p bits))

theorem collect_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : ∀ ps out,
    collect cache R ps out = ConflictsCold.collect cache R ps out := by
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro out
    simp only [collect,ConflictsCold.collect,keyTrace_eq I hR cache hc]
    cases ConflictsCold.keyTrace cache R p <;> simp only [bind,Option.bind] <;> try rfl
    exact ih _

@[noinline] def cold (cache : KeyCache) (R : Rd) : Option (List (ChangeId × List Flag)) := do
  unless ColdRows.mainOK cache R do none
  let bad ← collect cache R (ColdBad.keys cache R) (Array.replicate R.main.size false)
  pure (ColdRowsAnc.rows cache R bad)

theorem cold_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : cold cache R = ConflictsCold.cold cache R := by
  simp only [cold,ConflictsCold.cold,ConflictsCold.flags,collect_eq I hR cache hc,ColdRowsAnc.rows_eq I hR cache hc]

#print axioms cold_eq
end Mochi.Foot.TreeQueryCold
