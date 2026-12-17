import Mochi.Foot.RetreatTab
import Mochi.Foot.After

/-! # C31-G7-mapped-child-peak: the tree record carried forward, not rebuilt

The tree key's snapshot record is QUADRATIC: on a production clone it is 12,545
tree ops whose `past` lists hold 78,623,872 op ids between them, because each op
carries its change's shared ancestor list with the change's own ids appended
AFTER it, so `++` copies the long part per op. One record is 2.56 GB.

Caching it per reader (`memoHeadsTree`) stopped it being rebuilt six to eight
times in a refresh, which took the planning child from 8.2 GB to 6.4 GB and a
refresh at the head inside both gates. What was left is that a refresh across a
MOVED main needs TWO of them -- the base view's and the head's -- and 5.1 GB is
over the 8 GB default cap.

It needs only one. The ops are the SAME VALUES in every view: a change's tree
ops depend on the change and its ancestors, not on which view reads them. So the
head's record is the base's with the window's changes' own ops applied
(`FRC.applyTree`), which copies 12,545 POINTERS and shares every `past` list.

The frame is `snapshot_parent_no_write_mid`'s, without the no-write premise:
what a change's snapshot at a key IS, in terms of its one dependency's
(`snapshot_parent_step`), chained along the same run of single-dependency
changes `retreat` already certifies from the reader (`treeAdvance_eq`). The
reader carries both slots, so whichever consumer asks first builds the base
record once and the head's is derived from that one (`treeAdvanceRd`), with the
same unconditional-shape identity every reader wrapper here has.

LIMIT, as for `retreatTab`: a merge in the window has two dependencies, the
chain check declines, and the caller keeps the two reconstructions.
-/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
set_option maxHeartbeats 2000000

/-- `snapshot_parent_no_write_mid` without the no-write premise: what the
change's snapshot at a key IS, in terms of its one dependency's. -/
theorem snapshot_parent_step {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (pre post : List Nat) (n h : Nat)
    (hm : st.main.toList = pre ++ [n,h] ++ post)
    (hd : ((st.changes[h]?).map (·.deps)).getD [] = [n]) (p : Path) :
    st.snapAt h p = st.applyOwn h p (st.snapAt n p) := by
  have hnd : st.main.toList.Nodup := I.mainNodup
  rw [hm] at hnd
  have hsplit := (List.nodup_append).1 hnd
  have hnh : (pre ++ [n,h]).Nodup := hsplit.1
  have hdis : ∀ a ∈ pre ++ [n,h], a ∉ post := fun a ha hp => hsplit.2.2 a ha a hp rfl
  have hnpost : n ∉ post := hdis n (by simp)
  have hhpost : h ∉ post := hdis h (by simp)
  have hne : h ≠ n := by
    have h1 := (List.nodup_append).1 hnh
    have h2 : ([n,h] : List Nat).Nodup := h1.2.1
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at h2
    exact fun he => h2.1 he.symm
  rw [← frozen_load hl I p h, ← frozen_load hl I p n]
  unfold frozenSnaps
  rw [hm, List.foldl_append, frozen_foldl_other st p post _ h hhpost,
    frozen_foldl_other st p post _ n hnpost, List.foldl_append]
  let m := pre.foldl (frozenStep st p) {}
  let m1 := frozenStep st p m n
  change (frozenStep st p m1 h).getD h (FRC.empty p) =
    st.applyOwn h p ((frozenStep st p m1 h).getD n (FRC.empty p))
  unfold frozenStep
  rw [hd]
  simp only [mergeAt]
  simp only [Std.HashMap.getD_insert, beq_self_eq_true, ite_true,
    beq_eq_false_iff_ne.2 hne, Bool.false_eq_true, ite_false]

#print axioms snapshot_parent_step
end Mochi.Foot

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
set_option maxHeartbeats 2000000

/-- The tree record carried forward over the changes after a base: each one's
own tree ops applied on the record so far. The ops are the SAME values in every
view, so the record this builds shares its `past` lists with the one it came
from -- which is the whole point: those lists are 78.5M ids on a production
clone and a second copy is 2.56 GB. -/
def treeAdvance (R : Rd) : List Nat → FRC → FRC
  | [], X => X
  | c :: cs, X => treeAdvance R cs (FRC.applyTree (topsOf R c) X)

theorem treeAdvance_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) :
    ∀ (tail pre : List Nat) (n : Nat),
      st.main.toList = pre ++ n :: tail → DepChain st n tail →
      treeAdvance R tail (st.snapAt n Mochi.Impl.treePath)
        = st.snapAt (lastOf n tail) Mochi.Impl.treePath := by
  intro tail
  induction tail with
  | nil => intro pre n _ _; rfl
  | cons c cs ih =>
    intro pre n hm hc
    have hcmem : c ∈ st.main.toList := by rw [hm]; simp
    have hcon : st.changes.contains c = true := I.mainReg c hcmem
    have hstep : st.snapAt c Mochi.Impl.treePath
        = FRC.applyTree (topsOf R c) (st.snapAt n Mochi.Impl.treePath) := by
      rw [topsOf_eq I hR hcon]
      exact snapshot_parent_step hl I pre cs n c (by rw [hm]; simp) hc.1 Mochi.Impl.treePath
    show treeAdvance R cs (FRC.applyTree (topsOf R c) (st.snapAt n Mochi.Impl.treePath)) = _
    rw [← hstep]
    exact ih (pre ++ [n]) c (by rw [hm]; simp) hc.2

#print axioms treeAdvance_eq
end Mochi.Foot

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
set_option maxHeartbeats 2000000

theorem lastOf_mem (n : Nat) : ∀ tail : List Nat, lastOf n tail ∈ n :: tail := by
  intro tail
  induction tail generalizing n with
  | nil => simp [lastOf]
  | cons c cs ih =>
    have := ih c
    change lastOf c cs ∈ n :: c :: cs
    rcases List.mem_cons.1 this with h | h
    · exact List.mem_cons_of_mem _ (by rw [h]; exact List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The head's tree record carried forward from the base's, sharing its ops.
The base's own read is pinned in the same wrapper, so whichever consumer asks
first builds it once and the head's record is derived from that one.

Only `snap` is wrapped, and deliberately: the mapped reader leaves `headIs`
unset, and every reader of a view's tree in a refresh goes through
`baseGetRd R (some i) treePath`, which is `landSnapRd` and so `R.snap i`. -/
def treeAdvanceRd (R : Rd) (n : Nat) (tail : List Nat) (h : Nat) : Rd :=
  let baseRec : Thunk FRC := Thunk.mk fun _ => R.snap n Mochi.Impl.treePath
  let adv : Thunk FRC := Thunk.mk fun _ => treeAdvance R tail baseRec.get
  {R with
    snap := fun i p => if p == Mochi.Impl.treePath then
        (if i == n then baseRec.get else if i == h then adv.get else R.snap i p)
      else R.snap i p}

theorem treeAdvanceRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (pre tail : List Nat) (n h : Nat)
    (hm : st.main.toList = pre ++ n :: tail) (hc : DepChain st n tail)
    (hlast : lastOf n tail = h) : treeAdvanceRd R n tail h = R := by
  have hnmem : n ∈ st.main.toList := by rw [hm]; simp
  have hhmem : h ∈ st.main.toList := by
    rw [hm]
    have := lastOf_mem n tail
    rw [hlast] at this
    exact List.mem_append_right pre this
  have hsn : R.snap n Mochi.Impl.treePath = st.snapAt n Mochi.Impl.treePath :=
    hR.snap n hnmem Mochi.Impl.treePath
  have hadv : treeAdvance R tail (R.snap n Mochi.Impl.treePath)
      = st.snapAt h Mochi.Impl.treePath := by
    rw [hsn, treeAdvance_eq hl I hR tail pre n hm hc, hlast]
  unfold treeAdvanceRd
  change ({R with
    snap := fun i p => if p == Mochi.Impl.treePath then
        (if i == n then R.snap n Mochi.Impl.treePath
         else if i == h then treeAdvance R tail (R.snap n Mochi.Impl.treePath)
         else R.snap i p)
      else R.snap i p} : Rd) = R
  have h2 : (fun i p => if p == Mochi.Impl.treePath then
        (if i == n then R.snap n Mochi.Impl.treePath
         else if i == h then treeAdvance R tail (R.snap n Mochi.Impl.treePath)
         else R.snap i p)
      else R.snap i p) = R.snap := by
    funext i p
    split
    · next hp =>
      have hp' : p = Mochi.Impl.treePath := eq_of_beq hp
      subst hp'
      split
      · next hi => rw [eq_of_beq hi]
      · split
        · next hi => rw [hadv, eq_of_beq hi, hR.snap h hhmem]
        · rfl
    · rfl
  rw [h2]

#print axioms lastOf_mem
#print axioms treeAdvanceRd_eq
end Mochi.Foot

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
set_option maxHeartbeats 2000000

/-- What `retreat`'s certificate says about main, factored out of
`retreat_sound` so the tree frame can use it too. -/
theorem retreat_parts {R : Rd} {st : FState} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (n : Nat) (fr : Retreat)
    (hf : retreat cache R n = some fr) :
    (∃ pre, st.main.toList = pre ++ n :: fr.chain) ∧ DepChain st n fr.chain
      ∧ lastOf n fr.chain = fr.last := by
  have hmainEq : R.main.toList = st.main.toList := by rw [hR.main]
  unfold retreat at hf
  cases hdw : R.main.toList.dropWhile (· != n) with
  | nil => rw [hdw] at hf; cases hf
  | cons a tail =>
    rw [hdw] at hf
    dsimp only at hf
    split at hf
    · next hch =>
      cases hf
      have ha : a = n := by
        have h0 := dropWhile_head_false (· != n) R.main.toList a tail hdw
        simpa using h0
      subst ha
      refine ⟨⟨R.main.toList.takeWhile (· != a), ?_⟩, depChainRd_sound hR cache hc tail a hch, rfl⟩
      rw [← hmainEq]
      have hsplit : R.main.toList.takeWhile (fun x => x != a) ++
          R.main.toList.dropWhile (fun x => x != a) = R.main.toList :=
        List.takeWhile_append_dropWhile
      rw [hdw] at hsplit
      exact hsplit.symm
    · cases hf

/-- **The tree frame from the reader's own certificate.** -/
theorem retreat_tree {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (n : Nat) (fr : Retreat)
    (hf : retreat cache R n = some fr) (h : Nat) (hh : fr.last = h) :
    treeAdvanceRd R n fr.chain h = R := by
  obtain ⟨⟨pre, hm⟩, hdc, hlast⟩ := retreat_parts hR cache hc n fr hf
  exact treeAdvanceRd_eq hl I hR pre fr.chain n h hm hdc (hlast.trans hh)

#print axioms retreat_parts
#print axioms retreat_tree
end Mochi.Foot

