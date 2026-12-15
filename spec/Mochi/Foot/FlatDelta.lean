import Mochi.Foot.FlatIncremental
import Mochi.Impl.Fast.DocDelta

/-! Extend a historical flat table by reading only the child's new line operations on a checked one-parent hit. Unwritten files retain their IDs directly. A missing entry, non-parent view, or refused edit keeps the old reader and its errors. No persistence interface is changed. -/

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem snapshot_parent_apply_own {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (xs : List Nat) (n h : Nat)
    (hm : st.main.toList = xs ++ [n,h]) (hne : h ≠ n)
    (hd : ((st.changes[h]?).map (·.deps)).getD [] = [n]) (p : Path) :
    st.snapAt h p = st.applyOwn h p (st.snapAt n p) := by
  rw [← frozen_load hl I p h,← frozen_load hl I p n]
  unfold frozenSnaps
  rw [hm,List.foldl_append]
  let m := xs.foldl (frozenStep st p) {}
  let m1 := frozenStep st p m n
  change (frozenStep st p m1 h).getD h (FRC.empty p) =
    st.applyOwn h p ((frozenStep st p m1 h).getD n (FRC.empty p))
  unfold frozenStep
  rw [hd]
  simp only [mergeAt,Std.HashMap.getD_insert,beq_self_eq_true,ite_true,
    beq_eq_false_iff_ne.2 hne,Bool.false_eq_true,ite_false]

theorem flatParent_pair {R : Rd} {st : FState} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (fr : FlatParent) (hf : flatParent cache R = some fr) :
    ∃ xs, st.main.toList = xs ++ [fr.parent,fr.child] ∧ fr.child ≠ fr.parent ∧
      ((st.changes[fr.child]?).map (·.deps)).getD [] = [fr.parent] := by
  unfold flatParent at hf
  cases hr : R.main.toList.reverse with
  | nil => simp only [hr] at hf; cases hf
  | cons h rest =>
    cases rest with
    | nil => simp only [hr] at hf; cases hf
    | cons n xs =>
      simp only [hr] at hf
      split at hf
      · cases hf
      · next hne =>
        split at hf
        · next hdeps =>
          cases hf
          refine ⟨xs.reverse,?_,hne,?_⟩
          · have q := congrArg List.reverse hr
            simpa [hR.main,List.reverse_cons,List.append_assoc] using q
          · simpa only [cachedDeps_eq cache R hc,readDeps,hR.obj] using hdeps
        · cases hf

def entryDeltaRd (cache : KeyCache) (R : Rd) (fr : Option FlatParent) (t : TabI)
    (n f : Nat) (ids : List Nat) : Option (List Nat) :=
  match fr with
  | some p =>
    if n = p.child ∧ p.parent = t.c then
      if p.writes.contains (fileKey f) = false then some ids else
        match FL.docDelta R.op (keyLineIds (readKeysCache R.obj cache) p.child (fileKey f)) ids with
        | some d => some d
        | none => flatCurrentRd R n f
    else flatCurrentRd R n f
  | none => flatCurrentRd R n f

theorem entryDeltaRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st)
    (n f : Nat) (ids : List Nat) (hm : t.m[f]? = some ids) :
    entryDeltaRd cache R (flatParent cache R) t n f ids = flatFileRd R n f := by
  unfold entryDeltaRd
  cases hfr : flatParent cache R with
  | none => exact flatCurrentRd_eq I hR n f
  | some fr =>
    dsimp only
    split
    · next hpair =>
      split
      · next hw =>
        have he := flatParent_sound hl I hR cache hc fr hfr (fileKey f) hw
        rw [flatFileRd_eq I hR,hpair.1]
        unfold flatOf
        rw [he,hpair.2]
        exact (ht f ids hm).symm
      · next hwrite =>
        cases hrun : FL.docDelta R.op (keyLineIds (readKeysCache R.obj cache) fr.child (fileKey f)) ids with
        | none => exact flatCurrentRd_eq I hR n f
        | some out =>
          obtain ⟨xs,hmain,hne,hdeps⟩ := flatParent_pair hR cache hc fr hfr
          have hn : fr.parent ∈ st.main.toList := by rw [hmain]; simp
          have hh : fr.child ∈ st.main.toList := by rw [hmain]; simp
          obtain ⟨child,hchild⟩ := FState.get_of_contains (I.mainReg fr.child hh)
          have hd : child.deps = [fr.parent] := by simpa only [hchild,Option.map_some,Option.getD_some] using hdeps
          have hids : keyLineIds (readKeysCache R.obj cache) fr.child (fileKey f) = st.lineIds fr.child (fileKey f) := by
            rw [KeyCache.read_eq cache R hc,keyLineIds_eq]
            exact lidsOf_eq I hR (I.mainReg fr.child hh) _ _
          have heq : R.op = fun i => st.env.ops[i]? := funext hR.op
          rw [heq,hids] at hrun
          have hcons : LP.Cons st.env (st.snapAt fr.parent (fileKey f)).asLines :=
            LP.cons_canon (fun _ _ _ ho => I.envWF _ _ ho) (I.snapOK fr.parent (fileKey f)).1
          have hhas : LP.HasOK (st.snapAt fr.parent (fileKey f)).asLines :=
            LP.hasOK_of_canon (fun _ _ _ ho => I.envWF _ _ ho) (I.snapOK fr.parent (fileKey f)).1
          have hframe := snapshot_parent_apply_own hl I xs fr.parent fr.child hmain hne hdeps (fileKey f)
          have hflat : FL.flatten st.env (FL.apply st.env (st.lineIds fr.child (fileKey f))
              (st.snapAt fr.parent (fileKey f)).asLines) = some out := by
            exact FL.docDelta_sound I.envWF hcons hhas (I.child_trace hn hchild hd _ _)
              (show FL.flatten st.env (st.snapAt fr.parent (fileKey f)).asLines = some ids by
                have hh := ht f ids hm
                rw [←hpair.2] at hh
                exact hh) hrun
          rw [flatFileRd_eq I hR,hpair.1]
          change some out = FL.flatten st.env (st.snapAt fr.child (fileKey f)).asLines
          rw [hframe]
          exact hflat.symm
    · exact flatCurrentRd_eq I hR n f



def flatDeltaFile (cache : KeyCache) (R : Rd) (fr : Option FlatParent) (tab : Option TabI)
    (n f : Nat) : Option (List Nat) :=
  match tab with
  | none => flatCurrentRd R n f
  | some t => match t.m[f]? with
    | none => flatCurrentRd R n f
    | some ids => entryDeltaRd cache R fr t n f ids

theorem flatDeltaFile_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab)
    (n f : Nat) : flatDeltaFile cache R (flatParent cache R) tab n f = flatFileRd R n f := by
  cases tab with
  | none => exact flatCurrentRd_eq I hR n f
  | some t =>
    simp only [flatDeltaFile]
    cases hm : t.m[f]? with
    | none => simpa only [hm] using flatCurrentRd_eq I hR n f
    | some ids => simpa only [hm] using entryDeltaRd_eq hl I hR cache hc t (ht t rfl) n f ids hm

/-- The optional file order is supplied by the existing historical tree cache;
its equality to the batch order preserves the complete map, including its order. -/
def buildFlatDeltaFiles (cache : KeyCache) (R : Rd) (tab : Option TabI)
    (n : Nat) (files : List Nat) : TabI :=
  ⟨n,KeyEnv.buildMap (flatDeltaFile cache R (flatParent cache R) tab n) files⟩

theorem buildFlatDeltaFiles_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab)
    (n : Nat) (files : List Nat) (hf : files = flatFilesRd R n) :
    buildFlatDeltaFiles cache R tab n files = buildFlatTab R n := by
  have he : flatDeltaFile cache R (flatParent cache R) tab n = flatFileRd R n :=
    funext (flatDeltaFile_eq hl I hR cache hc tab ht n)
  rw [buildFlatDeltaFiles,he,hf]
  rfl

def buildFlatDelta (cache : KeyCache) (R : Rd) (tab : Option TabI) (n : Nat) : TabI :=
  buildFlatDeltaFiles cache R tab n (flatFilesRd R n)

theorem buildFlatDelta_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) (n : Nat) :
    buildFlatDelta cache R tab n = buildFlatTab R n :=
  buildFlatDeltaFiles_eq hl I hR cache hc tab ht n _ rfl

def buildFlatDeltaKeys (cache : KeyCache) (R : Rd) (tab : Option TabI) (n : Nat) : TabI :=
  buildFlatDelta cache (snapshotKeysReader cache R) tab n

theorem buildFlatDeltaKeys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) (n : Nat) :
    buildFlatDeltaKeys cache R tab n = buildFlatTab R n := by
  rw [buildFlatDeltaKeys,snapshotKeysReader_eq hl I hR cache hc]
  exact buildFlatDelta_eq hl I hR cache hc tab ht n

def advanceFlatDelta (cache : KeyCache) (R : Rd) (tab : Option TabI) : Option TabI :=
  match R.main.back? with
  | none => tab
  | some n => some (buildFlatDeltaKeys cache R tab n)

theorem advanceFlatDelta_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    advanceFlatDelta cache R tab =
      (match R.main.back? with | none => tab | some n => some (buildFlatTab R n)) := by
  unfold advanceFlatDelta
  split
  · rfl
  · rw [buildFlatDeltaKeys_eq hl I hR cache hc tab ht]

theorem advanceFlatDelta_ok {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    TabIFor st (advanceFlatDelta cache R tab) := by
  rw [advanceFlatDelta_eq hl I hR cache hc tab ht]
  cases hn : R.main.back? with
  | none => exact ht
  | some n =>
    intro t he
    cases he
    rw [buildFlatTab_eq I hR]
    exact TabI.build_ok st n

#print axioms entryDeltaRd_eq
#print axioms buildFlatDeltaFiles_eq
#print axioms buildFlatDelta_eq
#print axioms buildFlatDeltaKeys_eq
#print axioms advanceFlatDelta_eq
#print axioms advanceFlatDelta_ok

end Mochi.Foot
